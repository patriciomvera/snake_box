import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s31402 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293533) (lf 57349) (lf 57349)) (node (lf 59927477723149) (lf 9150359763266782461976) (lf 59927477723149) (lf 59927477723149)) (node (lf 132505178595529) (lf 16577691740) (lf 132505178595529) (lf 132505178595529)) (lf 141303419363505)) (node (node (lf 5704687641) (lf 711652313336627224) (lf 5704687641) (lf 5704687641)) (node (lf 1564857) (lf 1008916278297755678) (lf 1564857) (lf 1564857)) (node (lf 14967070931) (lf 8191047997842755108872) (lf 14967070931) (lf 14967070931)) (lf 8389615707)) (node (node (lf 33537319477261) (lf 92369177608216) (lf 33537319477261) (lf 33537319477261)) (node (lf 106115557187741) (lf 9372062976718496792620) (lf 106115557187741) (lf 106115557187741)) (node (lf 6510338129) (lf 8191291194421656813580) (lf 6510338129) (lf 6510338129)) (lf 9445881518900173848766)) (node (node (lf 123705863938201) (lf 105565196386356) (lf 123705863938201) (lf 123705863938201)) (node (lf 9445602264933595480224) (lf 1135039061855010902) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9076870067985174806694) (lf 6936768489915630878746) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440927))) (node (node (node (lf 1335443) (lf 3260781) (lf 1335443) (lf 1335443)) (node (lf 61026184060967) (lf 8265096191712208519192) (lf 61026184060967) (lf 61026184060967)) (node (lf 1744981) (lf 1112511164086730778) (lf 1744981) (lf 1744981)) (lf 2007251)) (node (node (lf 1253401) (lf 1134992877333479452) (lf 1253401) (lf 1253401)) (node (lf 3825639465) (lf 8265096200508301541416) (lf 3825639465) (lf 3825639465)) (node (lf 12839492374438441811996) (lf 7674737322161552801800) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 68727732019293)) (node (node (lf 121508719730829) (lf 105563585773596) (lf 121508719730829) (lf 121508719730829)) (node (lf 9298023808194401697964) (lf 9298276004821570879540) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 123710025212113) (lf 140747824168986) (lf 123710025212113) (lf 123710025212113)) (lf 141304359002353)) (node (node (lf 15369347235) (lf 138551351017536) (lf 15369347235) (lf 15369347235)) (node (lf 127007486189767) (lf 9127223304) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040943843) (lf 8781650062872800903194) (lf 16040943843) (lf 16040943843)) (lf 3309873))) (node (node (node (lf 891803995751907463) (lf 3187075) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 35737416622121) (lf 8412471988117571960860) (lf 35737416622121) (lf 35737416622121)) (node (lf 1108007568553951382) (lf 1112519963803762768) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8389566565)) (node (node (lf 1269787) (lf 131953073414190) (lf 1269787) (lf 1269787)) (node (lf 9150449853405299277976) (lf 8486285994806401679404) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 69825498701915) (lf 114358605185036) (lf 69825498701915) (lf 69825498701915)) (lf 139105067180221)) (node (node (lf 122606352326811) (lf 138549069316126) (lf 122606352326811) (lf 122606352326811)) (node (lf 17114341567) (lf 9150593972437638709312) (lf 17114341567) (lf 17114341567)) (node (lf 106993846205060452603936802) (lf 130853695766576) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 9482770506747171700928)) (node (node (lf 15503532199) (lf 16107880534) (lf 15503532199) (lf 15503532199)) (node (lf 876623) (lf 806241099718197260) (lf 876623) (lf 876623)) (node (lf 132507057823917) (lf 8117459201921619902512) (lf 132507057823917) (lf 132507057823917)) (lf 3375425))) (node (node (node (lf 147336437276676) (lf 11543863340) (lf 147336437276676) (lf 147336437276676)) (node (lf 1080969475564863656) (lf 1008916278163537948) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1549304248956256280) (lf 9445363544462503018504) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 974951)) (node (node (lf 8043618171440365453450) (lf 136352864755832) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064504365) (lf 963880282963492908) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202833862863) (lf 8117288045344570212364) (lf 140202833862863) (lf 140202833862863)) (lf 9335178535360133824700)) (node (node (lf 53330676293663) (lf 102266124582956) (lf 53330676293663) (lf 53330676293663)) (node (lf 96718788228421268288241712) (lf 136355549610104) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1941733) (lf 122059750096976) (lf 1941733) (lf 1941733)) (lf 3195149)) (node (node (lf 101716705222793) (lf 17047617662) (lf 101716705222793) (lf 101716705222793)) (node (lf 6375989319) (lf 16577331248) (lf 6375989319) (lf 6375989319)) (node (lf 132507192058031) (lf 8191345269503022563398) (lf 132507192058031) (lf 132507192058031)) (lf 3342667)))) (node (node (node (node (lf 155655) (lf 3244383) (lf 155655) (lf 155655)) (node (lf 103915728511117) (lf 7084387477402337886232) (lf 103915728511117) (lf 103915728511117)) (node (lf 123159329751240) (lf 15839158380) (lf 123159329751240) (lf 123159329751240)) (lf 132507057660081)) (node (node (lf 10182981059645284696068) (lf 109961363873816) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 1564851) (lf 900815594260381736) (lf 1564851) (lf 1564851)) (node (lf 16846119067) (lf 6493974564656153624584) (lf 16846119067) (lf 16846119067)) (lf 17114833147)) (node (node (lf 6241361933) (lf 13423018008) (lf 6241361933) (lf 6241361933)) (node (lf 103916399599773) (lf 9150449847353957941294) (lf 103916399599773) (lf 103916399599773)) (node (lf 53332689952801) (lf 8707854071681992327180) (lf 53332689952801) (lf 53332689952801)) (lf 70927023841377)) (node (node (lf 1008894837821505688) (lf 105565599039546) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 811075) (lf 1117024664016584800) (lf 811075) (lf 811075)) (node (lf 8120999977) (lf 7305757414586021543962) (lf 8120999977) (lf 8120999977)) (lf 3244321))) (node (node (node (lf 106501) (lf 3211631) (lf 106501) (lf 106501)) (node (lf 11142328850567662002214) (lf 9150539907251877609496) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14832804051) (lf 846775148047990832) (lf 14832804051) (lf 14832804051)) (lf 2023635)) (node (node (lf 270361) (lf 1134993976845107230) (lf 270361) (lf 270361)) (node (lf 4362543129) (lf 1080981569588084776) (lf 4362543129) (lf 4362543129)) (node (lf 121510733455517) (lf 8781641045777941495816) (lf 121510733455517) (lf 121510733455517)) (lf 70926889492541)) (node (node (lf 8117414157133615939724) (lf 125354795368476) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9298023808193998979228) (lf 9150539925943575281722) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 123710025113761) (lf 114359947362336) (lf 123710025113761) (lf 123710025113761)) (lf 141304358969537)) (node (node (lf 15369412777) (lf 15436677222) (lf 15369412777) (lf 15369412777)) (node (lf 1035945575865450695) (lf 806229004821676040) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 68726792429613) (lf 7674638256163890004000) (lf 68726792429613) (lf 68726792429613)) (lf 3522869))) (node (node (node (lf 1188972293469052932) (lf 3539325) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1369129474381414440) (lf 6862963500321660567580) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 8120885333) (lf 1153051258992459884) (lf 8120885333) (lf 8120885333)) (lf 16712114405)) (node (node (lf 10404224882845128286226) (lf 864793392365174842) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 94905178124558541550665754) (lf 6862999537914772619308) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825364451415) (lf 130851279847436) (lf 69825364451415) (lf 69825364451415)) (lf 141304224719037)) (node (node (lf 855771900802187414) (lf 98967321215016) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12819226783) (lf 9298276011418640646208) (lf 12819226783) (lf 12819226783)) (node (lf 15772475619) (lf 120958896275516) (lf 15772475619) (lf 15772475619)) (lf 9482761497348356702400)) (node (node (lf 8486285992611741450374) (lf 126458870415456) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1486246157188972610) (lf 936847138179645452) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1080994218402152620) (lf 8117504237917893689392) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3547567))) (node (node (node (lf 94568470126730) (lf 12886040640) (lf 94568470126730) (lf 94568470126730)) (node (lf 417811) (lf 1080987066340999196) (lf 417811) (lf 417811)) (node (lf 8255152219) (lf 103363220307976) (lf 8255152219) (lf 8255152219)) (lf 2023655)) (node (node (lf 18143888236557) (lf 131956428857440) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723570860061) (lf 9150539918246993887276) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202699579551) (lf 7305703363693911605260) (lf 140202699579551) (lf 140202699579551)) (lf 115457138711704186634616894)) (node (node (lf 10625756950164884652056) (lf 117659287601196) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115691323553) (lf 1080981572540874836) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913024071) (lf 122060555403356) (lf 6913024071) (lf 6913024071)) (lf 3326221)) (node (node (lf 1342130966965370924) (lf 7084252369413516525592) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14966989007) (lf 16577429564) (lf 14966989007) (lf 14966989007)) (node (lf 140203773485287) (lf 8707863110767084290118) (lf 140203773485287) (lf 140203773485287)) (lf 3260753)))) (node (node (node (node (lf 548883) (lf 3514795) (lf 548883) (lf 548883)) (node (lf 15906349229) (lf 9371810764144247308312) (lf 15906349229) (lf 15906349229)) (node (lf 1728595) (lf 15973376110) (lf 1728595) (lf 1728595)) (lf 1085498367919390896)) (node (node (lf 10268893331) (lf 131951597019160) (lf 10268893331) (lf 10268893331)) (node (lf 1564823) (lf 9371729708147047514152) (lf 1564823) (lf 1564823)) (node (lf 68725987057749) (lf 8707583853505326350344) (lf 68725987057749) (lf 68725987057749)) (lf 17114816747)) (node (node (lf 103914654638235) (lf 16107372568) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115557138589) (lf 9150593962542034059310) (lf 106115557138589) (lf 106115557138589)) (node (lf 6510321697) (lf 96767358402586) (lf 6510321697) (lf 6510321697)) (lf 70927023611969)) (node (node (lf 1008911880453062808) (lf 16107651130) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1867976) (lf 9372063005305799114848) (lf 1867976) (lf 1867976)) (node (lf 1925227) (lf 8191246166121964421146) (lf 1925227) (lf 1925227)) (lf 3375401))) (node (node (node (lf 4764803079) (lf 3342703) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176731410598) (lf 9371909843336049639448) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6376054867) (lf 990890336124108848) (lf 6376054867) (lf 6376054867)) (lf 2056371)) (node (node (lf 88520954929289) (lf 963864887586111532) (lf 88520954929289) (lf 88520954929289)) (node (lf 12416622745) (lf 1080989266169593896) (lf 12416622745) (lf 12416622745)) (node (lf 139103053717661) (lf 8781713103371979554824) (lf 139103053717661) (lf 139103053717661)) (lf 68726792364093)) (node (node (lf 18144022454295) (lf 139648446742556) (lf 18144022454295) (lf 18144022454295)) (node (lf 8523358271) (lf 1135039059975962682) (lf 8523358271) (lf 8523358271)) (node (lf 141302345474209) (lf 130852622024736) (lf 141302345474209) (lf 141302345474209)) (lf 141304224751809)) (node (node (lf 125356406538402) (lf 17047289982) (lf 125356406538402) (lf 125356406538402)) (node (lf 1035945575865442438) (lf 936847137911209992) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 13429788191944845590572) (lf 8117504229121800667168) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3522871))) (node (node (node (lf 92369178402950) (lf 3441023) (lf 92369178402950) (lf 92369178402950)) (node (lf 132503030833321) (lf 8264979100320919928860) (lf 132503030833321) (lf 132503030833321)) (node (lf 8120885273) (lf 6493884492663606050824) (lf 8120885273) (lf 8120885273)) (lf 16980549845)) (node (node (lf 120407194837147) (lf 1135009370007896122) (lf 120407194837147) (lf 120407194837147)) (node (lf 1126004373065261234) (lf 8264979109117012951084) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 69825364418591) (lf 6936669403027247153164) (lf 69825364418591) (lf 69825364418591)) (lf 139104664527069)) (node (node (lf 999903581619609750) (lf 123156577386536) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1581121) (lf 1117010368754810966) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 140750105870396) (lf 1876069) (lf 1876069)) (lf 3383707)) (node (node (lf 3825541129) (lf 139653010145376) (lf 3825541129) (lf 3825541129)) (node (lf 1925339) (lf 1153057303689166860) (lf 1925339) (lf 1925339)) (node (lf 1957999) (lf 8781641067768174051376) (lf 1957999) (lf 1957999)) (lf 3260743))) (node (node (node (lf 188435) (lf 15033524320) (lf 188435) (lf 188435)) (node (lf 1466515) (lf 1080990364875931676) (lf 1466515) (lf 1466515)) (node (lf 6376087579) (lf 122054918258696) (lf 6376087579) (lf 6376087579)) (lf 991289)) (node (node (lf 4093878299) (lf 1144037459983581280) (lf 4093878299) (lf 4093878299)) (node (lf 68723839311917) (lf 9150593961442522431532) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371954918371161129118) (lf 7305757406889440149516) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304358887647)) (node (node (lf 10625756967207516209176) (lf 138550008840236) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115557105825) (lf 9372062998708729348180) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407143526599) (lf 129757271130206) (lf 131407143526599) (lf 131407143526599)) (lf 3277077)) (node (node (lf 3288702989) (lf 9371648634557661675544) (lf 3288702989) (lf 3288702989)) (node (lf 16040845519) (lf 16577511494) (lf 16040845519) (lf 16040845519)) (node (lf 8855513644349823500462) (lf 8191345275000580702288) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3227993)))) (node (node (node (node (lf 1204359) (lf 3309929) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 131954818351128) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 17181892736) (lf 14295916691) (lf 14295916691)) (lf 111830139851395718072385586)) (node (node (lf 14429642899) (lf 837755301926486044) (lf 14429642899) (lf 14429642899)) (node (lf 2023575) (lf 8265006128515753967656) (lf 2023575) (lf 2023575)) (node (lf 12839492374438441861204) (lf 8707655911099364409352) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 16846119099)) (node (node (lf 121508719730843) (lf 94568469331996) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472861) (lf 1080969475765305396) (lf 139101174472861) (lf 139101174472861)) (node (lf 8657838161) (lf 120956614574106) (lf 8657838161) (lf 8657838161)) (lf 70926620958785)) (node (node (lf 11611218083) (lf 117660629778496) (lf 11611218083) (lf 11611218083)) (node (lf 12027736550504854511682) (lf 1135043461646352504) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1007723) (lf 8117504225823265783834) (lf 1007723) (lf 1007723)) (lf 3326251))) (node (node (node (lf 11208302727) (lf 3506547) (lf 11208302727) (lf 11208302727)) (node (lf 130854635823270) (lf 1080989265095852056) (lf 130854635823270) (lf 130854635823270)) (node (lf 122609976631495) (lf 1153057307581481030) (lf 122609976631495) (lf 122609976631495)) (lf 9224480056518695862450)) (node (node (lf 101165808427158) (lf 1116987274916986924) (lf 101165808427158) (lf 101165808427158)) (node (lf 16711688377) (lf 7084333445201925619756) (lf 16711688377) (lf 16711688377)) (node (lf 1135028616763703452) (lf 87970325725196) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 114852675792886373586534460)) (node (node (lf 10551960982613844549654) (lf 123155906297886) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 8523341871) (lf 1117002671636545600) (lf 8523341871) (lf 8523341871)) (node (lf 1153045214564941984) (lf 114361021104176) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 141303956250817)) (node (node (lf 3154436131) (lf 16107864148) (lf 3154436131) (lf 3154436131)) (node (lf 14027399305) (lf 9395658764) (lf 14027399305) (lf 14027399305)) (node (lf 132507057873069) (lf 8781641058972081029152) (lf 132507057873069) (lf 132507057873069)) (lf 3195197))) (node (node (node (lf 109962438312073) (lf 10201096216) (lf 109962438312073) (lf 109962438312073)) (node (lf 8855301943827497320616) (lf 8265006121918684200988) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 8120967193) (lf 8117197971152999383048) (lf 8120967193) (lf 8120967193)) (lf 16443416757)) (node (node (lf 120409073901723) (lf 1135012668542779456) (lf 120409073901723) (lf 120409073901723)) (node (lf 1548349) (lf 1080969475228434476) (lf 1548349) (lf 1548349)) (node (lf 140202833862875) (lf 6493974566855176880140) (lf 140202833862875) (lf 140202833862875)) (lf 9445872513900345131228)) (node (node (lf 35736342749213) (lf 136350717116456) (lf 35736342749213) (lf 35736342749213)) (node (lf 35737953509409) (lf 1135030264822464608) (lf 35737953509409) (lf 35737953509409)) (node (lf 15906676963) (lf 129755660517446) (lf 15906676963) (lf 15906676963)) (lf 3260681)) (node (node (lf 97318121824393) (lf 16108011622) (lf 97318121824393) (lf 97318121824393)) (node (lf 1695823) (lf 16577200160) (lf 1695823) (lf 1695823)) (node (lf 132507192090855) (lf 8117504250012521594950) (lf 132507192090855) (lf 132507192090855)) (lf 3195211))) (node (node (node (lf 14161207443) (lf 1966147) (lf 14161207443) (lf 14161207443)) (node (lf 12685090997) (lf 1144046257217454108) (lf 12685090997) (lf 12685090997)) (node (lf 14967087323) (lf 6493947543058389352456) (lf 14967087323) (lf 14967087323)) (lf 136905708437688)) (node (node (lf 51131384569883) (lf 1144050654123114616) (lf 51131384569883) (lf 51131384569883)) (node (lf 95507501207548606221221916) (lf 1117024660526923820) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 6510338141) (lf 8191246158425383026700) (lf 6510338141) (lf 6510338141)) (lf 140203773386943)) (node (node (lf 106113677910169) (lf 126455514972206) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197630113) (lf 9371954913417183887446) (lf 141300197630113) (lf 141300197630113)) (node (lf 1108016365720846534) (lf 140753327095916) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3244315)) (node (node (lf 7315234829) (lf 6420241640352802766872) (lf 7315234829) (lf 7315234829)) (node (lf 22549241934) (lf 16577593424) (lf 22549241934) (lf 22549241934)) (node (lf 141303419363565) (lf 9445732879214366670928) (lf 141303419363565) (lf 141303419363565)) (lf 3178845))))) (node (node (node (node (node (lf 155653) (lf 3342685) (lf 155653) (lf 155653)) (node (lf 12685025453) (lf 9297933715856727310360) (lf 12685025453) (lf 12685025453)) (node (lf 132506252353743) (lf 14899634270) (lf 132506252353743) (lf 132506252353743)) (lf 132507191877809)) (node (node (lf 10182836931263069306884) (lf 774702708119928856) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1515687) (lf 9150539910550412492830) (lf 1515687) (lf 1515687)) (node (lf 16846151899) (lf 8707556831907562078216) (lf 16846151899) (lf 16846151899)) (lf 8389615675)) (node (node (lf 51129505521677) (lf 95667712540696) (lf 51129505521677) (lf 51129505521677)) (node (lf 139101174472891) (lf 9372080991117006307372) (lf 139101174472891) (lf 139101174472891)) (node (lf 8657838175) (lf 8781587004781436207116) (lf 8657838175) (lf 8657838175)) (lf 9408965512754617893054)) (node (node (lf 123708011454621) (lf 123157382692916) (lf 123708011454621) (lf 123708011454621)) (node (lf 9445602264933327044768) (lf 1080989269927690336) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8121016421) (lf 7674638252865355120666) (lf 8121016421) (lf 8121016421)) (lf 3490079))) (node (node (node (lf 89070240874630) (lf 3309933) (lf 89070240874630) (lf 89070240874630)) (node (lf 61027123601455) (lf 8412670144302153367576) (lf 61027123601455) (lf 61027123601455)) (node (lf 761941) (lf 1153057304628690970) (lf 761941) (lf 761941)) (lf 2007219)) (node (node (lf 204823) (lf 864777999202385950) (lf 204823) (lf 204823)) (node (lf 3825639449) (lf 1080980470076440616) (lf 3825639449) (lf 3825639449)) (node (lf 123709890978005) (lf 8117504215927661133832) (lf 123709890978005) (lf 123709890978005)) (lf 68727732019261)) (node (node (lf 846764701413228684) (lf 13423050780) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9298023808194401697948) (lf 1080969476167958586) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 141302345490653) (lf 96767761055776) (lf 141302345490653) (lf 141302345490653)) (lf 141304359002337)) (node (node (lf 15369412771) (lf 139650862661696) (lf 15369412771) (lf 15369412771)) (node (lf 113812943986823) (lf 12013600776) (lf 113812943986823) (lf 113812943986823)) (node (lf 16846282987) (lf 9445732849527552720922) (lf 16846282987) (lf 16846282987)) (lf 3375413))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 35737416605737) (lf 8486258964412544385052) (lf 35737416605737) (lf 35737416605737)) (node (lf 1108003719927611542) (lf 1153035865829670992) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8389566549)) (node (node (lf 32437673631771) (lf 1116988374428614702) (lf 32437673631771) (lf 32437673631771)) (node (lf 1531963) (lf 1080959579623637036) (lf 1531963) (lf 1531963)) (node (lf 69825498701911) (lf 120955675049996) (lf 69825498701911) (lf 69825498701911)) (lf 139105067049149)) (node (node (lf 122606352326807) (lf 139648580960286) (lf 122606352326807) (lf 122606352326807)) (node (lf 12819325103) (lf 9298167925027583557696) (lf 12819325103) (lf 12819325103)) (node (lf 15504023779) (lf 140749300564016) (lf 15504023779) (lf 15504023779)) (lf 9482770506747171569856)) (node (node (lf 15503515811) (lf 136353804124246) (lf 15503515811) (lf 15503515811)) (node (lf 745539) (lf 1112485874379390988) (lf 745539) (lf 745539)) (node (lf 139104396091565) (lf 8191246178216592326704) (lf 139104396091565) (lf 139104396091565)) (lf 3408193))) (node (node (node (lf 147337511018500) (lf 11678081070) (lf 147337511018500) (lf 147337511018500)) (node (lf 1466419) (lf 1035937875927810076) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 84671522357256) (lf 1794139) (lf 1794139)) (lf 974935)) (node (node (lf 8043618172539877081226) (lf 1008922874092453972) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 33539064504349) (lf 131954818514988) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202833862815) (lf 8191075021639542636556) (lf 140202833862815) (lf 140202833862815)) (lf 9445872510601273245884)) (node (node (lf 35736342732825) (lf 105564659515436) (lf 35736342732825) (lf 35736342732825)) (node (lf 96718788228421268288241696) (lf 1135043458961997944) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 2007269) (lf 129756331606096) (lf 2007269) (lf 2007269)) (lf 3244301)) (node (node (lf 828759099802173576) (lf 138555109113976) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 7449731143) (lf 12616958003) (lf 7449731143) (lf 7449731143)) (node (lf 140203907735759) (lf 8707854103567829532742) (lf 140203907735759) (lf 140203907735759)) (lf 3178833)))) (node (node (node (node (lf 286727) (lf 3277151) (lf 286727) (lf 286727)) (node (lf 130304812916909) (lf 8265006119719660945432) (lf 130304812916909) (lf 130304812916909)) (node (lf 131955422773448) (lf 15838666860) (lf 131955422773448) (lf 131955422773448)) (lf 141303419117745)) (node (node (lf 10182981059645553131524) (lf 954846693215076376) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 1466535) (lf 8264925063722461151272) (lf 1466535) (lf 1466535)) (node (lf 9224371956933029675162) (lf 6936696422425988169736) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16980599019)) (node (node (lf 6241624093) (lf 116558433779736) (lf 6241624093) (lf 6241624093)) (node (lf 139100906021037) (lf 1026930677881012270) (lf 139100906021037) (lf 139100906021037)) (node (lf 70925010329633) (lf 9445723834631716569100) (lf 70925010329633) (lf 70925010329633)) (lf 70927023841345)) (node (node (lf 8265006124671624773784) (lf 116560715481146) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 15369674953) (lf 1135039062526099552) (lf 15369674953) (lf 15369674953)) (node (lf 197920146899044) (lf 8117414153830718210074) (lf 197920146899044) (lf 197920146899044)) (lf 3277089))) (node (node (node (lf 1105927) (lf 3244399) (lf 1105927) (lf 1105927)) (node (lf 131403519221927) (lf 8265105198911463276568) (lf 131403519221927) (lf 131403519221927)) (node (lf 16443482325) (lf 1112497971423395888) (lf 16443482325) (lf 16443482325)) (lf 2023603)) (node (node (lf 204809) (lf 1144001176099864606) (lf 204809) (lf 204809)) (node (lf 8120705081) (lf 9150548923247225389096) (lf 8120705081) (lf 8120705081)) (node (lf 139103322218709) (lf 8707863076682223829000) (lf 139103322218709) (lf 139103322218709)) (lf 70926889361469)) (node (node (lf 990895282651873420) (lf 16107405340) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592315) (lf 1080981570796044346) (lf 4362592315) (lf 4362592315)) (node (lf 141302345490593) (lf 120957017227296) (lf 141302345490593) (lf 141302345490593)) (lf 141304358904033)) (node (node (lf 15369412781) (lf 1966280) (lf 15369412781) (lf 15369412781)) (node (lf 963883583378350214) (lf 1112473779482869768) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1639378441399517284) (lf 8117414157129253093408) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3359031))) (node (node (node (lf 110511187370119) (lf 3359103) (lf 110511187370119) (lf 110511187370119)) (node (lf 106114751783081) (lf 900814493943431196) (lf 106114751783081) (lf 106114751783081)) (node (lf 5839167513) (lf 76974940848136) (lf 5839167513) (lf 5839167513)) (lf 16712114389)) (node (node (lf 10404368998033204142098) (lf 1008908580441292858) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 105016045559963) (lf 7084360466799689891884) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232909938719) (lf 140746884644876) (lf 52232909938719) (lf 52232909938719)) (lf 141304224653533)) (node (node (lf 999887088878043286) (lf 105564391079976) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 17114325167) (lf 1008923977697722454) (lf 17114325167) (lf 17114325167)) (node (lf 15504007331) (lf 122058407919676) (lf 15504007331) (lf 15504007331)) (lf 3195139)) (node (node (lf 1384489) (lf 16107962464) (lf 1384489) (lf 1384489)) (node (lf 1794255) (lf 1112503466565697548) (lf 1794255) (lf 1794255)) (node (lf 1135039063399415980) (lf 8191291214212866113584) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3162439))) (node (node (node (lf 10470137994) (lf 1638539) (lf 10470137994) (lf 10470137994)) (node (lf 1482931) (lf 9150593952646429409308) (lf 1482931) (lf 1482931)) (node (lf 6241869851) (lf 108860778528776) (lf 6241869851) (lf 6241869851)) (lf 2023639)) (node (node (lf 33537319477275) (lf 131956428505155) (lf 33537319477275) (lf 33537319477275)) (node (lf 35738221977645) (lf 1080981569856520236) (lf 35738221977645) (lf 35738221977645)) (node (lf 9371954918371161194702) (lf 7674638245168773726220) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304358985967)) (node (node (lf 87046201075363972919820312) (lf 123156845821996) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 141300197744817) (lf 9150548947436481200212) (lf 141300197744817) (lf 141300197744817)) (node (lf 7449927751) (lf 129757136912476) (lf 7449927751) (lf 7449927751)) (lf 3178773)) (node (node (lf 1342130966965354530) (lf 900805697581842456) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 16040730831) (lf 13288128563) (lf 16040730831) (lf 16040730831)) (node (lf 140203773452495) (lf 8781650087062056714310) (lf 140203773452495) (lf 140203773452495)) (lf 3293521)))) (node (node (node (node (lf 548899) (lf 3195235) (lf 548899) (lf 548899)) (node (lf 15906218125) (lf 963880281621315608) (lf 15906218125) (lf 15906218125)) (node (lf 6107619411) (lf 15972884590) (lf 6107619411) (lf 6107619411)) (lf 1153054011731607728)) (node (node (lf 10671562903) (lf 1116976279800709144) (lf 10671562903) (lf 10671562903)) (node (lf 2023615) (lf 1080962877890134056) (lf 2023615) (lf 2023615)) (node (lf 53332555767837) (lf 8781370829800298774536) (lf 53332555767837) (lf 53332555767837)) (lf 17114816731)) (node (node (lf 121506840682651) (lf 136349643374616) (lf 121506840682651) (lf 121506840682651)) (node (lf 139101174472885) (lf 7084387492795500675124) (lf 139101174472885) (lf 139101174472885)) (node (lf 70925010313297) (lf 103364428267546) (lf 70925010313297) (lf 70925010313297)) (lf 70926889590881)) (node (node (lf 1335331) (lf 136351925076026) (lf 1335331) (lf 1335331)) (node (lf 15302557896) (lf 1080990369707769956) (lf 15302557896) (lf 15302557896)) (node (lf 7449976939) (lf 8707755000186771390490) (lf 7449976939) (lf 7449976939)) (lf 3162411))) (node (node (node (lf 4764917767) (lf 3359091) (lf 4764917767) (lf 4764917767)) (node (lf 130853696299174) (lf 1080987066072563736) (lf 130853696299174) (lf 130853696299174)) (node (lf 5839151175) (lf 1062947930162167856) (lf 5839151175) (lf 5839151175)) (lf 1859795)) (node (node (lf 101715631349897) (lf 1008900883859898412) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711622837) (lf 1080990365681238056) (lf 16711622837) (lf 16711622837)) (node (lf 1135030266232520916) (lf 9445795890026731372552) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 114852675792889672658419772)) (node (node (lf 34636831121435) (lf 105563719991326) (lf 34636831121435) (lf 34636831121435)) (node (lf 4228341807) (lf 9298276008120105762874) (lf 4228341807) (lf 4228341807)) (node (lf 141302345375905) (lf 140748226822176) (lf 141302345375905) (lf 141302345375905)) (lf 141304224686273)) (node (node (lf 125356406571170) (lf 117661971955796) (lf 125356406571170) (lf 125356406571170)) (node (lf 14027399367) (lf 1112503466297262088) (lf 14027399367) (lf 14027399367)) (node (lf 1639378441399468076) (lf 9445669802431304302624) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3359035))) (node (node (node (lf 109961364447366) (lf 3211649) (lf 109961364447366) (lf 109961364447366)) (node (lf 132504104607917) (lf 9150422815860589019164) (lf 132504104607917) (lf 132504104607917)) (node (lf 8120967253) (lf 6936606350433440595976) (lf 8120967253) (lf 8120967253)) (lf 16980549813)) (node (node (lf 120407060603027) (lf 1008911878976176192) (lf 120407060603027) (lf 120407060603027)) (node (lf 9224227824150620029082) (lf 1080966176693501996) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105785658228184424664186958) (lf 7674539165976971395084) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 139104664527037)) (node (node (lf 999903581552459926) (lf 125355600674856) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35738221944865) (lf 1035951073020133472) (lf 35738221944865) (lf 35738221944865)) (node (lf 7315693667) (lf 114362497499206) (lf 7315693667) (lf 7315693667)) (lf 3178761)) (node (node (lf 10920724719606218145800) (lf 126459138850916) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1794187) (lf 12013748250) (lf 1794187) (lf 1794187)) (node (lf 13503584176538450182222) (lf 9445723854422925869104) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3293511))) (node (node (node (lf 221203) (lf 15301959780) (lf 221203) (lf 221203)) (node (lf 1482805) (lf 9150620974244193681436) (lf 1482805) (lf 1482805)) (node (lf 6107586587) (lf 129751499767816) (lf 6107586587) (lf 6107586587)) (lf 140754200477940)) (node (node (lf 6241361947) (lf 136355549110392) (lf 6241361947) (lf 6241361947)) (node (lf 68723839311901) (lf 9298167914032467279916) (lf 68723839311901) (lf 68723839311901)) (node (lf 9371954918370892693662) (lf 8117414146134136815628) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304358887615)) (node (node (lf 88521357631641) (lf 139649520484396) (lf 88521357631641) (lf 88521357631641)) (node (lf 141300197728433) (lf 8412724221582542372950) (lf 141300197728433) (lf 141300197728433)) (node (lf 131407143526567) (lf 130856782774366) (lf 131407143526567) (lf 131407143526567)) (lf 3326229)) (node (node (lf 7315267629) (lf 9150296712871999160344) (lf 7315267629) (lf 7315267629)) (node (lf 1712209) (lf 13959299123) (lf 1712209) (lf 1712209)) (node (lf 9372026984762365821102) (lf 8707854109065387671632) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3277145)))) (node (node (node (node (lf 1335431) (lf 3178861) (lf 1335431) (lf 1335431)) (node (lf 3288719399) (lf 1117002668952191000) (lf 3288719399) (lf 3288719399)) (node (lf 14698602707) (lf 806241100657721370) (lf 14698602707) (lf 14698602707)) (lf 2023669)) (node (node (lf 14429708439) (lf 864776899690758172) (lf 14429708439) (lf 14429708439)) (node (lf 9076653869361316282518) (lf 1080969474959999016) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12839366271999406669852) (lf 7305757404690416893960) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 9372081034554964132026)) (node (node (lf 103914654638221) (lf 95667980976156) (lf 103914654638221) (lf 103914654638221)) (node (lf 139100905971869) (lf 9298023803242437673012) (lf 139100905971869) (lf 139100905971869)) (node (lf 6510223393) (lf 122056126218266) (lf 6510223393) (lf 6510223393)) (lf 14167680482238152835136)) (node (node (lf 12148088995) (lf 123158187999296) (lf 12148088995) (lf 12148088995)) (node (lf 12027664488512300269574) (lf 1144050660901109880) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040960235) (lf 9445669799132769419290) (lf 16040960235) (lf 16040960235)) (lf 3440943))) (node (node (node (lf 13355786375) (lf 3539315) (lf 13355786375) (lf 13355786375)) (node (lf 1450033) (lf 1080990364607496216) (lf 1450033) (lf 1450033)) (node (lf 122609976631447) (lf 999913478498795600) (lf 122609976631447) (lf 122609976631447)) (lf 2007157)) (node (node (lf 101165338640520) (lf 810743599766863918) (lf 101165338640520) (lf 101165338640520)) (node (lf 12416524441) (lf 900815594528817196) (lf 12416524441) (lf 12416524441)) (node (lf 1135030266232471708) (lf 96766418878476) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 141304224768237)) (node (node (lf 10551960982613777399830) (lf 125354929586206) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575611) (lf 8265105220901695832128) (lf 12953575611) (lf 12953575611)) (node (lf 1153045214564843680) (lf 120958090969136) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 141303956119745)) (node (node (lf 11342766243) (lf 136353669906516) (lf 11342766243) (lf 11342766243)) (node (lf 114362699792520) (lf 12013633548) (lf 114362699792520) (lf 114362699792520)) (node (lf 130307900350637) (lf 8117414165925346115632) (lf 130307900350637) (lf 130307900350637)) (lf 3277117))) (node (node (node (lf 1155211) (lf 10470121500) (lf 1155211) (lf 1155211)) (node (lf 1080961229026328744) (lf 1080969474154692636) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1549304248956272724) (lf 8190984947447971807240) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 9298276040562678857908)) (node (node (lf 6862900449933387776138) (lf 1144019867797536832) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738222026805) (lf 9150449846254446313516) (lf 35738222026805) (lf 35738222026805)) (node (lf 123710025195679) (lf 6936696424625011425292) (lf 123710025195679) (lf 123710025195679)) (lf 9445872513900345131196)) (node (node (lf 53328528793629) (lf 138549740404776) (lf 53328528793629) (lf 53328528793629)) (node (lf 70922862534689) (lf 1144037464077221984) (lf 70922862534689) (lf 70922862534689)) (node (lf 1876195) (lf 130855172161606) (lf 1876195) (lf 1876195)) (lf 3293449)) (node (node (lf 12416589993) (lf 136354877866086) (lf 12416589993) (lf 12416589993)) (node (lf 5436465223) (lf 11811577904) (lf 5436465223) (lf 5436465223)) (node (lf 140203907735787) (lf 8191291226307494019142) (lf 140203907735787) (lf 140203907735787)) (lf 3244363))) (node (node (node (lf 14161240211) (lf 16644137080) (lf 14161240211) (lf 14161240211)) (node (lf 1098981675520925874) (lf 9372062967922403770396) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14832853203) (lf 6936669400828223897608) (lf 14832853203) (lf 14832853203)) (lf 140754200477880)) (node (node (lf 2214830093) (lf 1144052853146370172) (lf 2214830093) (lf 2214830093)) (node (lf 95509714830349899919622172) (lf 1135039059036438572) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 53332690051153) (lf 8707754992490189996044) (lf 53332690051153) (lf 53332690051153)) (lf 9445881521099734106334)) (node (node (lf 123705863954585) (lf 16107552814) (lf 123705863954585) (lf 123705863954585)) (node (lf 7121298999747529801888) (lf 1080989269256601686) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1108016365720846502) (lf 140753461313646) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3277083)) (node (node (lf 33538393350157) (lf 7822194189957278826520) (lf 33538393350157) (lf 33538393350157)) (node (lf 184724396580942) (lf 14764703795) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507192107217) (lf 9445804936808404729936) (lf 132507192107217) (lf 132507192107217)) (lf 3195229))))) (node (node (node (node (node (lf 286725) (lf 3162463) (lf 286725) (lf 286725)) (node (lf 11879686285) (lf 9371729699350954491928) (lf 11879686285) (lf 11879686285)) (node (lf 132506252353737) (lf 16577708126) (lf 132506252353737) (lf 132506252353737)) (lf 141303419347153)) (node (node (lf 10182981046451145162756) (lf 837753102903230488) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 1515671) (lf 8412724190796216795166) (lf 1515671) (lf 1515671)) (node (lf 14967070875) (lf 8781343808202534502408) (lf 14967070875) (lf 14967070875)) (lf 8523833435)) (node (node (lf 51131384602653) (lf 102264782405656) (lf 51131384602653) (lf 51131384602653)) (node (lf 103916399665309) (lf 8265006131814288850990) (lf 103916399665309) (lf 103916399665309)) (node (lf 6510338081) (lf 9445669791436188024844) (lf 6510338081) (lf 6510338081)) (lf 2105473)) (node (node (lf 123708011454617) (lf 16107601972) (lf 123708011454617) (lf 123708011454617)) (node (lf 9445602263833815416992) (lf 1080990369439334496) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 6913040425) (lf 8117360110635189665818) (lf 6913040425) (lf 6913040425)) (lf 3178785))) (node (node (node (lf 872488965) (lf 3342701) (lf 872488965) (lf 872488965)) (node (lf 7449468967) (lf 8486457120597125791768) (lf 7449468967) (lf 7449468967)) (node (lf 958549) (lf 846764694902824992) (lf 958549) (lf 958549)) (lf 2056439)) (node (node (lf 1677910025) (lf 1008893187278503966) (lf 1677910025) (lf 1677910025)) (node (lf 8120639541) (lf 9150539916047970631720) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218715) (lf 9445669789237164769288) (lf 139103322218715) (lf 139103322218715)) (lf 70926889558109)) (node (node (lf 990879889489084556) (lf 116558702215196) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 9298023808194401632412) (lf 9298023806540972556346) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 123710025212065) (lf 103364830920736) (lf 123710025212065) (lf 123710025212065)) (lf 141304359002305)) (node (node (lf 12148121769) (lf 14362935382) (lf 12148121769) (lf 12148121769)) (node (lf 127008023060679) (lf 9127780360) (lf 127008023060679) (lf 127008023060679)) (node (lf 1126030764565946594) (lf 9445795899922336022554) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3391797))) (node (node (node (lf 1188963496369373188) (lf 3375485) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1369121227842879528) (lf 1080956280014962716) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1108007568553853078) (lf 1153042462899437660) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8389566517)) (node (node (lf 50031738724379) (lf 1135002772938129454) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124059) (lf 9150368781461153497132) (lf 4094124059) (lf 4094124059)) (node (lf 53332690001951) (lf 122055186694156) (lf 53332690001951) (lf 53332690001951)) (lf 141304224719085)) (node (node (lf 122608365609119) (lf 94569274638376) (lf 122608365609119) (lf 122608365609119)) (node (lf 12819325087) (lf 1117024661869101120) (lf 12819325087) (lf 12819325087)) (node (lf 15772459235) (lf 108864268189756) (lf 15772459235) (lf 15772459235)) (lf 9482770506746634698944)) (node (node (lf 15503581351) (lf 139652339056726) (lf 15503581351) (lf 15503581351)) (node (lf 876611) (lf 846775145632071692) (lf 876611) (lf 876611)) (node (lf 139104127590573) (lf 8707755012281399296048) (lf 139104127590573) (lf 139104127590573)) (lf 3506497))) (node (node (node (lf 147337511141389) (lf 12080734260) (lf 147337511141389) (lf 147337511141389)) (node (lf 434227) (lf 1117002669220626460) (lf 434227) (lf 434227)) (node (lf 6376104027) (lf 87970057289736) (lf 6376104027) (lf 6376104027)) (lf 2040055)) (node (node (lf 1286173) (lf 131955623551060) (lf 1286173) (lf 1286173)) (node (lf 68723570860085) (lf 8265096202707324796972) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699612375) (lf 8707583855704349605900) (lf 140202699612375) (lf 140202699612375)) (lf 2089087)) (node (node (lf 53330676293657) (lf 13423181868) (lf 53330676293657) (lf 53330676293657)) (node (lf 96718788228421268019740704) (lf 8265105231896812109908) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1892455) (lf 130855843250256) (lf 1892455) (lf 1892455)) (lf 3260685)) (node (node (lf 1342104577880981538) (lf 139654620758136) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 7449862223) (lf 12617932860) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735727) (lf 8781641079862801956934) (lf 140203907735727) (lf 140203907735727)) (lf 3211601)))) (node (node (node (node (lf 548871) (lf 3318163) (lf 548871) (lf 548871)) (node (lf 130304007577741) (lf 1080969473886257176) (lf 130304007577741) (lf 130304007577741)) (node (lf 131956429430990) (lf 16577822828) (lf 131956429430990) (lf 131956429430990)) (lf 1153054011731837136)) (node (node (lf 10182981059645553180676) (lf 1008889888743620632) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 1466519) (lf 9150368779262130241576) (lf 1466519) (lf 1466519)) (node (lf 1810525) (lf 7674566185375712411656) (lf 1810525) (lf 1810525)) (lf 16980599003)) (node (node (lf 51131384569869) (lf 117657945423896) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100906021021) (lf 1035937877135769646) (lf 139100906021021) (lf 139100906021021)) (node (lf 6510321745) (lf 9445795892225754628108) (lf 6510321745) (lf 6510321745)) (lf 70927023808609)) (node (node (lf 1008911880453079196) (lf 123157785346106) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 15302557896) (lf 1144046261780856928) (lf 15302557896) (lf 15302557896)) (node (lf 197918938923048) (lf 8781496940485470027802) (lf 197918938923048) (lf 197918938923048)) (lf 3293473))) (node (node (node (lf 1543577607) (lf 3285391) (lf 1543577607) (lf 1543577607)) (node (lf 131404458762415) (lf 1080981568514342936) (lf 131404458762415) (lf 131404458762415)) (node (lf 134155184283858) (lf 936847140595564592) (lf 134155184283858) (lf 134155184283858)) (lf 2056419)) (node (node (lf 2214797321) (lf 783720902490964012) (lf 2214797321) (lf 2214797321)) (node (lf 12953526453) (lf 1080987067146305576) (lf 12953526453) (lf 12953526453)) (node (lf 123709890928797) (lf 8781650052977196253192) (lf 123709890928797) (lf 123709890928797)) (lf 68727329366109)) (node (node (lf 990895282853224588) (lf 136349911810076) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4362592303) (lf 1080987068354265146) (lf 4362592303) (lf 4362592303)) (node (lf 141302345474257) (lf 122056528871456) (lf 141302345474257) (lf 141302345474257)) (lf 141304358904001)) (node (node (lf 98967590600866) (lf 16644636792) (lf 98967590600866) (lf 98967590600866)) (node (lf 1035941177416278150) (lf 806241099449761800) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1639370194860933164) (lf 7674737335355692335136) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3408183))) (node (node (node (lf 110512261111943) (lf 3383707) (lf 110512261111943) (lf 110512261111943)) (node (lf 132504104607919) (lf 8264916049926136627228) (lf 132504104607919) (lf 132504104607919)) (node (lf 8120967255) (lf 5682227753418909384712) (lf 8120967255) (lf 8120967255)) (lf 16712114357)) (node (node (lf 10404369013426501156891) (lf 131953878720570) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 138001394393243) (lf 9297969755648862617644) (lf 138001394393243) (lf 138001394393243)) (node (lf 69825364451359) (lf 5903651734897633214476) (lf 69825364451359) (lf 69825364451359)) (lf 141304224653501)) (node (node (lf 8191210140627843104918) (lf 116559507521576) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325151) (lf 1035945575461994582) (lf 17114325151) (lf 17114325151)) (node (lf 15772442787) (lf 129754989428796) (lf 15772442787) (lf 15772442787)) (lf 3318163)) (node (node (lf 3825606697) (lf 136354475212896) (lf 3825606697) (lf 3825606697)) (node (lf 1925327) (lf 1112511163147206668) (lf 1925327) (lf 1925327)) (node (lf 1135037413930598572) (lf 8707800048277673082928) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3211591))) (node (node (node (lf 11543879818) (lf 14228217940) (lf 11543879818) (lf 11543879818)) (node (lf 1532083) (lf 8486529180390187106332) (lf 1532083) (lf 1532083)) (node (lf 6376087635) (lf 114358336749576) (lf 6376087635) (lf 6376087635)) (lf 991349)) (node (node (lf 51129505521691) (lf 1117015862219309152) (lf 51129505521691) (lf 51129505521691)) (node (lf 35738221977629) (lf 9150548925446248644652) (lf 35738221977629) (lf 35738221977629)) (node (lf 8265145767599913156766) (lf 8117360102938608271372) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304358985951)) (node (node (lf 10625756967207516225564) (lf 16107536428) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 141300197744801) (lf 1080987070099095636) (lf 141300197744801) (lf 141300197744801)) (node (lf 7449927719) (lf 130856648556636) (lf 7449927719) (lf 7449927719)) (lf 3195157)) (node (node (lf 1417261) (lf 8264843990133075312664) (lf 1417261) (lf 1417261)) (node (lf 14966972615) (lf 13289021510) (lf 14966972615) (lf 14966972615)) (node (lf 9372026984762366017742) (lf 9445732873716808532038) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3342673)))) (node (node (node (node (lf 9518817198302440767492) (lf 3211625) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 130304812884109) (lf 1008916277895102488) (lf 130304812884109) (lf 130304812884109)) (node (lf 14430150867) (lf 16577839214) (lf 14430150867) (lf 14430150867)) (lf 1153054011597390000)) (node (node (lf 10268893319) (lf 1134990678310223896) (lf 10268893319) (lf 10268893319)) (node (lf 1368215) (lf 7822257249148155150376) (lf 1368215) (lf 1368215)) (node (lf 68725987057693) (lf 7674638242969750470664) (lf 68725987057693) (lf 68725987057693)) (lf 17114816699)) (node (node (lf 103914386186381) (lf 139648178307096) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557073053) (lf 1080966177230372916) (lf 106115557073053) (lf 106115557073053)) (node (lf 53332555735073) (lf 108861986488346) (lf 53332555735073) (lf 53332555735073)) (lf 70926889590849)) (node (node (lf 1368227) (lf 138550948364346) (lf 1368227) (lf 1368227)) (node (lf 1867988) (lf 1117024664285020260) (lf 1867988) (lf 1867988)) (node (lf 893035) (lf 8781541976481743814682) (lf 893035) (lf 893035)) (lf 3195179))) (node (node (node (lf 4765048839) (lf 3391859) (lf 4765048839) (lf 4765048839)) (node (lf 130854635831471) (lf 9150593950447406153752) (lf 130854635831471) (lf 130854635831471)) (node (lf 6376054855) (lf 936857586157355078) (lf 6376054855) (lf 6376054855)) (lf 1859763)) (node (node (lf 828750302635278472) (lf 131952939196460) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12953526441) (lf 1117024660258488360) (lf 12953526441) (lf 12953526441)) (node (lf 1008927827197329564) (lf 9445804897225986129928) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 114852675792889672658288700)) (node (node (lf 52229017165851) (lf 116558836432926) (lf 52229017165851) (lf 52229017165851)) (node (lf 4228341791) (lf 963880284305670208) (lf 4228341791) (lf 4228341791)) (node (lf 1153045214564942032) (lf 103365904662576) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 141304224555201)) (node (node (lf 125356406571176) (lf 123159530176596) (lf 125356406571176) (lf 125356406571176)) (node (lf 13490512009) (lf 990890333439754248) (lf 13490512009) (lf 13490512009)) (node (lf 132507057873125) (lf 8191345248612301635616) (lf 132507057873125) (lf 132507057873125)) (lf 3391803))) (node (node (node (lf 109962438189190) (lf 3309953) (lf 109962438189190) (lf 109962438189190)) (node (lf 132504104607913) (lf 9371783744745506291740) (lf 132504104607913) (lf 132504104607913)) (node (lf 6510256153) (lf 7305541231908302716936) (lf 6510256153) (lf 6510256153)) (lf 16443547861)) (node (node (lf 120409073885339) (lf 131954281373760) (lf 120409073885339) (lf 120409073885339)) (node (lf 1126003273486450842) (lf 9297996777246626889772) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 105784551419033653416149022) (lf 8117261023746805940236) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 139104664395965)) (node (node (lf 1318945) (lf 126455112319016) (lf 1318945) (lf 1318945)) (node (lf 70922862567473) (lf 131956429357152) (lf 70922862567473) (lf 70922862567473)) (node (lf 7852630117) (lf 120959567364166) (lf 7852630117) (lf 7852630117)) (lf 3211529)) (node (node (lf 11879653543) (lf 16107995236) (lf 11879653543) (lf 11879653543)) (node (lf 1925259) (lf 16577151002) (lf 1925259) (lf 1925259)) (node (lf 13503516619794991923246) (lf 8707863098672456384560) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3342663))) (node (node (node (lf 679955) (lf 15436177510) (lf 679955) (lf 679955)) (node (lf 4094107701) (lf 1117024659453181980) (lf 4094107701) (lf 4094107701)) (node (lf 8255135771) (lf 130851011411976) (lf 8255135771) (lf 8255135771)) (lf 1153058410315284664)) (node (node (lf 33537051025421) (lf 138554572365948) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570810925) (lf 9371954890327439704108) (lf 68723570810925) (lf 68723570810925)) (node (lf 9371950412022486253726) (lf 7674737324360576057356) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304358756543)) (node (node (lf 106113677910173) (lf 13423198254) (lf 106113677910173) (lf 106113677910173)) (node (lf 141300197728417) (lf 1080987070233313366) (lf 141300197728417) (lf 141300197728417)) (node (lf 127008828350631) (lf 140752387571806) (lf 127008828350631) (lf 127008828350631)) (lf 3162395)) (node (node (lf 4094009357) (lf 900812294651707416) (lf 4094009357) (lf 4094009357)) (node (lf 184724396580942) (lf 13960110160) (lf 184724396580942) (lf 184724396580942)) (node (lf 9372026984762097385646) (lf 9445723872015111913552) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3293529)))) (node (node (node (node (lf 1204363) (lf 3195245) (lf 1204363) (lf 1204363)) (node (lf 4228259887) (lf 1144024266716463128) (lf 4228259887) (lf 4228259887)) (node (lf 14430134419) (lf 1112485875318915098) (lf 14430134419) (lf 14430134419)) (lf 2056437)) (node (node (lf 14429642887) (lf 109961632899100) (lf 14429642887) (lf 14429642887)) (node (lf 1515577) (lf 131954818482216) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441861148) (lf 8117414143935113560072) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 2072701)) (node (node (lf 121506840682637) (lf 98966515908636) (lf 121506840682637) (lf 121506840682637)) (node (lf 139100905906333) (lf 1080981570393391156) (lf 139100905906333) (lf 139100905906333)) (node (lf 8657838113) (lf 129752707727386) (lf 8657838113) (lf 8657838113)) (lf 14167680481138641207360)) (node (node (lf 15369314467) (lf 16107700288) (lf 15369314467) (lf 15369314467)) (node (lf 12027736546106338197510) (lf 1466487) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906726115) (lf 8707854079378573721626) (lf 15906726115) (lf 15906726115)) (lf 3211569))) (node (node (node (lf 13355901063) (lf 3252619) (lf 13355901063) (lf 13355901063)) (node (lf 26941189365801) (lf 1117024659184746520) (lf 26941189365801) (lf 26941189365801)) (node (lf 122609976533143) (lf 1112511167710609488) (lf 122609976533143) (lf 122609976533143)) (lf 8389599349)) (node (node (lf 828750302635278472) (lf 837765197531136046) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16711622825) (lf 7895990184446622285868) (lf 16711622825) (lf 16711622825)) (node (lf 1826911) (lf 103363488743436) (lf 1826911) (lf 1826911)) (lf 141304224768221)) (node (node (lf 88521357615255) (lf 16107421726) (lf 88521357615255) (lf 88521357615255)) (node (lf 12953575599) (lf 1080981571198697536) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214430625952) (lf 122057602613296) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 141303419248833)) (node (node (lf 11745435815) (lf 138552693194836) (lf 11745435815) (lf 11745435815)) (node (lf 647235) (lf 9396215820) (lf 647235) (lf 647235)) (node (lf 139104127639725) (lf 8707709976285125509168) (lf 139104127639725) (lf 139104127639725)) (lf 3309885))) (node (node (node (lf 1269899) (lf 10604339230) (lf 1269899) (lf 1269899)) (node (lf 1080969475564880044) (lf 9298023790048298139676) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1549291054145634328) (lf 8707493781512778776584) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 991351)) (node (node (lf 8043492070650799079562) (lf 123158725222496) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738222026797) (lf 9298023798844391161900) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202833862871) (lf 7305631306099873546252) (lf 140202833862871) (lf 140202833862871)) (lf 9445872513900345000124)) (node (node (lf 35736342749209) (lf 95669054717996) (lf 35736342749209) (lf 35736342749209)) (node (lf 70922862469153) (lf 131956697792612) (lf 70922862469153) (lf 70922862469153)) (node (lf 16443613413) (lf 140750776959046) (lf 16443613413) (lf 16443613413)) (lf 3326217)) (node (node (lf 11879653513) (lf 16644964472) (lf 11879653513) (lf 11879653513)) (node (lf 6376005711) (lf 12013928496) (lf 6376005711) (lf 6376005711)) (node (lf 132507192090799) (lf 8781587036667273412678) (lf 132507192090799) (lf 132507192090799)) (lf 3260747))) (node (node (node (lf 945853788618670227) (lf 16912572540) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 93696104730989123072213014) (lf 7822176178857304195102) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846135515) (lf 7305604282303086018568) (lf 16846135515) (lf 16846135515)) (lf 2056315)) (node (node (lf 4093911069) (lf 85772107743256) (lf 4093911069) (lf 4093911069)) (node (lf 95509714830349899516968988) (lf 1144046258291195948) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 70925010329693) (lf 9445624755439914237964) (lf 70925010329693) (lf 70925010329693)) (lf 9445881521099734106302)) (node (node (lf 123708011454623) (lf 136351119769646) (lf 123708011454623) (lf 123708011454623)) (node (lf 9445602264933595545776) (lf 1080990368768245846) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1108012517094375590) (lf 6936696432321592819738) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3293467)) (node (node (lf 59927477755949) (lf 8264916047727113371672) (lf 59927477755949) (lf 59927477755949)) (node (lf 184724396580942) (lf 14765416540) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507192107185) (lf 8707863122861712195676) (lf 132507192107185) (lf 132507192107185)) (lf 3244381))))) (node (node (node (node (node (lf 548869) (lf 3211615) (lf 548869) (lf 548869)) (node (lf 15906250925) (lf 1080962876816392216) (lf 15906250925) (lf 15906250925)) (node (lf 1080987069898670280) (lf 15838576691) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 141303419347121)) (node (node (lf 10182981059645553180690) (lf 864774700667502616) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 2023609) (lf 1080958479843557416) (lf 2023609) (lf 2023609)) (node (lf 14698569883) (lf 9445426594857286320136) (lf 14698569883) (lf 14698569883)) (lf 8523833403)) (node (node (lf 4093878285) (lf 105563317338136) (lf 4093878285) (lf 4093878285)) (node (lf 139100906021045) (lf 1080969475362652206) (lf 139100906021045) (lf 139100906021045)) (node (lf 70925010329681) (lf 8191345237617185357836) (lf 70925010329681) (lf 70925010329681)) (lf 70927023841401)) (node (node (lf 864779649745649816) (lf 138550545711156) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 581699) (lf 9150621011627589025888) (lf 581699) (lf 581699)) (node (lf 8121016361) (lf 8191147086930162090010) (lf 8121016361) (lf 8121016361)) (lf 3211553))) (node (node (node (lf 73733) (lf 3162479) (lf 73733) (lf 73733)) (node (lf 7449600047) (lf 1080980469002698776) (lf 7449600047) (lf 7449600047)) (node (lf 7852499029) (lf 846764698862321696) (lf 7852499029) (lf 7852499029)) (lf 2023651)) (node (node (lf 2214797321) (lf 1116979578335592478) (lf 2214797321) (lf 2214797321)) (node (lf 4362543145) (lf 8265105207707556298792) (lf 4362543145) (lf 4362543145)) (node (lf 139103053766869) (lf 8707854069482969071624) (lf 139103053766869) (lf 139103053766869)) (lf 70926889492573)) (node (node (lf 990895282853224602) (lf 123155772080156) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 9298010295745849426076) (lf 8412670162993851039802) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 141302345490641) (lf 108862389141536) (lf 141302345490641) (lf 141302345490641)) (lf 141304358969569)) (node (node (lf 15369347241) (lf 15034024032) (lf 15369347241) (lf 15369347241)) (node (lf 127007083520135) (lf 16577003528) (lf 127007083520135) (lf 127007083520135)) (node (lf 1941613) (lf 9445804907121590779930) (lf 1941613) (lf 1941613)) (lf 3424565))) (node (node (node (lf 1188972292462395396) (lf 3416479) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1369129474381430828) (lf 9150341751067296202780) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 6510272597) (lf 1153057309192093790) (lf 6510272597) (lf 6510272597)) (lf 16980582645)) (node (node (lf 50031738740763) (lf 864790093830291508) (lf 50031738740763) (lf 50031738740763)) (node (lf 8254890043) (lf 9297942734051098345516) (lf 8254890043) (lf 8254890043)) (node (lf 69825498701855) (lf 129751768203276) (lf 69825498701855) (lf 69825498701855)) (lf 141304224719069)) (node (node (lf 122608365592731) (lf 95668786282536) (lf 122608365592731) (lf 122608365592731)) (node (lf 17114325179) (lf 1135039060378615872) (lf 17114325179) (lf 17114325179)) (node (lf 15369789603) (lf 114361826410556) (lf 15369789603) (lf 15369789603)) (lf 9482770504547611443392)) (node (node (lf 15503515783) (lf 125359358771296) (lf 15503515783) (lf 15503515783)) (node (lf 876635) (lf 1112497969007476748) (lf 876635) (lf 876635)) (node (lf 1135039063399416036) (lf 8781541988576371720240) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3522881))) (node (node (node (lf 1206988891270258692) (lf 12483387450) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 483379) (lf 1080980469271134236) (lf 483379) (lf 483379)) (node (lf 6241869907) (lf 96766150443016) (lf 6241869907) (lf 6241869907)) (lf 2089207)) (node (node (lf 2214830107) (lf 1117009265149542484) (lf 2214830107) (lf 2214830107)) (node (lf 68723570860077) (lf 1080980470344876076) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202699612319) (lf 9445453618654073847820) (lf 140202699612319) (lf 140202699612319)) (lf 70927023726687)) (node (node (lf 10625612834976808796184) (lf 116559775957036) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115691421857) (lf 8412679184486756958292) (lf 106115691421857) (lf 106115691421857)) (node (lf 7449927779) (lf 140751448047696) (lf 7449927779) (lf 7449927779)) (lf 3293453)) (node (node (lf 1342130966160048162) (lf 139654889193596) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 14027448519) (lf 12617441340) (lf 14027448519) (lf 14027448519)) (node (lf 132507191861423) (lf 9445723866517553774662) (lf 132507191861423) (lf 132507191861423)) (lf 3244369)))) (node (node (node (node (lf 286739) (lf 3342687) (lf 286739) (lf 286739)) (node (lf 12684992653) (lf 9150449835259330035736) (lf 12684992653) (lf 12684992653)) (node (lf 131956429430984) (lf 15972810803) (lf 131956429430984) (lf 131956429430984)) (lf 1153054011731837104)) (node (node (lf 5838659591) (lf 1035911486507892760) (lf 5838659591) (lf 5838659591)) (node (lf 1564839) (lf 9297942731852075089960) (lf 1564839) (lf 1564839)) (node (lf 68725718605909) (lf 8191075019440519381000) (lf 68725718605909) (lf 68725718605909)) (lf 16980598971)) (node (node (lf 88521223397517) (lf 123155503644696) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115557138605) (lf 1117002670428586030) (lf 106115557138605) (lf 106115557138605)) (node (lf 8657838173) (lf 87971265249306) (lf 8657838173) (lf 8657838173)) (lf 70927023808577)) (node (node (lf 1008911880453079192) (lf 125356808634426) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1736904) (lf 9298276029010826690656) (lf 1736904) (lf 1736904)) (node (lf 197920146882600) (lf 7674737332057157451802) (lf 197920146882600) (lf 197920146882600)) (lf 3326241))) (node (node (node (lf 2617319431) (lf 3309935) (lf 2617319431) (lf 2617319431)) (node (lf 104465417232550) (lf 9150548914451132366872) (lf 104465417232550) (lf 104465417232550)) (node (lf 1761367) (lf 1112503468981616688) (lf 1761367) (lf 1761367)) (lf 2056403)) (node (node (lf 3825475609) (lf 837764098019508268) (lf 3825475609) (lf 3825475609)) (node (lf 12416622761) (lf 9150593959243499175976) (lf 12416622761) (lf 12416622761)) (node (lf 139103322218653) (lf 9445732839631948070920) (lf 139103322218653) (lf 139103322218653)) (lf 68727329366077)) (node (node (lf 1302559) (lf 138548935098396) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 9150593969139103825978) (lf 4362592287) (lf 4362592287)) (node (lf 123709890896033) (lf 129753110380576) (lf 123709890896033) (lf 123709890896033)) (lf 141304224751841)) (node (node (lf 125355869667490) (lf 16913072252) (lf 125355869667490) (lf 125355869667490)) (node (lf 1035945575462789254) (lf 846775145363636232) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1639378441399517228) (lf 8781541979780278698016) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3424567))) (node (node (node (lf 110512261243017) (lf 3408255) (lf 110512261243017) (lf 110512261243017)) (node (lf 106114751766697) (lf 1080959578549895196) (lf 106114751766697) (lf 106114751766697)) (node (lf 6510272537) (lf 5903588682303826657288) (lf 6510272537) (lf 6510272537)) (lf 16980549861)) (node (node (lf 10404369013426366930962) (lf 1116994971498381370) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 855787295844221082) (lf 7084387488397454164012) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825364418639) (lf 6493947545257412608012) (lf 69825364418639) (lf 69825364418639)) (lf 141304224522429)) (node (node (lf 999903581619609754) (lf 117659019165736) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 9371810785588751483038) (lf 131955758268502) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1053968771944571042) (lf 130854501072956) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3547567)) (node (node (lf 3288670217) (lf 138553498501216) (lf 3288670217) (lf 3288670217)) (node (lf 1695883) (lf 1062947927746248716) (lf 1695883) (lf 1695883)) (node (lf 1135039063399366828) (lf 8191345257408394657840) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3227975))) (node (node (node (lf 1204243) (lf 14362435670) (lf 1204243) (lf 1204243)) (node (lf 1466531) (lf 9150611967044938924060) (lf 1466531) (lf 1466531)) (node (lf 8255168603) (lf 120955406614536) (lf 8255168603) (lf 8255168603)) (lf 1056889)) (node (node (lf 1946378253) (lf 1135030260728823904) (lf 1946378253) (lf 1946378253)) (node (lf 68723839311925) (lf 1080987067414741036) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371954918371161194654) (lf 8707655913298387664908) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304358985919)) (node (node (lf 10625756967207516225560) (lf 136350985551916) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 106115557171361) (lf 9150593983432754987092) (lf 106115557171361) (lf 106115557171361)) (node (lf 6912794663) (lf 140752253354076) (lf 6912794663) (lf 6912794663)) (lf 3227925)) (node (node (lf 4094042157) (lf 1080949682676662296) (lf 4094042157) (lf 4094042157)) (node (lf 16040714439) (lf 13288529990) (lf 16040714439) (lf 16040714439)) (node (lf 9372026984762366017710) (lf 9445804931310846591046) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3211609)))) (node (node (node (node (lf 1138823) (lf 3228009) (lf 1138823) (lf 1138823)) (node (lf 1062952877965025420) (lf 1035937875659374616) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14698586323) (lf 17181335680) (lf 14698586323) (lf 14698586323)) (lf 1007733)) (node (node (lf 14429659287) (lf 774704907143184412) (lf 14429659287) (lf 14429659287)) (node (lf 2023591) (lf 1080966176425066536) (lf 2023591) (lf 2023591)) (node (lf 68725718556701) (lf 8117360100739585015816) (lf 68725718556701) (lf 68725718556701)) (lf 16846250171)) (node (node (lf 121506572230797) (lf 92369446043676) (lf 121506572230797) (lf 121506572230797)) (node (lf 139101174472877) (lf 9297996781644673400884) (lf 139101174472877) (lf 139101174472877)) (node (lf 70925010313249) (lf 114359544709146) (lf 70925010313249) (lf 70925010313249)) (lf 70926889394241)) (node (node (lf 1859747) (lf 13423345728) (lf 1859747) (lf 1859747)) (node (lf 1630279) (lf 1117024664419237990) (lf 1630279) (lf 1630279)) (node (lf 909419) (lf 9445624763136495632410) (lf 909419) (lf 909419)) (lf 3309867))) (node (node (node (lf 10134560903) (lf 3424627) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176731410598) (lf 9371954879332323426328) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6376054807) (lf 1112503470458011718) (lf 6376054807) (lf 6376054807)) (lf 1728691)) (node (node (lf 87971199107208) (lf 131952938606636) (lf 87971199107208) (lf 87971199107208)) (node (lf 12953526425) (lf 1135039058768003112) (lf 12953526425) (lf 12953526425)) (node (lf 1135030266232520860) (lf 84671790792716) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 114852675792889672121417788)) (node (node (lf 52231030448159) (lf 117658348077086) (lf 52231030448159) (lf 52231030448159)) (node (lf 8523341883) (lf 1008916280579457088) (lf 8523341883) (lf 8523341883)) (node (lf 1013431976714698912) (lf 108863462883376) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 141303956250849)) (node (node (lf 3154452519) (lf 125358553464916) (lf 3154452519) (lf 3154452519)) (node (lf 114912455614601) (lf 1153019920025387016) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104396091627) (lf 8707854082677108604960) (lf 139104396091627) (lf 139104396091627)) (lf 3522875))) (node (node (node (lf 900812294652502150) (lf 10201686040) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 864788446912544936) (lf 7896071240443822080028) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8120868889) (lf 7674476113383164837896) (lf 8120868889) (lf 8120868889)) (lf 16443547829)) (node (node (lf 120407194820755) (lf 1116998270033264704) (lf 120407194820755) (lf 120407194820755)) (node (lf 1126004372998078618) (lf 8265006130714777223212) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 105785658228184424664121374) (lf 9445426597056309575692) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 139104127525053)) (node (node (lf 18144022470681) (lf 16107503656) (lf 18144022470681) (lf 18144022470681)) (node (lf 70922862567457) (lf 1117015866312949856) (lf 70922862567457) (lf 70922862567457)) (node (lf 15906676963) (lf 122059079008326) (lf 15906676963) (lf 15906676963)) (lf 3227913)) (node (node (lf 11342766217) (lf 136354743648356) (lf 11342766217) (lf 11342766217)) (node (lf 128657491869834) (lf 12013797408) (lf 128657491869834) (lf 128657491869834)) (node (lf 13503584176538449985582) (lf 8117459208518689669180) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3162443))) (node (node (node (lf 10403111059) (lf 1966219) (lf 10403111059) (lf 10403111059)) (node (lf 11363716799950966136882) (lf 1135039057962696732) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 104576584825608357357961242) (lf 140746616209416) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1153058410315284664)) (node (node (lf 51129237069837) (lf 1135043454868357240) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570745373) (lf 1080990365949673516) (lf 68723570745373) (lf 68723570745373)) (node (lf 1843297) (lf 8117459182130410602508) (lf 1843297) (lf 1843297)) (lf 140204578824415)) (node (node (lf 123705863954589) (lf 125356003328046) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197695649) (lf 9150593984532266614870) (lf 141300197695649) (lf 141300197695649)) (node (lf 131407143297191) (lf 130857722298476) (lf 131407143297191) (lf 131407143297191)) (lf 3195163)) (node (node (lf 7315365933) (lf 1080956279746527256) (lf 7315365933) (lf 7315365933)) (node (lf 184724396580942) (lf 13959618640) (lf 184724396580942) (lf 184724396580942)) (node (lf 9372022478413690945710) (lf 8781650092559614853200) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3490139)))) (node (node (node (node (lf 1335435) (lf 3244397) (lf 1335435) (lf 1335435)) (node (lf 7449485359) (lf 7896161310237346398232) (lf 7449485359) (lf 7449485359)) (node (lf 981902380739747986) (lf 846775146571595802) (lf 981902380739747986) (lf 981902380739747986)) (lf 2007267)) (node (node (lf 7895918115861830975622) (lf 1116978478823964700) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543157) (lf 7896161319033439420456) (lf 4362543157) (lf 4362543157)) (node (lf 12839492372788973043740) (lf 8781496930589865377800) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70926889607261)) (node (node (lf 121508719763613) (lf 102265050841116) (lf 121508719763613) (lf 121508719763613)) (node (lf 7084401006900703232156) (lf 1135039059573309492) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 70925010214945) (lf 130852219371546) (lf 70925010214945) (lf 70925010214945)) (lf 141304359002361)) (node (node (lf 12148121763) (lf 136352327729216) (lf 12148121763) (lf 12148121763)) (node (lf 98531217821735768159698950) (lf 1112466082901360648) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846266603) (lf 9445723842328297963546) (lf 16846266603) (lf 16846266603)) (lf 3244337))) (node (node (node (lf 13356032135) (lf 3449251) (lf 13356032135) (lf 13356032135)) (node (lf 35737416622125) (lf 900812294920142876) (lf 35737416622125) (lf 35737416622125)) (node (lf 1108007568553951430) (lf 1071971072536854608) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8121131061)) (node (node (lf 101165808427144) (lf 864786795295408174) (lf 101165808427144) (lf 101165808427144)) (node (lf 16711622809) (lf 8264925065921484406828) (lf 16711622809) (lf 16711622809)) (node (lf 53332690034775) (lf 108861046964236) (lf 53332690034775) (lf 53332690034775)) (lf 139105067180253)) (node (node (lf 105014166282395) (lf 136350046027806) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953575583) (lf 1080987068756918336) (lf 12953575583) (lf 12953575583)) (node (lf 6778806307) (lf 129754184122416) (lf 6778806307) (lf 6778806307)) (lf 9482770506747171700960)) (node (node (lf 11342766215) (lf 123159664394326) (lf 11342766215) (lf 11342766215)) (node (lf 745551) (lf 16577036300) (lf 745551) (lf 745551)) (node (lf 139104396091621) (lf 7674737344151785357360) (lf 139104396091621) (lf 139104396091621)) (lf 3350935))) (node (node (node (lf 1155085) (lf 11275427880) (lf 1155085) (lf 1155085)) (node (lf 1080969475564880040) (lf 963880281889751068) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1549304248956272664) (lf 8781280757807751200776) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 1040503)) (node (node (lf 8043618172539944263818) (lf 16107765899) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723839311931) (lf 9371810775139363586092) (lf 68723839311931) (lf 68723839311931)) (node (lf 123710025162911) (lf 7674566187574735667212) (lf 123710025162911) (lf 123710025162911)) (lf 9445872513899808129212)) (node (node (lf 53328528793625) (lf 98967589650476) (lf 53328528793625) (lf 53328528793625)) (node (lf 96716463925156082222497824) (lf 1117019164847833190) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16443613413) (lf 120960238452816) (lf 16443613413) (lf 16443613413)) (lf 3178765)) (node (node (lf 12416524425) (lf 16913399932) (lf 12416524425) (lf 12416524425)) (node (lf 7449747535) (lf 11812134960) (lf 7449747535) (lf 7449747535)) (node (lf 140203907735783) (lf 9445669823322025230406) (lf 140203907735783) (lf 140203907735783)) (lf 3293515))) (node (node (node (lf 5704491033) (lf 17046790270) (lf 5704491033) (lf 5704491033)) (node (lf 1515699) (lf 8264898036627138740254) (lf 1515699) (lf 1515699)) (node (lf 14832853147) (lf 7674539163777948139528) (lf 14832853147) (lf 14832853147)) (lf 8523849851)) (node (node (lf 6241394717) (lf 86871619387416) (lf 6241394717) (lf 6241394717)) (node (lf 106115557187765) (lf 9298276000423524368428) (lf 106115557187765) (lf 106115557187765)) (node (lf 53332690051105) (lf 8117504218126684389388) (lf 53332690051105) (lf 53332690051105)) (lf 9445881521099733975230)) (node (node (lf 106113677893785) (lf 102266661453876) (lf 106113677893785) (lf 106113677893785)) (node (lf 9445602264933595545760) (lf 1117024663345496150) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1108016365720617126) (lf 8117288053041151606810) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3326235)) (node (node (lf 59926672416781) (lf 1080958478769815576) (lf 59926672416781) (lf 59926672416781)) (node (lf 22549364817) (lf 14764925020) (lf 22549364817) (lf 22549364817)) (node (lf 141303419363537) (lf 9445732885811436437596) (lf 141303419363537) (lf 141303419363537)) (lf 3277149))))))
set_option maxRecDepth 524288 in
private def p31402 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17446987210e5623644778161112a053c45448d382aa234c73f816310fa3b3473bc1551d3e14f2469cd430a3a3aac4694677857e19da704c4f11d51221e02e833f01360522437c86f11a63a8c446486f90de3a94443486f82ca39da26ec3410e5a0e0a0b1c16310e21374704886f10ad382675484dd02c605547044ea982aa01740a58eca90df055402e815f10ba0cfc0a4809b089e21ba704c2b70e7602e2517c4b71d8d1cee00f8017079e025c51744dd82c6055443888691d52059442688570593024c05c41638592058c43442c98e760b240b1815509ba3b547628e0910b53b161c08ec510b60c442568865010221b276ac15710ad1376164815509ba3b461c1829101713b16762885a89bb0b246a182b9056e1cec764887b10ae1c1c43f84dd1d9f1144437473b8e762172164c163059221a2763c05d00b63b4466781031b090b2639e887684cf099c06182c89d6f099c164473b82c6055402e814b09be3adc4378869067e1cec0a4887b0126114442b4eb782aa058c3e08868909b0174425c285050205223e0c05d1d6d058e0aa81631a861c2c3e08e7f10fd1f06767885c82c71c147678ec702aa017402d885d1cfe052c25e887f0cbe19fc76983310dd2215c42581630552213442d87c102520b641b04ed380ba05540498149050202e2768c0e901da33b2767cec706a2055402e805b025e04947424ecd880a21aa763cec71d9a148c6a18ea70e161c5443f887b0cce2a92766cec71d972174764cd3d00ba04d46884ec782aa017473f814b0a46350c385887e91af39b446b46758cca0af433a4ec5823e21a442b82b7172e3b0e14883829d83060c1c04ebf90821dd475ec07301953aee3e5881a9d731b5c25b4eb7867e0e0c14281489d6b032c759ce130ebd3ac622c88569d5f026c756c4150885220e45988b908b2220a3e3c7c70f922122755c15500ba007c00b83cf1d52052c274834d029228bc438816510ad3aa642e816110e13a9e42e815d10ad1e9e41f87a68f6721343d94ea582c22202751c15d02ca229244ac8ef02ca2252750c349045d3a7e2578e8590b63a1442e4e9d80b632e274dc86910f61c3c43f4e99838215f274ac33d1d29398e731885a816b0a4405a4e978cca0af433b4e95837a092c1174e938cca19d2748c6650ced16fe32785bf0db13a3e0de82389d1b0d2c2f848d591d223cc38c88d49cdf193c7374e7180b639c273ac71910d1391615a834104aa0df2478ce451cea23c2745c10b19a939f638a88c48f530d1c73e474f8e9e1ea2744c6670d121bea742c15910d1398e02e805b1cc6017402d8e849d0f12b40924e61895e060c7304e8581f6039c07f8cd49d0709ac18982ad0ca609ea730c05d00b639823d5c6690f5523d647a871511a93a0643e871510d139fe02e84e3029539f602e826d0d2a0b5a73dc05b04a6085c00f85c1036139e62e186de91e3236c38c88f09cef057c4514e758e1a1c3c46945e58bca08ca419c05d04da20ca739c26b055a09ea738c5c3042d39be2df86da9cdb39b4477871511a539b6389871911b1053e049834d0291052e0a58291029d398e73181091cd703cc6664e6982d21d84733c8430f0d399632986dc9cc7017402d8ce101de35fa419c33b059d1f0e332864d056619d23a8c751106618623d5c5430af90d7e13e87ab06bd1e963e188470f49178634a86fe8aff07142f0857e9cc30c640944e0980ba016c09248f984da382247bc8f711f21c2c46b4e098d2a382272fc71711ed39760fc85950b5d08d634486fc846708cc147823493f7280422989fa8ee320b43b846e388fe037236fc6e30c3a1b7a72dc26d0d1e0b5272cc66b012e10542204a07941a281c17689ee9caf19943248aa69cab09b41674e4f8cca393a729c6510dc10d9619683651ca309f43d5c7ab0f812a863328aa0870b19a40e1854b0af502fe30e862f085902de05f8285016d0e061c282810701386e006800108ca04341e480671c361f5a727c2bd0c9619e25cdcb4517321c2c5cd4e4d823a01aa57acad70e1e2bd2725c2bb03c5206605e814505351d363a6881880db016c109806c9c930ad40f187af851e0df23cdc2b90cf508a6114827d0f3620fc3d74e478cca0af433d4e4591f223b438888d6902b207442188149c8708140364aaf838215fa553c2bd0cf128be049809109da28a61e98022944328845148a2f088e28d2552c2bf0cf52a8615f8678953f2a7c5558aaf088e2a9254fca9f154e11245504a9f889a114c54f4a21943e28ac2248a20943f11342298a1e9c8319243394e3f80c6091471ec76110861e7271dc05b00d91e4e42087929c731d9471bc82d0ffd1e5e3a687969c6b18242064e33890218e2718c5fb0b3617223cac8430f2938be24283d69c5b00c40234e2b8b2e087c0f346778c8e19da714c84710691f2e42087ca9c4f210c3aa4e258b2a16b2711c2771c4309f43d187ab909a1eaa70fc1dd00a9387605381689c3721043af4e198bf6385e1f5840a9c1b0d343448e0c9c2b02c414d4e1390821dd2708c823101a1d9a707c3cd0811383633384e30e461bfa705c66903820a6a704c34705ad381e1a3869505a538160ce80229c070aec04b84431c0202ec1f6803b009e0eb25cbc2b702fe02e255acb970b0a2ad25b3c1c10af5288e2298459089a288c5b38e01812e11020ccc1990045) (ReplayFast.packedGroup 6 0x38c37686f505a13d8e275866b0136110a2a6c1551db213b427884430dda1bd4142828d013a18e41bd886f07ae15340114f5d8d3a148423c84b3084212dc07283d91a4e044c2148f5d025e3ce41dc8d151d7a01cc3ba88410ebe1dac7b18067010a02ac62a4f638052009c62a4f5d8a4211e411d83d91db213b422182850522025c7ae837d031d3d8641e876e9ebf01cc0674f5d87b2148423c84ed1db21a7425984150886025c278840d0e5a063a118c1bd04613d6e0e78f5981563d5e01380489eab09b41684f419e82354a7a9cebd02ce1dd442087849e8333747a08f4a915711e44554f419e823d0a7a8c7ed0f1f1efc3c74f4f9e9a0f5a756c66b1d593d362d185a10c713d2e6ac86b11aa93d260398f47858a033a7a2c2df03d13d0e1ee8d569e8335641ef847919ba1a741ec86a917e2356c6ae85231e7f3be437884b31d5e13aa6eecdeb1bba0f946ed4deb87be0f746f54cdd99ba351279ec1f30b5d3c6602e83d699bb3c6466e4f398a5e102278cc1ed1c763c4a66eccdd1e723c6279dc0471c4f389c40e4f3987820efc6ac85af104220b43ff8e4d1aaa042c78d4e4d80b63932763c52b1d8d3cde37c84f09e6b02cc0ef80589e6714bc798c3b908113c666ac8f19197d3cbe37885f29e5b191c3704cdd99ba03f46934f2b8d1e0b4266ec1ef19ba349c1a983c11ab216bc410882d0f761ffc17d805b077e0b1468a806b022e3554288849c9e531414056817099bb337478983c11ab216bc411880d0ece019465f47b990861ee2793c4fd09393c962d78f2390423c8641687ff1e353c7e29988da9e3b14cc2064f1b8846127a78cc0291db53c5e10b896c9d7f0efc75f881a9e2b149c2064cdd820e03f466e4f1383fa07ec67d4f118f7e1da2787c0f500c93af61df8ebc8f1720b43c54ec99d9216ba786c79d048d3b26764881a9e17210c3fd4f09858a2642783c66b08853c1616289949e07073c0234f018a360ffa76ec81d10863b7277fc8211c6e127277ec4f707fd3bee23c84f09df311e4378852309e13bde2928ef68a3f147c1ff4ef7823a11e427884b5096e1bdc77ac6510db53bce082849c9de3009476d4eef8a320ffa776c10100c93bae3ff882d0fd20ffa774c0651dcf1da43df87ed07fd3b9625789a09dc700940314ee187fe092476fc7a10fd53b763f283fe9db70f047544ed98cd6199c27a4ed78cd6199c2754ed5851618d42bd4ed380c21d7c3b0884110861dd43aa80cb0012011a768c11f03213b3e13981b09d9b0094023477b905a1dea765c0650ebe3b264208775058a0332763c6f109e13b162868cc29d6300ec1da83ac9d5708bc2fb4ea99d02018a753c20304ad3a963588201021a3a8e2d78e1100c93a7e704880086ef0db41bb829a9d0b09c413780229d0338442d74e7f8a1a146c6da4e3f804a073c71f47a1901a1e826ffc7ed10060fdc1df849a9be337c473f85010a1a37fa73fcdf11bea13e46fc4df18a0614642878df08377382c14d83ad075e06ec1e783ed004610742204e77805203ec0304e6d80aa014c15d80b89cc314541ff4e5f8052019c70885ac9c13203441144f3857602f2277c4f3079613ba6ddc3cd07a213b2517c5e30bb60f5a47dc0990881178633383470bc11bfe33386fe86170c2c34786da857b0af40f148f784d60ac413d42cf80ba09b416748db8bfe1032467c8d10e2a233a46cc8f711f6236438388da91f71c3c38a88fa91eb23d447948d791ae39b472f88ec91df0a14140815291a73a0443d48ab8a4a12da454c0630ec2210c3aa80448fc31f841e448a780c621fe1fb885d8ed21efc3f642cf868a0b3a395c34106f9058e43e885d0e56350c0b183d31a72229c43888a10e12144c15c887f1a760d0425b811f06f9229e02d8cbb00ba34440c180ef10b5226616280f51131228e41e875690bb217443e872b1a861e6c450c87b0e2621c23cdc6650f35217676688768f8319bc43d467b8cca19ea395c16306ea20cc1ea805b10fa219c39588a302ea217445282e505ce219443082170356171c39c887b11421f02452c3751a69228e438887d07a612dc42d849505d236ea450c3750e5621c441988670186216c0bf8eb08f8321f402e8d8105ca0b9c4328861034a06ac42f858910e51cae419886700ba060c0be885b10ba0ba40618d808e4308bc0e285ec82c7348c0a7c16310fa1cac0a7815506321c841c0472b8e56053c0aa88a10f821c86451814f02aa1c943908ea89143228c0b183d3145e2282451c16310fa1cac0a781550e6a1f063e0885c8e57053c0aa8ec90e56216c0ad81571d8e21c442b8523110f0adc768472b9d92053c0b1872b02aa1c8443e83190e4a0e02395c14f02c6398443e472187a60f3c278888709d519de421881c829f053c33b872102aa01741e9814b079e13ac04d884d10e221a40b280b910ad1c860b1887d0e4219dc02e81550296137c426814f0e56350c397889590f63b3c42b472b8e0a3a4474d47219da619de0a7816302aa017402d872b112a19dc46c8721114519de6a1816307a60f3c4528ec909ea21fc387866b1d4e21ec33b887c914b22ac454870f114e199433b8ea6912b1cac6a1814f07a60f3c2788ec9114a228c38888aa8e57053c1e983cf1c12055402e805b1d523a142918124829f053c43b47219d9239dc2908ec7024a226a0a7c16302aa)) (q (ReplayFast.packedGroup 6 0x1bee33386fa85af09b416b42d584da0b52381c6670e051bf633386fc81bb017406e406980b601a233cc6650cf119ce33286728e03199c380407d84e201f213dc26b04f515f6334857c8b0319a42c045798cd215e25b3c66916cd15ee334857a80d7016c0354e018cd6380221fc66b087d11063358440888b19ac222462b8c563b52405c82d10153ad607780731d6a019a7ecc03b03ba3f5e1da80549fab10ac7e9c56307293f461f783d69f3b11f47ce4fcf8cde27727e6c0b303c201427e5c43507920e6c3ec88430f993f261e584b4905f20344174fc787760e427e2c5511f8716540fc8e5e9f831b9c2eb4fb59f6a1f323b0c8430ec23efa7ddc0371f753efe0fc80629f7b0da4116825e9f7700e414d4fb98aa216ca7dbc56b0b153ed642187611f6707e40334fa9804e3ea27d6c0251f593ec605587ed008a1d763df875c9f5f19bc5ab4fad80c21da63b487bf0fda0fe27d5c0610ec2210c3aa8fa9815601127d3c64f0db53e96296840c9f471ac424e4fa1815a14440b84f9f80623b92714c27d0c3238a43d64f9d88f618e27cdc00f019d37766ee83e107c637da7ccc12912313cb63cb877c8f6309f43e487b09ccf1d1479687468eef210c3bb47fb9cce1fea6becd7d19b633440768cf29afb35f407481031b1535f66d580f71af93e5e3aa8f95839e3d5a7c9c7551f23210c3b04f8f86ba265a7c6c0b712213e2e1ae86a713413e260138e2c9f0f009c7724f85804a1e1a7c1c10b01e23462703c26d1c0d3cfe23c84b49e4b115424f4f1b8d261bfa77fc6b10b5d3bde01281cf00c638f671e82489da7009476942d384da0d1416947ff806200943ff80629dcb02b40224ccd999a0404075810519a93336772810d01f23332772cce101ea35fa3ddc3c1077e1ac43dd4ecb8c5a168c2be85f69d93268c4cd870d133d3afe28b849c9d7b09b41694d9b858a2b4a41ac6a90d6235ba3bac775010a21043b542d186a6091a0b5c2d107b605ac6a347ff8ec2210c3aa8f0282d705ac16883e107b635846b188350282345c07883db07c235840a08d17025e07f41e083bf0ffe3af46af47ff87b60f846b08d9b0282345c09781fd078204743ff88aa9b37050468b812f03fa366c660483585a20f8c1ed8d6507c235840b583d9106a041c6608ebf0216357a41ac2d107b6358c0fe83e31aca0f846b0816b07b20f041df883519823afc6af86b11e493afe77c8ef6906b07f41e088351d4a357a41ac3d907823be441a8d669d7b1ac47644d9b877e3b2a52ec18d03120adc1be48358d523a8a40ec4150c711ffe34e8ebf0b5d1eee77f85ae8f0f073c716416b85a20f6c0b58d468e3b20d430c416b85a20f841ed8d6105a20f6c0b58d6285fb3cfc067416b82d60b441ed83c1077e07f438e835314ba04bc6af86b1020a16bc40e8821108620b43c387bb0ffe0bf424f808102cd29761a981fd07c60f6c1ec83c1077e03f46af8d650d6216bc410882d0f761ffc17d849d09ee145c6b386f109e212147c34a57858a366a429c01b035d1e0e00d81ac8e3b07f40b582d107b60f046d886b10b5e208441687ff05a20f6c0b58db102160b441ed816b1b620efc78d44df90221e0a0b5ca5d1dca14ec168816b07b6358a0b5c2d114ba3af4772823b07023e141a9847909ee0f6c1e081fd1ace1aa42d7881d1042210c416878710a61eec38e8f8309be03f47c1812f09ee0bec0b58f8908a2295a7c1c0fd00b63e0c17d4f89822e3e1e1628d169f0b0f6c6944f3f801e07aa772c2d114ba0f6c1f085231ac13af61ed823b1d7a148c1c08cc11ac634a46b3810106a624843548ee49d7b0f841ed8d6094bb0b441ed823b07823af41c08f3f1ac634a46b381fd06a61aa42d78821105a1eec07e83e107b6358423c83e31aca2fd45fc805b07b20bec16182c514ba345a7c1c2c3058a345c08b80de94bb045c52e80e1096a0f5c03d86511e993cfe1ed83c11982358c6948d6703fe1aa47408eec90471aa42d78823101a1d9c7b74ebd85a20f6c6b182d107c60f841ed83d9078207f479f85af10362084420882d0eea1eec7c1805b17f22fd46b08d651a5211e477c8353025e03f475e82fb1a2e0b0c08b80e1096e01ec3638f4e9f070f040fe8f3f0b5e208c406876705a20f6c6608eed1a513cfe16883e307c20f6c1ec869d1e7d3e062a885ac9e7f2fe46b08d6508f23cfa7bfc42309353df60e78f7b815a3d5a7bcc1350a0a38727bbc49b1eeb3c2c3f24f738aa210841ca4f4b903a210c3f24ee98a2a040c77442d185a2351266ecee700c50b4666e82d11e953dc629388da9edf041c0324f6d86f63dae14880ba9ed302147b3c7550edb210c3b64757907a1d5c7ab4f6587720e427aec29106f5012605581cf004e01241248f418eae20f43cf42d185a23d0466e8d590d523d742968d5c9ebb1aa47ae83d911b635727aecd5707ca356a7a9c42b08523d32789c7650f1605c2757c4b30856110e2148f4e85a33d0466e82d11ab21aa42218d5c8a9b19ac75744438d3a148423c84b3096e04746938353022e039411d83d91a2a10ac21480a9088604bc7a944439db213b42218097013215323b7c0a901090b4666e8f411e26356434e852108f212cc21084b701ca1aa47ae81550246357402e835307b232fc776802901521d843b18843107a1e1c3b78167010a04bc03784f117da) (ReplayFast.packedGroup 6 0x11fc25a512d8a46403a846d08d0fc944ae28d91211dc944a67888dfea24f0094892c10300c1448e01383db0a363e7c890d10707ed447e34e84b6a23b228c7d4500f87e2403a062c7951f2216540fc87d700ca018c062800503d5446e71b8498a0eb173c2e4868b20e941ce2429072a2333a0c0da5117840e0982861d00508ca430a767cecf0111445625991138b3e16742159111885218e27d8c0271f61443e0558084a21b0de4130510b8a2a0fda884cf1f0b261f62883c75d0fd9441636584b2a14b158485251038f9e1f9a880cf75094143fe3f583f8a1fb16b47088062a1f720ec87cc85d00c543de23587d690ab0fe442a87e48a8f151c2a18023075e0eb41f688faa1eb148c25b50f387da3962878c3ed075943be15880b8a1db006402b50eb890a0542874c46301c1439e2cd85f29fb73f6c3d64ebd8016011a347c68f1d79439619982289fef16540f98ff70b59438e2ca874a8fb31f3c3ec50e18b2a1f5a86fc3ef1e9d43762ca81f303cd436e2ca81e6a1b31e5c763509581c2425406e50d78d4e145c25050d3a1a6021286ac4b7096a19443458638a1a7002402250d180e6429a34ac695068e1bf2867c7f30fa1433620a842ca197122424390c98aae157431c50c78de213d2862c031004e3c7c80c8ee4a18738dc1e450c18cee42ea5cdc66f173542fe08b806aa17b026c22250bb8b2616b27fac46b214e13fc7098ff4a17311c485bc3e50e9520260748471026a135440388090eee1f3c0658009073542d63b98802a167008403781b104e6020a858c41d1e0d42ae8558f9e9ff73e7c01883e1086a3fea857c3d701c21a5c7aa50ad88f212ca855c7551f223ad23d1c439083d0a863a882a10f4609da854c1950535429e09a847101953c7e1f18f1ea14b081c0da50a3803606c2850cf4d20051dbe211876ea13f00fc14d509d816e23f284dc073010942662cd900380ba400a84bc4b901c242561a28810a12702dc05388fca1231584814508f856202f2846cf911ced422e27e8498a113084c03450878b363f42842c7710ec9420e326827aa10310d483c507f886a07662b58b4c837706ec0ec507d886a40148369078a0f714c425b507987c615ac1cc50778b3e41d62ce8638a0e7050406e507184e60222837c561040e07741ca81b5035e196400d8051016609ea836c7cf0ff941ae02e847f07ad41a621a839aa0cf3e7431c859f07ad41963eb8806a0c717242e686cb0c2541860e58046a0bf00840d7505d856609ea82dcee31f263b3282cc1f100c5415e10f8e3ea0ab07c40335053839e02ac7ab875b0f4207c4828c21f0489413e2438638a09b1b447ce83d6a09707c47714fab806200940848faaa053166c1039028a0931754414882b0f2a1f3c715904780160e72822c6cb0b8d410e1da883f8ac20e420ddc5fd07de166c01d83b520260e3c02a83ab016602c472c81bb0df208b42f941d980760ed48098391071e01542ab81d90af620fa820c2af0cb209ea106c20d1c7540fe34e85c6a07b15841ca503b836209cc04550398e921d1c81bc6890e0540d61a386950e0540ce2a1857aa0630f342e4502f8ec640b64518f58a057105422050298bfa1722813c65911ed3f1e2b08fc69c2b02cc70a500588ca4012812cf1100c1408e3af8060907f20fc1d750218cb223dc028501f90161f4280ec55d0b9a19441ca501b8ca21b7280cc7cb0ea5405e2e684b1072940561028068a0270ed4808c03b00a5403e37884eaa01b01cc07980caa0171a6416950098d3a16c2803c6a70b65401627c849aa0070fc471750018076008a7ffc3d110593ff635385ae9ff71d4c3e5839a9ff31fc43fe4ff78e96206a7fac7f909353fce7dd80508f7f1ba43df88509fe30de40c74fef855239427f6c19500453fae1bc860104bd3fa62b8854e9fcf16bc7f2c3c709393f8e2ad85630c713f86242882c9ca339441b14fdf8de21d127eec0b103c13f6e41785d49faf00ec7eb4f718212019279bce1308d6033c008874a9e5711ac7af4f1f8ad60e7277cc39d0baa20bc3e94ecb83ba0142763c0e3058607aa75ac02500c1390e34e88aa9c0711c441e4deb83fe3b8a6eec1ff108d287e1f783aa90ab3e44423c02900c5210e34a83471ea907860ec81e105352066049881890831894765483f882a380a41ec0291d6920ee1ed83f890730fac78f483787e23dc2416c3f11d8d209e1f88f36902f016c721481388b2287a374c65f0dd10e7e1c3839e87330e1c1cc439d870e0e7213bc26504ed0e6e1c3839a902309b479547db9bba0f6c6f547c987e23be23dbc7c90f6d1efe41f87da8f331efc3cc477f8f7e1dfa3b9c7bf0ee5150642185408faf210c3eb40159086005223bc81108ed1c76423871c8f6b211c3da480d901a21523dec80d0f791fce41687f2900b20f440b47f1907a1fc23e7c83d0f9d1d2e420874a8fef210441347df9082201230cc83b0c311f7641c86188fb720dc30c45419026150223bc7f708ed0f263ee83c88fb31f6c1e447d78fb20f223d6c7df07911d2e3eb83c884fb1eb413e40158e96005276ac05d02953a66087806a8e731ce43cd4e458cd23a6247dc41d11f508d633382348aff19a42bf472d8e5a3912371c05d0dc52a963328aa49c8319947204aa78cca2a9a557c669155d037e02e80de81b7017406d40e180ba0382071c05d01c5))) (q (q (ReplayFast.packedGroup 6 0x2704725845112214a164878451137d4a0e32586729e9f10a42518f4ea50315441c8476187be0fe43b087e4a4ff180c70b4f93804a3e147c991e8a4fb0e1c23283e10e9549ee80d85c6a4f300c4834511da23a1d8a93bc3ff24eb441c7ac51298a1a459c0848423225149ce1d983e7081549c61da838ea0170ecc20340d981b2402a937c3e9081949b6297840ea4d7105421f52698772102a910c6030772385a2fac3e9244117be2fa83cd0bdd3fb601f8feca0d30f848345267812e02e2743c7010bc20d041924d7d8d061ad2666c0ef01e634223e3cccd1af91c8602e805b1d0d0d8e1ea83cf0e4208ca155c2ab0c7a0b7c34183630f8e1aca426c05d1caa0b54140861d0cf118fe31f82768e631cc415c8e90817b213404980bca4cb0174931cd25058a343a930c05d24bf03bc68e525d823e495292dc01f24b307740d752578c8e19ca924c05d00b634840778cca8dd30174924467f8e1619fc37447a584ee1e941b14f9b868617ca73ec01f0f86391c0d841e98c922a820f2c7931c2607a40f283c71f35179647a88d90bca22fc73e88c2a4ab1b3c25b52538d0e1ba28d2c5fd23490ace32682b290df055476a886e85670acc33c52518c064552927c6591ce5493630386cd0b95492e1e9852f096949261a18e54a2a3017402d81230302454409552478dae172a75cc11f1d7145461e982b1023e09ec8a8865909651cae43880228e530ae4394872a9edb0adc0bf8f6ca48b03ec03252438cde2732920c64b154148fe37a814509e148f614884409e5b26b45528e4700b1033e23582c5019e3cb48ae523b862a0e0291cc10300c948de13c81df035948d60909222a46707ec0868064a463018c7c887e5228948be36a8638a45711e41f4922aa45b1d8c4518f5aa457148427852299e9a452a913c20f1c7548961a981051f41488e10780689c3b03fc70e477d86aa1df28aec59722b948862948408a42f146c90b521f815205a279bc2c50b2e3cda90ec0730eda1ddc3dc808301920be60ae82f8a43711ac06752199eea127290bd08d07fd48563f887e6a427193447b52118d5626ba907c71116714836337850f16ad482e00d8385075948263738b9090631e64418520787ce0edc01d83aca40b10144e652038a8615e2768c66f135938b60188e2d20323c7a3bec6ab05f50f161b88ed087870f0c00883c5019e0b143be879703d545e608d9178819f0b1407c80ce827b01dc09e80dca403046c03451ff83ae06540d651fd83ba098243fc87f22cd467627d919ca3f70dd41b88612a3f31ac42c98e80a3ef0ac405d51f587be0fea8f9c59503ee0b141e487ad0ef61e5c067800f22d947c61a98248819711ac07680caa3df07cc2ca83fb1e9616b28f6c3b3071947ae2908408a3d307fc03151d186ba47422abc5570aba3e7425951e783fe3b6a855c025020642aa8f2c3b3071d478e02983ab1cdb025c73651e1893a40968128802a3bf01ec20f51dd8a4e181420351db8ca210b28e6c51b015a47341ff4eb39d6601828ecc6cd0b9d441623c85232209460e8c18064a13f00f484f51d78052018442e883aa25f045c89751d5858a2b3a8e9c09309d90ff628c83fc95cb2bc422b8ae4a3a314740b851cf90fe0182890d1211f5147368838f56a397025c78351c9925a24a42c489169153009445440b5856e02d41bf51c7925a114c493439d873a440c1fc51c587b6470e28d83f6a38300840d851bf8a120fda8ded0a300a146ee16e8980a37312ac32886d8a36f0d3438051b5824201a2878cf0721e211028d9c04f077546c62208812a35b3f8c1ca51a5840e453a566c073005246940674acb84da09ac8d64ac9823e0c920a9c15315ba2b3416d8ad482a7054c56782e51595054e16f82ef159102560498152812302540488022a35f047c36784baa35b047c1ba86cf06451fa63bd87e8a35717e48a751a980e632da8d3c099004546963bd876500cd468e33486670bed25a64b58969089a25ba8d0d1a1234628542268a1aa34711442278b56a3432d2c509845916a10d963a78618836f09040db8364a33f14048cec3dd07f9466e1e891998bf2171a8cbc74f109129c62c38a70a32b1ecc422519387a20f2c8c8c6690cce17b25b7c5011ae12dae01e83ac96cb01047424a21848e05ac3d090fe902728844098b65089e112c5b74b6596d611545bb481388ae204c2288b6496bb2a745ae858916c1463e1f585ff080d46362119184a317164c1ef874aa31307fc2d7518781ee11ac06551858212459c8c1ce39093546063f283f8a2ff11941ee87d6a2fb14341fb517b81d207fc0325179841201a2740ce8100cd45de1b8825ca2eb044c3715173890a0504276500d88d640328b8c423200945be1db8408a2db16540f5516b8fca45a67c891678052042403051658e021bec140861d1d25458e0e2857aa2c3121406f468d8d161a341eb515f803606ca8aec21f03d1456e08e84b4a2b3395c7278392a2af1d1c3a28647154d4556297840ca2a728bc37e51518ca623da8a7c59b0b95453634486fe9e4f1194793514b88f245261f883d6a28f0f042d6514587be0fe2884c3872211450e01891419e3e440c41d513f869a1c0a89ec51307e944ee0f68066a2731a7425951378b221a742e54dbb879a36ec275834d0df944d62cd85c6a12f425c06e513387a21722898c113225f) (ReplayFast.packedGroup 6 0x25941298996a7ff0b149fd53fd850208e29fdc3bf07820bf29fcc1351a2d4fde28186e716f14fd65f68bf10c714fce10591d8a7e30f4425c53ef87be35ca9f6c33b04bd4fae35584a09e7f148479f42fb8dae1732163c6a3058e0bea97fd3cd1e964bfa960d2c102cd4fa61a085f2a7c708ac9f153e786e6098214cc299050e02e29f2c26b04de06b29f1c22d05354f86070807b0c714f7e7488e930c9612e29c0c26b27014f762918fdea7b7080c08c905f0dc54f66162916d001e03229ebc37304b94f5628d8c928e231b94764870f0e2227329e9c12b03214f462d283d69b33043407a8d988e0740e48ab8aa70c3a1c0a9e7c3790c1609729e6c6a926994bae10192eaa7971fac8a24ea786e23a9a9e4c43516f14f1e353934ca78b080c12c5343a6861d9a029c01b00a54f0e71b849ea78300ec1d753bf814202329dec5930b554eee29784b6a773199c2f753b788ca12629dac0ef1a2d49461f59250a7670c1c07053b1878e12629d7c2c315914eb62c986a91d514eae7048e5ca73b0dc49ce53a98cca199c3a34093812606429d1d3a30975024e049818ca74f1a743a453a58c164e7a9d1d2410e914e8682780e2a73f14cc2074ff39c2a3fca9cec20304c10a9e08682a6a7370a0c05d53998a5a463a9cbc1031d7d05b6074813502d93afe3538ebe8cbf197c33085d2a72b11fc08c84b6a15b148485652918a0a4cd2767c00f03263b3a27fc4ff25214e4e16281e4a7231f948cf4efb8a4a3bea989c113262520461ba811103150c0e0c6833b060620429c7c109271b1a9c740538587c24bba716c1cf1c594cb699687669d6703a47599384a7170d740b8416f8a160d740b7538984f20a6a9c3c47f01c54e1607490a6a6f70f7c9bd447780ea01cc23b5383823e12ea9c0c2ad05354dfe05580f301094df62928479104d4576162915ca6f7164c2ea53798176063a881d19f220641a29bbcf4b07e948061079200a6eb19ac33384eea6e707f435885b2a6e315ac2c6536f8e4a08d29b6c7e7233d4dae32b827aa6d3409c13d865309754b9e05992e6a6cf0cf41be4db386aa36ca991c6b126454d963bb90a6a6c70b2c14d53618b260f8c3a5535f8b260f8c3eb473d8e7a0e029aec353262f02a498b47dd86821c0223bc4770fb94d6e1eb93598d2e0b529abc5770761135e09784d6a3e307f48f85355832e153a79ec5951e794d4e1a9824681d703ac0b853518a1a0ffa87ac47921e94d3e358934d8b2616ba9a5c52309653f9e0fe86b1020a3f9a9a4c6f70d35091e10f81ef048d088e1118e28a68f11c48f9534588d6462a9a1ce090b654d0637885230e8d4cfe135826f03614cf61fc8edf9dbe091299dc295050602e299cc56b26194cde0ef81d705354cd621a84d4a667090c11f8a8aa663104c71442d183fa0b42997c7eb265b20bc986532b88d603e48f9530d8b2e4c32671c51b19c54ca67048e24a64f07f477f532591f6008a712c1f31c494c862359320a64705c43fd84a08baf087c2eb532181da126a98fc09300ee1b8a0b6c35d0a1605b298ec27301194c6e03b80e2a633045c23f84b8a62f03f40b84775814e434407380730ee9135609a847109a94c5607591f2a62711fc06f5311a1aa0f5a987c11901bd4c3610f85d4a6170cfc1bd530986ba09226bfc0ef01f604246bf530784d609bc0d9506180564184429530588d603dc24e530386e20ca2980c3d10b9536ae08481071b554bfe1ef83fca5fb11ac2328c80a5f7082c36b85cea1f343e41fc52f987be0f6c6d752f78cd20ec297ac20b248d4bce2e383d109654bc61ee92ef88e21d2a85bc4650b2e42da976c0311e3d4bae0ed92daa5d309c413680e0a5cf077c028504f8912413a972c3d10b994b8e3f2919ca5c319bc23052dfa2be4b76329827aa5b709e40da52d9a11a451296bc3cd0b99494e335809b053548fe36b811f11553f061f28fc0a3f31b9c4f04f378a6a0632313c0f91e6d0a9e10091f8836f0a9c0db45478c4e151a404c3e110113a1e7448e86819f07bc06742ab8e2a0aaa566c0ef159944f61ef913c9feb03b47fa4e7d9c8239f2787c52b247d0f0e00983c28c7f080478745418c163e921c4c3890a810a96152863e8cff0cc433f4337866e494a8b7c3e722dd47761f491dca5ab192c33c51af8a6246ba7f0c1411fc13cae0798f2aa5a70c4492752d1812e3ab247dc66b11f54b3e3248674a59b0f342e549e78dce268e4f289a30e2a279a965c37104c14b2623f8fd09c3f00ec1db8e1ea58f0fa42948e34a58b0f9c1db840aa58711fc08984b6a58304bc0714e8d9d1a17b295fc13f06d2063295ec3e7076e3ce295dc54316cd4ae623c852509694ade0538082a56b0ed41c852b38a5a101a958c47d21914abe23f811909714ab608882cb027e036a7eed2ad00a63f7402a52ad807200dc70a81e100b14aae0a0848502220372954c2151c754a9e2329184a54b141421a83e109a94a8e290840ca5430afc749485d83fe442c42e9238a53f15ac4ec529d8a36487a94dc3e707551fa68df87e921a14a66093806aa3c700ec1f383b723c54a5e1f683d6a52b43843f244a5894a0f5a8dfc3dd237d4a4e217845ea523119424e46b58ea2211435a50d181ce4342947c2130b994a366ff875d0ee6434a945c007001a011a944c0a72137039c84d528793ba160c4ec83a50382)) (q (ReplayFast.packedGroup 6 0x165445b8bd3162a2f9460f820301ca3f140d94b1583f209b413582c501ea2c8c58a82ef1cba3a0440d80050f2645b245bc635029207e42ca90eb13d22ff4601919d0fca19dc8bf8e5d116e1ac41018be4a8db07e442340c59f223efc00380c4a54f45143f290f90f2a45ee0028e2a93d31214136827113d145de1f88f2ea1ff1b5c9c150eb822651b282dc59b2295307e136826b06e2080c18f4983931a260c17289ce90eb0a2c13f948321d6081c0f148738472095a31acc1f1812416c5d186350516158481e883f21d6410c0268e4f0afa3a1443d88750b0621ca82dd05b29262eea82dc04317ba0a2c13f826f04e243fc0f181cf10be51dc82d50ff83da520a875c26f04d615840d84c45885a0e5260fd4871811282e105917693d30504071432389f64a9a0a4c14917760c8c60f8bd7181207fc4f487e51f2201948bd80e521d62f4a4f4cf0117ad21460f88bce864f1e9c4284323983e27a45058323064e1d9c3d08a59048a25ec4ae85c10c5625dc2c2897894b3087c608496384220c8228fc47907ad0c8e4b183230bf227a4108896c8647258c60f823b051209fc136826b0706311436b832301ca305c4f48a5900ca3e443f2851f17ad31165eb83271f221f9487f8e61188943fe7c887e50a3d0c9e52c896313d20c9c60f4bc58afa17da52cc14917750c9e11d806501ca08441934a0b8516307c11d8289045d258e60f8bd717ca0d4c11d8963051209fc1bd89810b8626724b1cbe5183e2f5c4f4823b051209fc1bd835312c527a60a48c1f13d207c40f78bc493d30844a414327851209fc136826b063e0c9c36683828293489c0a4415f87b64ca487f414982922f920adc15b02be055c52c415b9416056c4f44149983e2f5c1a9949304760a2413f837b0c62188c0a486e1130309b413589339302262417289a08293307c1a9828904fe0a34136826b28f2052405c806b13022624499890705ca057c4d084af1335526617782df1629524e1099482a5d30f1c24f4c1f97ba2f5c9749493183e523c5dd4c1f8c6a18dc3118631292652649fa8c1f293b1f9441d4c1f8c6a18dc3118631292652649fa83db070e30247c8947f03da031460f5499a9323022a4dc05b2001526601d8e85292e0ed402e8bbb07222f4c2a8859503f203a472f5493a9263022a4bc05b1d09524ea499495902e2eeaa49cba3004a52460fc948900c53bb601290f8983f307c03280e521d5307ea3f820303da3bb460f548f840a51faa46c5510729522e1048126a903039c94e52e997ae2f74a4092e9177603a4a428ba31d6a52267c887e51e01521e1039482a5d352045eb948925d22eec5e98e771f221f94097826d04e2038c2428bfd233a300a974cbbb01f6521a875c289051a09b413880db21d64ba2a44cbd7290209b41388bd328da11fc07280e3025e2eeca43ce770eca1e2c94e5485840e51faa41c26f04d615840d95481841a2f72a3fc1dd27c951f61dd8908a8f700a48e7500184de09c48005479822e51b2a3bc02b004551d60fc8c32a8e73adc0608124a8e319dc72e546f842a01a2a36c47f25d151ae709921aa8d341d436885cea14f03a4853518b801a462a804c551201212ca85cc55108420e4a853ce132172004485353ff9c2607dc9ff86268d6b041435a53cd8d9e351a3e2c2012799137e2c3845e86c304ec1b084df0f89519e37181191a8d519682f80dca8c738243f5917ca8c338e4250545f804a48c2a2ecaaf24060e140d7541da83a1f4a971d17f25c5516e85d93cb9c124f2aa2cc2091c75515e0fb934ca8ab00ac1cd531da07a4c74852545385ca020a9b4c2b126d14c76210931ca8a300c405588a8a887181ca21544f8d96513610385610c0e173a89ccfd5072a15442ad85ab1f3a44e2a25c51510fd51261cb8fc6a88f1a7425053c780521d8289ed13d1e964f1a958c47b256151167d49107a20e4512a21c6cb0b9d510688985c69c0704d4701480b87c610d493c86e70fa2202c2694ebf88d603b475f543f806244261f19108a87b0e1c232943b8fb249e29dec6a72779411e104811500d13aee78f8ebb0b5920ae08586b58d621282237c66f086a2dda236c3db07ea1f9c3f887e30f960e1c3f290e10cee16548bf846f08da10d41cc845d08be15a421285830cde16b42d581f70d691f3e2c983e30baa20a441587950f9e411c86d5439a0ee0bea9a5c6cf2695135626a90d0a38b39dc7c887e5238950de73b8f910fca46faa1ac1091ee2508ea118764a867130c2e954318cde2e22904c66f2411203e3378b5e89ab13543bf880ea6db4db4840542f8992174a9b6c7cf26d950b631786daa85710d45ba5429812e1112846d08d2385509e7a590baa84b07dc9ec54239c6e45c2a10c0ef1b15507e1bc8531032150661059418a83b20bc2e953d78416181c9eb541b81c603740888f54a833181c9f354178dae4e52a0ac5931cbd504e3679394a45f1b0c917531f82324c7a7e4c3cb1f923bd425b541195ea2bc215bc2b70171033608380ef18f5032606480cd001e0f1c0f5540fa816417a970c51925c1503628792e0a77f077442981b51d9609cc9df53b3836a417c9d9540b83b6075414d5409827e0b2c989540785ce127a94dc03b076e4a6a97dc11f06e2082c36b832925f606a4965540580f60382a01c3dd1ad15006365853125e54ff614193fc932f) (ReplayFast.packedGroup 6 0x11fc259473d830a1cf2668c2b119a2341a73fc5011cfd4da60cb863894ab03949b4916114aa29cc034819f833e008a683c0e5172a0cfc47b861d204e0ac413d8e8326d21884249952922c201ac70084c71a96041c683552981ca4da40358a7289270394a948492a843041c69a4e8b820e35226cfcd35021a03e466749438cde367a49bc45313c5131e74584c71286130c49b49c59aa2352c2838d46898f131426389c4972b0ac45ca9380829b0cfc0a64a55856229529c3c2b119a14d5e01f83ef26ad33460c280b8832b06540d74a7394e63344084942099a329cc6684d8b80ba016c5398d8b01de33ca745c9d1137e134449c4a71a7820eac1f7838494a71994333873e84b70acc12d4a4594ea29c4522425b85624dac12d4a3f947e161c53148f78cce0d049c0425b856202ec158827b0c36096c1299259032a4e041b480b884b723dc745825b14a606ac4ea48f791ee3a2c126938712ae161c4ec5387867a19a40e2938091ef294c47b865713ad3a2e0d4825514a627525cac61b04f52ad60969387024529ce08380f11d15295613d862100f9294e2a890270729291e5398585148d29465288a530e1a2952558cab1156a2e52a94c497092a26d2a93c33b1ea91876158833b04f618747aa55258926249c2488924892724bc4de8493139d548e1d28f06a6ff009c211937eaa431a9c3378b62a9ab4ad402a841507564f041f792baa95752aca6a551f9c261e1490f551d876647942568408aa37168c1eb55198a4e183a792c46b1e4a4c12793c6a71e4d545e0188fb0aa2b11fc9f655138ce6390432385c69e27449c0818f12aa231e54870821f00264372a36cf9128d9543e86f860caa1b42f447d843f0836038aa85c6910df5542621a850308b54f662fd8406a6cb3f8c8d686390cb206ca880c5152202442a37ac6f5069213c299ac2b927bd407e3bb879527b1201e2828471026a0f8499a901f100e00249b2550788d650faa82c6330c5a122aa81c60b2a0150f69e18820972716541f0943c9567455c12f4ab197262ac42c18ab2972716242c38b92a7db0f9c1eb43439caa0d0c9f655018a4e49baa7fc2fd104953f62db83d6a9f7050c0a29336a293166c8a454f98be617b40e2857ca9ef03940344f7981da3de2a7ac3b91c3153ce0128ffaa9e30cfc1be54e580e611ac01394e4a84f509c8fa54ef81fe4a32a76c56b14750d861978360a9d714841f48406a06f01cc07880849d6701cc7594b178152426a589c419082e038235cc76311463d8486946b7a32a3ada30bc6b70c2e1ae21a5c26b055e0a6a17ac34b206d0b9e17a82e716250b7616e82f105d62c5aa6ac03b076a404c02a8e5925764f029c2c3b50076015a6dec1f51b792d0e3878b42a6e30fac9b852c9870e4e123bac05d25910cae013877485570cac155515b8a4a456a9f9c55929a94a8e1f492a2a6fb181c9f950b1828a4df204cc099216128862d38a20a15f0174857521d81fa4872869c02721a543561e890d48fb3165c3ec92eca9d31a441eb4757839e1d5a8c1c51123053cb63378f2ca9cf02a423054e588463dfc85a937e9eff14347bf54e380d6039494654e18caa10b2a6fc84309dd456e23c915aa9bb14a493754db8a4e352a9b0c38726c12fa65f48be51fc536f60fc81f11b794cbe1ef856b265e20eaa6cc5512569535e0f890f881a303441eb51cd839e4732a6ac1970ae22e72a69c6070d964c0483d528d804e1434055928ca9a3084c2e448db87d6236aa67c5ed1d1a3c6aa66c533231d532e1ae8d50a313164c8c454c9879a171aa63c6330c3e10b2a58d4b125d953161f383b31e71530e256838ea9830ea45b5902aa97f0a0411754bd83f250d2a5dc56b0b260f8c2ea54b980320152a5bc3490129006e00d805496871c1c3868b42a96b0a3431b84408497092c15a9366a43f141490f5423a2ce0424a1154b3806249e4a58c7d50eba3ea2952c4650a02463280fd069203e4a9283dc6cb20f551aea3587f8a95f000494bc0ff00121dba8dac48500ba4a5a10ac21523694a36211928ca95b444c1eb54ab87da00ec1d692bb00a952a61dc85f4a94f00fc8198390a94b0ee48f547e185fa1f82a51c593264d47ae1f491eaa94305048ba549f8c0649caa43caa10e853f7e2958fdea8ef00a4754545f80b60e3c7a9cf5322954e6e10a91ab8d9a46aa9cbc1ff24721d9c3b28e091c6e3ff41e39396a717149c8c753718bf610328bec3df22f94d6e16a869926b543ae01280669e3f0454911454b8386152c2be4ea38c96433272ec5611ec9334667980f319a1307e38889d0973b16742a7454d852a4e6a270c479201e15343e444d989c213641eb4b158ac206ba463c6cb235522de07b8060900b03d40fd80668f33145c9c5477f883a026403e432183e248e217ec77f0f320bf2131c7770f2a4fec3eb41b78c6a22dc60881b704c62e8c171c1f928bd098e31a947f1fb207b45f6856b0f9d06de0a48635116e30442ca8b9d02aa098c137826b04e20c840fc870506f2517c5d1947f03ba080c0d88be50aa216b440d881f104a1e4c3e588051e223f645f693711e3e002c0158001006645b40118fb3036e0b8c46348b7916e0c8631a8595182e0c845f286a9020e18d40fc8ea2864318d42d381490c62188c136826b06e2307c101811f0db20c8245bc1490c6a09bc13583790c02)))) (q (q (q (ReplayFast.packedGroup 6 0x9ac0d6820f1c9a2ebc0358bb50dc2043c3588f051751139606284930622139413f828b03c6073c02d933f1d0a15440158e25004e3cea272c6310c4609b4616814900d6393408d810f18621b846148c1b0d623c12188c493018a17fc18892271a8618c4311828904fe09b4135837d0db630a4354841d13010c4613f86231d260a2c0f18631051209ac913837d0db60c440e789591292252c4ad82ef0e2a354224ac3b307210c465db8311175d124e24980c5291e2f72249c0c50c4618dc2498bf507d60ee41c784c70859124e0a484950c690316145828904de18dc14682710926139411d861d17762fd40a486350b4e18542238bed07de00ec06283dd18061bc4295900110da28a411785f7201e548c43540c5888e2fb401d86351d0a01745e980c5230118765dd863509262fd4272827f051608ec0f18ba31bd600943b390f9126a38248a344e597ba13942498601177618d40db8c43176216540128ee311ee3aa2272c72b17ba2eec13f86230c023a4c24981b709c9124e30185fb092618745e08c330052018c3b38e090b2a16b432bc5511ec9187624985ff126e195c0e58bbb182e2f5c1ae80290c39195e2fd8c0904de09ac0d885511776195c712493787d6188c31b83b9071e3ce421644938bf6180c2498c0904fe0a2c0f1893517462eec6f593290ecd124e13f828b0c06078c2fd83f318662f042498ee30ece38242ca85ad126b154499f492587ba43e247bc7670d5238246a385ad04061544983472b8b4e18d2341c95912aa160c4a94657904a3c4442344e5988618d4318862304da09aca3f820304a61b6c6a386a90cde2c8459982db1691131e0358f310772530a24ad49b17da0f6ca4d8bed070e39345fe8e99092a2f4c2a8846b1fed125631186371889124e5d886031759111e01490fa883b261c16d899486230d544c0425b89ca3c6a0cac9cd139e1c1c4e840c3a3ee4e1c0ca825b06220bfc18982b121de05e41b383750352030c223804b0839111e25d81a907160152061c19521de06a432b825b04d6030c341838b034700e402a40c384b6065449f938721de0dd415881a3092a06a41b3817906220bfc1898493083a030c492441d84d60154a5c80391f76036c47b84c68187012c2238935137626d44c580c3004611344a1841d1365111e22389cd0e56263449c8449018626fc20e8942888f111c22989c300461dfc20ec41d22c2380224ac1a9003a005c02a838b0929248e9f89246849b0cf412683828c870d0437f449194ce29a42488a7684cf35fc1338cd501ce33820cad1f704b60c3c0ca86590c860ac413587b301721a0e1b38e15092f18a421641958562065405c426781fe39aa0cac25b06220c4c0c2849304b60dc424b82670c86065490081f319d9065612d8195061e259224bc2670c86125c12d90ef030a0c4418992010926342231dc0290c75099e9c3893f04b60c3c49b825b06220c4c249893f032a190c24b825b06220c4c4d38923135e099c0bc86830b5225044eb46838c86125c07d8db684cf0c4417f82d904ce16a434180df22c20f2c6fe80fb081236dc6f9837106ea141c0f88dd28d07017c4b3426793ae263c49d87130c7a1a0c133919514c9259e6668d9c927f193412d82b1127e3a4a4a0c453136d065615880bb04b643bc1b38179030a2504187831105fe0c4c027905f032a036c47b84c72701250612d82b1127f0dd405c493792d625bc229896690db0f5401147b788fe11ec03e4643a70e47dc12d830f0c861ece0eb81948c87096c188831305fe09ac47b90ef02f20d9c70a83752626131e9ba84c6892f09ac158825b06260bfc188830f092e23dc3d980b925ca06140bc83671c2a0dd406f8643098d1ece24b88f704b60c4c18792e506220bfc847818502f20d9c1ba80df0c864e04263c6650cd6131c6108c470f6e1eca249c4932a49125e24b825b061e0652424c59b0b99211607980ef1a151ede3db88450186249c389892e908b2654389898c8f6f24e438989408f6724b44c980c3127d1ade389892c8c874b5c97284f08c7704248b390850119125e15884968c3b41640f88e3c84b70ac45ca825b092f075c05d44958e5621ec229886c84b73a0c1589083092a125c30e89930562096c5ca828f06f6061430e84531319125e24a82b104b62e54147837b030a291c1be870502f218ec24b864305d21a0c53288450f6609ec32b82670d6e114c53f858915091ade12d82b1172a0a3c1bd8179127d099e19a82668c770ac412d8b95051e0dec0c289cf126e125681389bd0562096c5ca828f06f605fc0c29027097626d452382b104b62e54147837d0e0a0dec0bc861d204e125435b8a8316520cd406182e90d063adc3db884904f618ec53246b7948e1254158825b172a0a3c1be870506f605e40c282970c3a409c135863d0d6e162453682e91a6a073c64e8fbb04f6362c310865714aa288a536d02705624dac5934a6585d235f235bca7d152a0cd406182e90d061adc6be4a47a426096c5ca82b1051e0dec0bf8185204e24964928926948722740114a419482291c5374a4194ca29042c18a4294cb161c2c48a6c924b29944924931925e24c4383892c972b334412d9027172a0e040c2817f124a1f0c8e34a6588a624b2384c7130e1229ea51fca3f14c92e56158826b172a0a4c1bb80b899df35340f78cee9a0f) (ReplayFast.packedGroup 6 0x3ec6878a9d124a08ec02081bb172a00a454589e2972b0dc46894a8b81ca041c07780fb1a1e2a74492823b008206ec014851919ba1f0c0f6930303f235324f1c98f0a32273c29289e2939f273c4e687151335278e28c85e107fe1f947c8806303da2b247df8d4c8377344c36b923f25f60dc41058a8906522b2430390350566263c6118da71b464db40dd498f8cde268c4f1870b133d06ee0dd8d96924b2e545458a9d0cae03ec0778d0f0052041c0728bb50a62263c4928bc1805207c487d49258a6236246c989d703fe24946c8498f8a8e12dc3678d4d03fe263c8f44547a4e210a421592b500760ed41e583d308fa2c2c80085470c712ede2ef8742976b18545d68bb503fe47a45d7876707820f741ed91e71c1216b434e855111564ad46c84bb59f9e36925d7c1ff21f12eb6720928307292e560778d10969b0dd47ef4b298a022c9e0fc88a6951703bc0838d1301ca03bc07d8d0f153a00a45458211247e07c40318f910fca2c9c8cf8c20964f48fc36b85a70c6a2c0425b84f707f60f7468d4a8b81f603bc6878a9d247e1b5c07285a70c6a00a460e8d8707ba140445381ed160212e48898a8a952b0f74a6b465782122a540778a8518c603ec0778d0f257a2c9c2978107294a2ca42e886571a26346c68a83c5086a15ac7b283b928522d269018b4c8caf195ca5292bd1a2a346c688908103fe43043e64b2981f603bc687810701ca2ca495e852f24a236346ca8da1078a10d41dc80b328524e9433d8b510cde369a594c3b90a5e103c79c83cb07d64eec57f8d8c964f041c07780fb1a1e2a1468980e518c6347436b93bb07963cca590c56b283a4bb2587d2e5096d2c367ce9310961719ac33483a896034ac49724a85950a4ed45488a9d01f603bc687810701ca2c02581c66f0a06117a580c52f0086344c68883710322063404980bb11de17d479f838b25d52bfe36b86cf0c1d2b7e210846095b711ec23e90c90b8d2aee91691e8953b042454ac0ef1a312a160778a8502123462544c5fd229d2a160778a851a3e2a5407781ed01562aec54e80ab005245143f287e70eda228c7d4800915112aee9e38d1c953b072c8838f56952b00a40778a8500c63e443f291451a3d2a46055802903e2018c546c7570ec52a2681e8561084241c40da4a8581f603bc6878029020e2a140318f910fca2a22221cf9d08852a26689919f1a3614944eb8eef1a412a16077810703da07c4542859b15123604545c56105f52a262cd85fd248e344a542c1f91a392a0e142828102a129fe53f8add0e0e2b6a53fc70f0e162bfa53ecb0315be1c5458049238dae248a537c4790a4613842594a6d855a0ad40d84a6783da43e2532c3c70b55296623286a7211529563468ef4948f0a3c14081e29447166c2fd951293af11e492e49bf9e161f5c89b849c937b13ec43f464f9e9a193c75749bba22641124dbc0bf072908de0de823703c526d61f4848107ad26ce1d9883e935f17fc7d2446f8a0611ba4cbcb990d1a46e211bc281046d15de57181a7153900fe01f8577075926562fd85f293273ddc1fa498f8ece3e4470487e507f20f047c092b48f9f15ac10f87ce931b49d41fc498b839e49d24c3d32d20b120c64188e2a9303446c4104975812202e24b7c59503ee3bfa254c4ad095212c475749678b3617f497a49659c76522c035495d8b263aea4adc42b1e9d25560f8917b20b1254e35891e0929339641d8407780ee503a4a1c59b0a6e14f41f885f91e5d0996132832f1c4224ea4a0c2b91d2524fe1a08f1a927719141778276926f192c950493586363992326c64d20b923de04e91a690d71054878468f861a1a3a0dfc1bf033121468448561207a444c258928e9017140c405462386f23f7a020cbdd008206de0db83b9071e0314207862304fe18dc146842d0a5e02e40ee80588fb3149c20347c188d64632395c0250db722dc3b1862b9ec21876039937e808301045ee45c18c6e10b2020c1b705160a340629273008221dc74241b7a92a06dc5fa44e5a33a119494a40c5818a07b4a4185c109ca0314a3a85c100be03140ff88508b831cac2e084e5018a07b40f98e3b1781170606281ed1c762f3a272c635102e2eec0fc80c484d70e1c1f187d8818b09ac062947f10d609ac3048c0904d6094443580c50c46182c304863104064cfc36d83b9182e1394318863717d1139635489ae818b18745fa88f717762e8c13585c10aa21394315826b04fe188c3058e93051218c406286fd0c12312449a828b051a0ecc02087c11d0924d64cb89ad0e1e26c247bc81704d521ae5fa861d89ca18d413585c10aa2516a2e0d33f04a24c1a272c0c518210c460128e2c84d72f74062826b062229641458289046e124e1dc897486231704188828b0512031411b826b0c62188c13f861d18122e8c30281cf0dfa3a4c60b84e51522124c54684050e1a2a2a30ec311018a18746088ba3126a2eec315cee31c2242ea30ec0c506220a2c144823704d60a34272949700820ecc5d181cf15111706062862a89cb29645ee4493961a2aec58785c10b062c2a188c0c505160a2411b831117ba069c0628a5912b90c46135827f05163d940f1426b818a09aa137c31d032109b62c993cb264d09ae31a85a70c210316395863504d6205c062426b862209fc145849303c603142728bb1029218c4311826f04da)) (q (ReplayFast.packedGroup 6 0x425a842d27d10353d3e69283db1e9e3cf42a886a9072a34cc21084e11a5a10d428083990b06116a841cd311a4a2f640f78a2110a234ba838d4c707293c6e6938d2b1e363c7c6874f1b9a5e0f6c1c3846b21c252726d7c5131a4e34c43e78d2e8a2751bc07281151a1e36bc9cd8d2b1a4e11ac1ed8d330a26108c4c94dafa8de04546878d2b1e3636bc8a290698fca3f6e7858c7c9e374be47ed8d0e965b349c6958d251a5e0f6c82e49438fca19dc4b7426d9a563494698826d1a5d084e2cd8d2b1a5a13ec41d87e51e16084c2b08f1a8efb348c6958d2710761f943dc87770fc6343c69280f907e6498c0f7921b0efa07940048d3304320e742fc89430aca17bc286884316593f6e1c38d2b08d634c42cb821f0ad63f6a82ed46312dd416687091809fef3dcc2d94fcb8d320b527d8c3c326551f3e0f987ce9e8b20a49864a21843e164c8a28a210fca19dc3ca8f4526993e8e33493b89e9f3d3c6924f8186821c948a64f778de217b27aec47b0852477a7a7c59503ee16b279dc47922593ce61aa82489e5f15842e74f1b872a108403485cd01ca511a78ac0311f6220ea782c10d1f45394635885af0f764dda5bcc02f043a39425bbc19703652ce602183f3016e02aca3e49ed822612e20b0c1af036a065c32c863882bb210c3a3415b83821eaa0acc15b02c205740ac89ec903b195440e4b37a536481c7b28da3257639649c24b3596ee1c3c5bc408d96722cdc2268b34810f02340018086838f1a5482d85e08387070c0e380229dff3c6ca7486fe873b0f6c1ce4ef993aa16244ee4ef5805203340334ec3870e11947e541c9807207225dbcbb70e913aee1ed81cb233e10d428087e30fce1f2c3f89069073200ac2c380510142117a75bc3e707660eaca5383a89d570334869464585de1912749c101040201922f8c1bd0be139e61428f5c8d670a1c149837c8c8b191449d91970d6539be08a946e9b130a1c96e431d863a39e2399c7331b1139ae0fa8d349c87199433387409c7b087c69c4e2da44e049a710c285052a078a6fecf07013613c26cec0f91b3936ee1e88dba904708044114df383de4572545c11f1515188e30086229ba7082c92649d78a46275a428d49310a129c601d8a7085cf0bc41734db781e653926d3c3e1252136460148d909b4b0fac9ec4da387720e3a01fc3ef007d36861a0936e88db14042364a2187e6288223bc26908ed36763c993fe9b2b00a49c7476f81fe1dba270c52309c1364e01392b69b2308049d642c783ee0b1a6c6c38726bd362e202853c85ff0cec15682ff06f90cf619e93e89b13094c1c04d87867a08ba6c0c6891cdd35fe1a682348f5f0a0c3d7493b853e24ea6bec4dd056a09342fb4d098eee1e54a1240c9858a0322679c46b26c133863348293052e199c7554cdd8906546a66dc2851d853356867845c999b12041a3c39129c20e3a138c2710a4a3332138c0b104e20fb41f8838f199a026420c807d0226050498988ab09de0d1c9b7818c84e309c400e80b107220e3c666842b083211e41eb807d1dae15140898b0c99a3531c5b34ccd87220e3c32a8c9d883210b2643c28d04fe02ea642c05d08fe421a640c621285931fe0a18eac98fb11ac0798f7e98f305048b049958b360fac4ca4c498a264faa623c6051e292f3e141827b23fd2ba657480fd179d17b60e287ab0bd9311608491e0988745a43e64c339aa207ec6a14afd95f22bf43868aee98630d548ea4c2d851e15f47464c29870a40cc0d84c2387b6117490a83f6984319dc78585130d4e4ec47fe4c1d87c63be260dc4b12035137615a825509b92ba66d58bcf021633824fdc9fb08aa11645744be983be016400d82b103592f3e5e780fb01fe33ca5e7cdab19b52ed61da857c8c2f185c8cb8276849f0ad4127837c97570ad4127837a861f0ab4187837a975311e425b4b958ed201925c5d09f07612a76a749152952b0ab4187837c9513212c98541c58bda07142f94a858ac2172253fc54b004529f630285c893cf29fc53e49e38796102232bc2110b9d135ea5b818c86d30844a1c41bb97122e2c38a8b3e819b2a1407786570376033454e80fb1a1e00a407283690dae48fc64084d706e2082c1948ac929a62a243e185e1190e279c64244d798fe31e40148369247e2a54640436998fe320c1b48c7903fe43e41ee91e71c8632021b4cc7f06e20da421589e308c611e423e84a7094632048cf87e30fce1f7c3f884d7190e507c9d18aa10c021c2e3a1913f0319135e28083dd08421c1433792e125062d040508b8f0e16135c0c549e398fe0da4215842917562ea45458c872506146433789e3190214945c48b5711da183486f83ba951714c492a49e398fe320c8cf87e70fe210845d58ba90e0a19bca84928318fa080c0fc88b92a1e2be21b4cc8306d212d425c85250d3a32048cf8925a8e21f921b4cbab175211ec23e91ac8377195c0dd93b480ff19bca84807f160506ee0778bd5124a03ec0778d0f047601041b48107153a039401481bb1fba0ed468e8d1503f243ea1b4c10701de344c07d80ef1a1e195c49280e5020e2a7411d80410376278c545836880c707e403193ab0ecd0da61b481dd04064e7412b822d0c192a2e3678d1293c7039408380ef01f6343c54e8925172a278c298818d0976507c21588ab012a0d34a4349e381de3484072810701de) (ReplayFast.packedGroup 6 0x12642358cb7213233128a1c4fb276d132604784c91991274e08882cd01bd13264e98397042645a411d8041238e45a404783db0ad6450c0ee91d51076164c26491410fca1fac3f1802b0002002433b876d105e1f2c7658bbf198a52ec2e990790142149410c86e5085e44e475384ef084232f40a0808501e232da8eac08f198d450e04791431895471e8b4808f07b60e1c2b59141228a450c01587eb0fc61f9c8ca8cc7198620bc3e593450fe2164c26485d320f232dc7658423198a1b942178141014213bc970852b199545a60478cc70f9e45a24e9c08f13a633228a3c4292079276e59c8fc693a70e5c1f98fc7072e451c103945d03ba158485282b30ad61a0c4e9858913b5451e9979168a18f11e4a564e298b3e451a38ec59d26a9175e2cb85d68837106c21f466da18e332a13ec42329cd02be38e842104fa02bc23045998ce219b4714446988d216628e1d1b31c8e4a144e651b9a0d232da8cbd4af228146560478c4aa30f1464921516b94de332a8b4c08f197544565d68fce899320ec3f187cb0fd620bc1ed856b0b26450483c85d30992462a863d5131f9d079691f811303c9407e16288cca00f1f947c88ddc92471b5c30383731ba6248c72191128b971b2c298930114a644542e54fffa2ae44326c2c531282d2ffe2fc91d897f7166c46392f51aa12f7e58084b897b7332c7f08cb6944352cc66247b988fe2a2a3d8c47f0226425425b4777819a473a3b9d187025e13ba3a7d16b2289186635892e91d4914fe21a89c0891f196421644758cee3c2c358932702164ba2233c029175d0e76846821285a33ffc8bb42c783fe2e52152c6771e7903aea598c72811f023c85f80ea83cb5284292814122c20264a6f408f811e07948ca408f902e079469d8a211e3e0e5c15281e5042620ec3f187cb0fd61e843f287b90cee0f6c1c38bff17f6352407e835323e20b4482c8f3d02be087410d82c7039a19042a98585073a0e640479330854b3a6451041e5902e0e5c0f282a507b6084c28a83f70fda1e3c8b4806d1e3e353428a935d1a7d0a9674c919683cb205c1cb81e510761f9478582130cee401c8b48f1f1a6a0e5c0f2821301fe20ec3f28f0b0cee401c3f387f11e3e14541ed838717ce2f8c0af90591e7a15542a9846708d2123c30c874f0ee602a4152846083cb3a6407541b987e2431a099c46509f648648ce40eb902e03ac6888817144248d40758d350eee36141ed83872372165498a847508e60b140fb80e717be2f6c6a091450fca1f8c33b8795203e07949a690bb03d604cc09881b90d5e14fc0028619243a09d43d851b981d634d43bb8d8507b617445ef8bdb23860b140fb859501ce1f943f18795203e07940f58133026206e4002822904ea48727a8c12f284938b623c83f11dae3d4a6c2c81701d601b469f4777872e361410940eb944236141cb821301d648d471640eb9ea20e5c6c2821307b60fe43f6878f0fca1ddc2d3823b1442434491a80eb1a96039c1f980a90a3652040b8812f220e148c3e48611139503ae1cb80eb0425469e0e791f09ea30e5c6c28213144248d40368dcf1a9938b66898dcf8a36423a075c0a90a363c047a880ea8efb15ac3be4d859c9a288671691691c7628846e782051b09373e51091971c7607b4035811b01ca45a41ed8387040a34d41fc8595058a47cc3f287e325e2118c33b8795203e373c2d7916d025e1aa40058d43228220b46e84a21a2d234641ed919707f21f8c3f291691c7607b4035811b01ca0e1c1cb859520b24bc42318d490cee3cf4510901f025e35b441a882d1ad1465e8b4919580da35aa8b4c06d22d24654716ce2d00d5465690083db1a3a417468951938a2a084a8c0c11b28dd45a61ed9069a0d20fe28aec59b19ba0fc42e683d706361b4c24093690365454e9549298a0e7043c83950078a2a198a7bbc3f11eed308633b90071ee630828a7c6b127624c9a66ec3f119b9451e24183d6a26f1ac46a8512da5de318a582c23d16093b3e05f89348cc7198c7b986b494cb001476746638d6229943314c238a36308c6624da7998a369c65b4c23886a02a4611511b8b364112847c353211e0ffa883d0491a860d5c69a50fb8132038a878d0e30ff143be11785ee9bff146c8f747738a2a108c0548dff0ee6021a779c0bf298e4f42331c6b11de5198633086630731433e05b80a9122127be05b80a913dd425e1f891931dad03ae1a980ea8b3316643eb508f8fda1e3c98b50838152021a824c35329953e661f891911c6738cc1eb42138426349a5e0c50d10fd24961fe86a91249193e1ed8387072a15442d6881b1c121f2c3a587eb0736118c1fa842f07ae13dc20f864e967307740b04b2d84064f9a109cbc104262ce465c81dd165a42441ed8d2f03f22152596c14917b234c48a08001165a05843b08d2e82c3081c81e85610852444c2e686bf02c1111e0fc84469e370b2c0714bc19a462f0478d4f4f83e24a9a40ac8150b193c6e1098cb889cf139c77f4daf8fca25567c8879512a92cb68948d2a8efb07bc10f85972091144e3e38f9884db152c2fb4213902e349c1ed826d042601ac0908d2300da34bc1fc87e50fc61f9c33b87cb0fe23d3a136c21300d604848418d228427205c1098f1b1659084e1368d231a4e144c2cd877d2006084a136cd231b5e01b41364b3996723192845c11700f6))) (q (q (ReplayFast.packedGroup 6 0x19166a391071b6636a2314c1b10a962ac22eec68d0db9162e8488817198d11b60f6803308da11a471d8cc68b030d2c0d9456f851e1eac746446d83da38ec66044698ac238c2223ccbb03de32f2019cf15006506e62cd8211150900ce41d87e5037251b401941b983720fcc1cb8fc718e5074e2b081d2886707c4735438983ba3a9a0dcc1b9088e00ca1adc9551e89070e0e18580837311a40ee8389037200cc219835b0c6a00cc1ed8397211a303410980cd020e4db46a6846d1ae111a61c484691a7d13960868d34871306e42e8863500660fcc1cb838909ca077410390a50ac2276c7ea87b3050e0a4c11c827b23ae03ec753821289cb0e240dc85d100660fcc1cb856108d210cc08380fb019a34d41098d850c26074a234d32f03710e2631a8033072e10cc072838903ba081c8528561207a196442987b3085a18a420b80fb019a084c589813d20de3f349b14389886606e401983db021245143f5882f267234ea0dcc1b90c6a11a41c48d7688db05040af438988da00cc0dc863508d210cc0ee83970712084c08380cd1a9a017423f939d1d4e17742f383d688db00cc31a81b908d20d6c219446987e60e5c8488469182a276a234c43303ba429481e8659040e158442987b320be00cc1cb80fb085a084c314906f00a2385495680cc837318d40dc84e51a7d0d6e0848d6a837340f42b08033037211a4236835b284213961ed803303e221521adc3db006606e42b0903d08d20d6c6a0446da28e3f542b08c1506d111a6210859b16e60bec019883b0fce1fc421981071aa2033433790992a12352a219d1d7006506e60dc8033084b44a469d41b9837200cc8948d6c8713471401941b983720e2401991291d150e2601983db06b707c45ca42438b9a07b45ca41b9806620fc2cd82110ac22ffc81e9283203a0f6c1f98397085a105c20a81b92366090c1a1c5351be2470a121c895229106e62cd8561042217343608bff07e62c540da801f126a45249d98df1018f0334a3d40af820e2e52047c9510486266a01ac5ab05e24c5a019c08f018e33240dc91450fce1fc43f187cb0fd61d3441787e50686146c2c98bb9177a0f6c2b594bb228241e42e98339001600d4019918b08661a141ad85510aa615541ca8599015d0d6e2c583890b3106e60dc8fd5068605540a4808f07e60e5c5df8cc70ac2451c1b48cbd1b9e276c65d41d38dae195a0afc47f040604649ed86e301be156c010807b059a4d92063c4690686023c66380c7198a2ee45de846c818f06e40478469198e20ec3f286770b2a0e5c0638cbd03ee16bc34e86a922d5031e0af82030372023c1ed834308d2331c41d87e50cee16541c387d708c61fb43c7876d2246312c0ee851b0152074c00f805d24b606b465b855104e60acc07394810b56021c0b8812f018e1a7421087c90972332c18288ce83a70d0c04781b907b6057c2348cc710761f9433b91230152146c7ea8595070e1f5c23187ed0f1e1f9c3f887eb0e9a2ee45df8bbd047605540a48f53245213941ca841119961544970866f0b5610942c5858f0d3a1a042b4856f09721d44072879102e20d6c0e9415f88d20d0c047815f198e32ec66291bf0fd61e843228cbd23e2469c75d8c4a8c8b023c0af8cc5068646fc3f187df1b4e06e4047815f198a0d0c8df87e70fe2308c054843508422c0c95786cf199511b6054846c82bf06e4234834302aa052404783f3072e2efc6638cbb1076057c3f285510cee3cf41ca869d1ea621dc537861489cb0fc423c8f3b0a461b3c3358eae89930e0443443598b360d62234c08f068606e423484c885f7084417d44c98686023c81e8421184511a62cd815520b6426465b80e710b6048c1acc6d7042215842e641b98686023c1ed8cc322161f943b681b9232e33220dcc08f19860d64663834307b6442c3f6878f0fce1fc43f28f0b0a36023c07f80a908464a747bf90d708ba308c0978463199610bc0dc43598686023c66185a706b1116e1dd89aa86b30f6c88587ed0f1e1f9c3f887e50eda14541c384690152108c07f92e102e2021c3229100839b07341ac824887ef08445ff43439076545c5ed845b0476010426483970426023c1ed83f709ca0d0c8ca43fd822623ba1a1ccc5177e14942ca834319960ff428c87e510e219dc7a99138868707743008fe1165a0d0c65b8f09197913965ed845b011e440c0158bbd1772312c0ee8051014211b21fbc4e517b6116c26483970426023c1ed83871986312c0ee8cc50b2a14341fb87e51e1619dc87090f708c632dc0a08fe11996108c35384a10b5616bc072855103da5192272cbdb011e0f6c1c384e519852f6e22d84c9212247525b9c5f9223523a67ea839526aa444222dcb73011e32ec5dd8bbf0b4e2f6c7ea84c9072e084c1f9883b0fc61f9c3e587f102be15441ca842908b63d3466285252296138430a8ccb0a3223a25b9cbdb09920e5c109808f198e158481e8b73198a14041ff87e30fce1f2c3f8845a96e7416c91f852503ca42c42708cbd196e395466582c50a32232a22dc42107b60e5c25e84350a0249ac1cc845b0b0619bc5b9853119952f6e0478cc322d232ec04783970426132466183db070e0fe43f286770b2a07cc9718ffd21ee2f6c6625169811e1324663883b1eea166c2b0903d084245a434e85c70b9a17e41088ccb0d5632f28b4d1430a1a) (ReplayFast.packedGroup 6 0x3461a483ef212202542f9859b20063cdc1a4805d210e166c8488989007a0fbc04a85f310ea04fc06c80d709ce0344158909f033d03461f79091012a0d242f9803d02f62a9438a403d8692034401e85c3223100f606883ef212202541a485f302fa04ac0ba80d3007a2504325903c81a74b940da905f05fe038a01ed091012a03440be812b00ba3b042cd908720060354243893f0312034c927803d2361062604a85f082fb03441f79091012a0d242f9817d0312096c3cd84da84b70db4242853482fb0fbc8488095069217cc19f817d06fa0ab415c81b5214639ec84380d904b61c5626d81410be317c46f889828be335444e2819489b729cc8e440d187de424404a83490be6136c068818f0256166c2f840d187de04ac02e859b01a1023e69a8d51138a023c38a46f380ba2ffa26dc3ef212202541a485f30322061c26d8a73028214d226dc09510b6421c26d85348be70e04574812d1242245c494885b220e17cc35d892f05de2474326891e8d77170c52b81b48be734d40e78c8a86930d2404a8aa516490d261a480950f362c921b6c0dd01be0bfc8e04349a122025449583ef0b360db409591350692063c2f8d0030a690d262cd8349028245342f9436da12224ac1f7859b0322061c89a8e0d0be5025682187230bf242441f7859b012a392c15d8a47051617c204ad0910bf224ac1f7859b012a0db46cc8725163502562fc872312560fbc2cd919127e60254095818102e6017443a86bb0d8a33fa35dc5f923361d243a2864d0de61bac8e0941a812b17e4391892b27e60fbc2cd8d990d8a1cbc0c6834910ea1aec04a8bff10a9122e245841720791cbe3978b248e47410c6cc87230256017436283ef0b3617e48c893f310ea413c1eb47239df236642fc909107de166c391819103121c942f9c1c51d4217ca391cef91b3217e41f7859b0e461cd40e285f3030e42447504ef98bf224ae574812d125536662cd9198963324cc5918b1905ca2d1a685c01f035d1aee2cd91910d8a1aec8278f0927c1034e02e859b033e034c7e8465b80ba03149f9859b0cb633fe8278fd08eff1dfc0114af390863e6c72a4ad79c92218474d8cfe925b0624a788190923f162449648e3923e24b449782ab12411c565798af10e2a2b5a446c8e311da115c44644f587de10e424083b10bbe13d267fcd4303de354259fc4832691096e1f785df04b60ec2274c3ef0bbe13a24d1c41d13451c264978709124d2cc633592f6934725fc6a8498987de33824bfc71113450bae4ff8af908a22baa170c2eb05c246ea175c97f05d62622592cef912ad2c6e0e2822f0be524cea4c8b1f05b62cc220ec933083a0b7c177897e8c8b19146a345f19c4217c40f14349869a0d242f945f19c1617c2322cd990c8a33fa12ec3ef04b906b600f81ac8e1f1bc4295874685cf2e345c4870f167d0976103825c85bb041c0858d0a82a70b740a982e716360b8459242dd86a20b740a9425d8bfa08b4873834104b93c9636985cc8d331a647aa4f15839e49da6dac0a71b69369e6d3919c9e13210c7cd8f548df3051437c84ee9d4f1c5c16f8d508b031aac2c04e8d8a0249da20fc4790c7210e4214841e9d1703ec75a4e7d825e39f2274c4e9076139f607b846b1da539d6054845c9cd70004004876d0edd373e88389209b9735146aa8ab31a2936ce32486789b5309cc19443238646370a5ffc12b14e6216a559c07317fd0dae11686f306d62aca6d3c7e51e16450a4c9c4650216264a50dc66f1435334e08680f71a25308e477818e97ff51ac63e4b4d8bf21b345a64bdba4d60e5253cc21125b5295e3468e6493871c3c53c4047a122011a4cfc12310b5266623888948c8b03e4669426384c61d52023c033072e011c3228d61086a40f42b0926b16e64a0c56689c28c8b1914a24804700660e5c2cd914b216248fc8018525207a13849418e551a8e005c438886725ce21ec52b837d1ce919165ed804700660e5c2cd903d0ac249ac5b982fb250614ec3228381133e2664226899a97b7011c01983970993166c8a5903d0ac2138417d864509912b363378d66944339f447049db81ee3c92467c8f7088922561628acc904f0514413485599ba3e62429c11b1a8d20ee03980ab26fe3d9c7ab4791a846372a2eec59b203a17242e685f90bb91606287930488db00cc69c40478b02169c02380331abe166c2b0903d03722a142e384211a8e07b434e810d00ca1d9471b900508da127a3c3c50f286116062fc85a7008e00cc2c0458b8206460a2c0cd5f1ace143ca11918d08db35842358786863b3884523858082b306e4075d01b2079011e236858b198e205c69f80331ac635ac18e8c730062073c01380470eb61e8407592011072353479c8d7881d731cc0e780270062011c3ac878b0eb61e843aa876d0066358c69780ff261235e405b80eb0a224d7430e8fa11ae238746a68d1d06a2149c08a8158863b00cc6b18d6b1c7601ac1dc8e170bfe0c746bc8791240248446a647919af234fc697923b1f1d162e036858a8f0f426468b466d8bda171a2c5c58b198632ec3368c4b004e1e1c3aa876d0f22187465b47918cda312c84c8a208cdb00cc66085fb0b361e4441c866c8f230fac6618bbf1776166c65c80ff07723d946d1855d0ea204942168417113a0f5a3a8c05d21960f5a342c3531311195e05b80ab1201)) (q (ReplayFast.packedGroup 6 0xf410885c7032a3b042518d4504c224c442d8a2e85ff067c2cd85610b8e40f42158bad131e199c2f185df26aa234c2214243938a0ac408382430a06376a121cf43048509860838cbe832b21c41308194833f01b417082110ac2424401e80470b3640f42e392830a6a37c4155819f032a09844e742fb99d213946e042e18ac2212216ecdbf19d20c8c6e0426d8b3606cc74a826c85830b0469a81f119e10b060f781f519d10af66c385ee855733f461982aa856333e42838cf48557377c6f38cfd1bda0aac6a842ad807a3f1a155c10d07ba2e5212ec9b104ba2d0c9074261927e28ba12ecb5b16b21c1c5ab403da08600f2126c63d0ce2185a0d6d0b1247e46941be825c818723944798457112100f643a8261007a030c82d824d07de005c598801f003a4fcc2cd81ad06b220cc59f841f0abe2dcc536838121620df2130c03d018621d40d682610bf24f72130c03d1faa0934130803d0186416c434910710ea06b41f780171662007c00e8c8527e6166c20f8b3f1caa291c33982ff1629097682d923f0a4a42c44388e5510ce21a443e8ea70bf23f7a0d6c3ef007a030c82d8017166200749f986d1035909361f7803d0186416c00b8b31003a4fcc11d9029234a01042af81ad8d7e107a061c03d0b360aac12e82b1018609fc14480c506f6084492340c3807a4fcc1f7859b018617e45b991910559030e01e82ab04ba0ac41f7859b0702084492382bd01860a1c12691a28187166c158838105f6157c10892470dae4fcc7ce81ad210e093406142bd99b6291c15a8e0b1af90ac61f7859b0bfa081c4b3902923220cf4463855f06fe076c0d6425d90ea00f49f9825d0bf22dcc3658e43055b157c15e425d84ba0aac01e8c8527e60fbc2cd8261055a0ac48268e5b10d2219c8839264856300f413082ad04ba0aac9f9859b05624a3c16e8c85210e21a48838d0f1d3a349407a899e85630ab49f9855f1f3a421c43e8869220e349417782f110ca06ac430426186b200f212ec03d190a4fcc1f7859b047617f4103896720524694020919115e6231c12e855f0d7e413437f86731d3609844308bfb03520b82155c03d0b36158417d8b7320520aac158827f05120df2158c2ab0ac20ac401e859b20522dcc1f782c10d7e170c321833f867a2c6a160c03d1faa15842cd803d0b8e40a417d8b730556392415882ad27e63e747398e7b210d0aae2b082b1007a32142cd82fb055a2dcc0aa82c105120cfc3688e5b05550cfe1608281007a15845b9867b2052291c14482b10b360bec0aa8fd505ff00f464282ad27e63e7415590871c0e1ba446c886310be21a41208d428583169c31a82c085bb3f547ce42c18ac20ac401e8c850b360bec72a82ad16e605547ea82ab807a4fcc2d38f9d0ce6421c43d886710d20aac43b85c310f90ac601e859b05f60ab48148b7327e60fbc2e485cd02fa0314826801f035e291c8a68ad6855b0a4c15841ada7e609fc1568f9d035a421a15ecf9d10ee421a158c3ef0b360a5c8c891a30bfa08ba01ed043007909e657289fc84b74fe4694423d87de00ec598803f1c2a015a0dfc1df04f20dbc05982c081b310f48e9403d807a08449f9859b01b2424412d856107ee05f42e485cd018a1b4c36082b1047a06fa158c2b1087212049ab8fd103c6342a0dfc59b0422173436086d30b92031484c93f3050e09e431c915f090213d47e881bf09c63a6a12dd09101b200f410893f30b3615842e485cd018a1b4c360825b0563262431c425b87de10e424084ed1fa213ac00b84e8847b0ad453c417d8f86391c0da40d9a12205f401e821123560fbc2cd88750ac2173436083130c8606d415a80d8833f228443e417d807a08448d585352122067c01e82110b3605f42b085cd0d82122c0dfc59b042217348d58fd1003e016c0d980db0636216a0cfc03d04224fcc2cd805d210e2624243848910ea413c8648f2482fb424401e82112356166c2b085cd0da61b04075817d0916421a0c4cec90e22307c38c89e482fb007c47881af148e45320bcca6914ea1c6452d40eb8f8619d40da40e38d6e24ba06dc845019a335a06cca471c42078c70581bd0bed035606a896c81af0acc3a040d592ae08f44bd40d393ba278438389de807b01b401e40d187de00ec5988057143e067447b9336818721840b1885f047a218a04ac99d13220b7c4ef408f90ce2194172887c807b15848218095007a1bcc1f7868d01d500f6379859b011e04ac01e80d51fa100f6047812b2122025401e8e47148e392437983ef0b3617342cd81a52006107477f898f1aa1023e8488095007a391c72486f30b4e030c4c78843011e29cc6e788e28187354416e80c3124224bc0d282ef1239023e7238a471c920fbc04780df22c24b9477f81a5131e10746a840c39aa20b74490892f05e22462047c59b0b9a291c72483ef034a421c20e80d709ce35440df82bd131d00f684886f3012a0fbc1a485f3007a2a9435d808f1eda05e439e8a5d05220cec06184db2382036a047c095007a2a94047812b00ba0d2484380d50b36400c8488989007a0fbc04a85f303020344813903c81a30fbc85189a30cb6177c4a4408f807a0fbc8488095069217cc06892e5036a417c32691c914e60374070817b0282210c4bf82dd011d034601e83ef212202541a485f302aa169c0688a73154a216c4718fcb210d) (q (ReplayFast.packedGroup 6 0x1e5c6f9413383ea43e206ac06d01a9036e4fd827881ab036c06a9043067a357206dc2e10266035406d803d1d120b04255903c82670b8406a80db007a0d0a06dc0db1d2e05e206dc5c5259e3a443e1835881ab0b8418986d70d7e036c01e82331d12158481e82fb085212c425582c11a8603542de81331d061ebc3598e49185223a2099c367032203862a68e4a81ab0354a3440df8222501206ac19f01a9037608880de81b70b8406d86d7040e158481e842920de40c4a348fc7050e4b7c59840db840e00f41708e89207a0bec542868b20360dc41738d67007a0b84744903d05f614d42b08207150a1a2c2ce901b06e247f417392eb206244cc019825903aa2d9c06e901b0066194434e8133126a35740708df101b629a2099c31f22be039409990cd076103769758371061a0c1c8af81b300420dbc06e818b1ed60b5a1b7c1d5068a494c16b83b1027a30e4a054259840e00f412c43439d120d0a12cc25922c62ac2070c13d06de0c1c07080df003204fc598829a86df457c18f8b3126c50b9e6f8853505cd0db653a89c314b50d9e4ab899d048225ea170c31305c200f42b0903d05f610a47ea85cf0b8e41dc103950b0d662e6c60c41838966060c25c43598f064b9a1a4c99113be0b944c243438a6a0b0219ec0331acd0c8e514802310661a6a18dc42120790c4e6f8853513950bfe34c8f191ca90bee941903c85c3084479742c19396277438689e0857b4d6457942b58796533a13ec51104f90ac6a428b38855b11ec84542ab87c62c82136c479199905f6720817c81b30fb406c42678cd62072132c47f13d90986511803c849703ec6d541e389021e8a0efc3db1e85071e3d481c6835b0c5c39941878ab21c720acc29f04c9038e01e9062813f0e2ca554047852e011a03cd4351bb101360c08058808f0a4c1178fa2807b169c31a809f008e17e401e82ad0b361b14365903d107e2a140268877193a066201ec079008e17e42b085a7007a18d404f86cd0d960ab481e883f156218a4a6392dd05062ed203cc5610b4e00f431a809f008e1c7c2fc90910d8a0acc33c81b105060a042a590ee808f01b441f8561207a424407185a7007a18d404f804700f23f1c36b84b10956416c74181e3025101e62cd909107e233842b080e30b4e00f431a809f02b2170c0d681df0f66061c189807909ba09b2023c83f0ac240f484885a7007a18d404f80e30e62011c7e386d7096212ac74181e3036a170c31441e387020ad4027892c808f011c01e9091207a038c2d38635013e05642e185351be249ac0f182c112d5078e2e1883f0ac20c4c8e181b483bf158474181b503660ad40cf8e21148e42a20acd09102b206e431686890f5e15f415e41878b86092c39688411cca09b203cc6d30d820c4c1b38b7700f104a600f81b081c701b40719099207a4a0c84885a7008e00f431a809f02521b5c82d84ab1cb60b040c385c310c1061e46a8d97203e3542094c59b2122038c1f88ce1008e00f481e92830ac2169c31a809f04c2170c0c38267055604a44304187907e169c023803d0c6a027c2b080e321220fc484c82610b8606b4156804f0b3633840c38d3703be398c0f14187a9f6061a155c267003e3a6c0d986f71269099e1f8915d0bb90986848859b02b218b43448c2d1635078e2cd83f107ae120471490990b861b4c8ae863926aa15fc1338919124208fc48d41df8582144a0d6c3f10b3606d40d7865319c2007c0cb8e291c65067e143829703c504ce6ef8ded0266379a071c5a7008e00f431a809f01c63a5c2b0859b207a067c35f84a7095635740c4866711d2177c2f588d507ad067e071803d107e40f493583428253350c0f88cfc81c715842d3803d0c6a027c2cd81290b8606d481e8b150a9606540718ecf2111065635f86d71b1223a2071c5a7008e00f431a809f0252170c58a801f0ac206d43e180e3032a177416082ab0bc614d46f89410832b011c01e80e30b4e18d404f81290b862c5400f903d084215840da87c30ca6166c18d830705ba14d46f8842d082e2c4c51783d70bce06545268af115ea036a0cad333160a2a620bcc7c31d22428c15f8050825315842d38047007a18d404f859b03723574a68903d2506194409484b1095605e431492dd0502453417389c5020e0ac2094c6dd0a6a37c434482e681c717f488b409f807a166c0ca83f1013e038c2fc86f1067a17b40948b1a81c7027c1a8819507e200f4023859b055a42648d28561251e171c2e681ed04220e04071903d033e072c0ef824f0e5a06b41488d5d1d5a1be427b8ec112620bec7708644825317f410385ce81c71ebc4a087290572187c9b38bc4813f06541f8803d0b36027c2fc86f10cd9027e04f85fd0b36158494782ad032a0fc401e8047033e20fc02790990b9a08446708e4701c6166c01e804729f635740c7898f11a6136203cc0790c71038e071905b099221a4883821281c7362c6ae81290f8e038c4e7419f8ac2166c2e68211207a4a0c1568195007a067c00b801f204206c20cfc59b0b9a084484c903d251e0fc482d83d70902067c130848f2145098653f8a73025629020cfc48f2381027e2cd819e80f3077c0eb933729f63eec70a843b00f2027a121c2131b59067e2b085c6832b06542b08d98832b01b41708211033e424401e80470b36357417f903d0ac22eb4121859b008e) (ReplayFast.packedGroup 6 0x13c17980490356328465180810b2a42120d5c14d01860124027859d039e0eec27440958d120d9a024c14d018648046a3804f05e601246518081104238dc08591708103351c4b78ca28093053406192011a8e167402780491bea1b7c35881cf156e2bec52381a51c922c7c5a382ed126629dc0878e5480930bac0e7859d09d201241c5806b1c7606040d581a7010227da024d2011a8e26dc1b38049136e48040358095021e0b52175c4490ac6156c0e7859d00b60fdc31780490c620d24175837d150d0fde0e792011a8e0d9c0248e670e92210c1598e5707ed11269008395136e0d9c0e78d470092399c3a488430566393c1fb40498b3a0d4402443f795262a5c16d8a9a8693011c1a4863886fb069c4ab434987de3d34375868d067e1d12196cacb05970dd412dc53127520fda061c14d009e030c165825a85d7291c38142cb85960dec6528bb317620fda165cbc91a0a2f2c1fb40c385e6053402780c304b7351c0fe8f16818707cc06181cf05b205544b68957034a069c4c289d50aaa330477b8e3f053e0cb43d241a3839e0df2061c57d18ad013e02792b5076a00ec93880c3143e027a061c03b11f6396412d9384809f0534179804f00d63a64726811b1c76351c0b581ed00f214fc6ec8fb11b1d01e602d926b088a0e540d088f6809f053417981a30186013c03c839505960bac21a8ddf19ea14c40ff8aef089a113c57c924113fd0bae5bd8aeb0b5207fc0fe8b81279a3412165c14d00f20bac6ef8c35186e0b2a175c2f3018614fa165c3f7042d01e617980c305960bac67a81ff00f10bae21a81f315d50b2e1798cc103da144a027c38b009e0b2c17581ed03fe07f49f28d0517960fdc6a342eb8716158c2ad85510a7e377c61a8cf5186e14c47ce913109661a749a18ef485970b2c0f9896c859707b429f807980f233d2027c04f1cae069c17581ff03d233d2061d26b088a00dc1ca843f0c4211141428679285249ac061926b085e07cc2ee855684b738140d381f3116907a621a8a2d16fe115c5b441a385e6096c935838e81bb04fc16580dc81032a8c0408a92829b0bcc0d1814d069232340e7844903d210a421580b7015627dc5238e21154e48d42208a3d1a8e28b422681f3146627fc25684f483d332340e78e3b03d202dc05589f6889332340e785371b6213e45568e2109e602ac5194349a19e05360d1814d061f4ad471d81a71fad096e2af8b4e829b068c179814d24d601ac71d8449138212c42568121217e272c6a384c5098624f44f088f9069a0d241878094829b016c1ca806b1c7626e40f68449217e04846a3814d133a0d4c12184350bba27020a6ce79029a096c49e44498a6e11244e541a3834602dc48880a9015632320d1c1a308b70ed41c8927109ba027a224c50509f236c20d1c1a308b507a60d3839483470bcc0d181e924d6112466f8cf5086a02a45a78a2d071649040278b7b16fe16245544449a4d607fc210853f04861414423802901f602a43af87630eca384c7b0878b21a2021490f935d1b1e01bc097946683d333040ff839510ee26e42ee89c10896112448881e913b9177621f86210bb9178e14284448bbb50a4222828511ee19e40d08af908ae27fa2abcae716d2068499241a385e6068c29b926b0aae13e42ee942b19e91776935855709f2108429b81ff16ea15fc21a82428347068c17944e39b1a1f3484041a38a6e068c27c842316d9068e29b8db109c6141405494291465056e3d5815b03451716256806a8933119427c86b1093116760f681fd10a601a22bec1ff0af915fe232858a8afb50d465145778a62047c1ba86cf012606443a482bf857e02ea164ca830591157e21a8d528aaf14dc2714513a86a357a271cdb11bb21414a1542f385e634f2245c0b714650e4e70488a31ec244e421090d285e735c41c98d610916138c63881cf2402352c0fe85130b2a35d46028c030a6202ac7ac87550eb619dc3b687a11e7a44e412482ef08420bcc04345139a9635a44a1935089d315dc1c844e3872635842458c71198a07fc4b6821709ca35d46028c030a1a0fdc6b4421d848a3d5c052c21d043602947f744c9a05e37aa1c9cd610066122c1c98e3b0992138c6f444c99c76480472680330992138e7eb81a7256913266a58de102d641721c9cd611ae200cc6628d5703fe00ec1da8ae311be132447d8023033206849c28b5d24820e4a264c1ff0066355c50f8d73228a0e443f285512181122e6b084c909c613a424544f5834a2eac50344e98a360ffc3f6878f087648d49ae8d4a89cf38149c244e389b200cc6ab44c99ac2132427144e59dce37aa271cd2d239a31c2264c4c91ac1137601d83b509b7404c7368a1e8993132426cc3b5135513260198213242e33e225cc0bf04cd123e0198dc28917323c05b84898156244221dc5371cfe272a20fd0b5093d0fde3678fd506ea2a2c8d7853108fa11ec7ce87491fc6065c1bfc2b31c9e06c21bec245205a1e7a1bdd22d1bd50dbe2108029162d0d9e3708e531fa50d667048f3c867b08ec02082071faa0cf21a1d11325e50c7e373831e867b15848a39074863f140c0dd43138aae4bca183d2b5013e49c2173c561207a493c0da42e18aba171a0ddc705171a1f747449165037509e61ae8259843e07c44aa8f0c819307d4064418baa161bec34983d682f307ec07a80670ece)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9d4084808a81470504088818c8117351c1ba81ff0a5612f40aa80650ece1d7c3b18e091c263d848c4869d0d5a1d242398d170052108c039900d1e56022c04283350546028c09c87810f4e09da239c48d022245cc751849084eb07fc08680650eca38dc111c4230c31088628482211a8e275c6af42219abe041c2958bf317ee354c6b281ff00ca1d9c3af87631c1220bc9b08f61231242ec34e86a30d5e15449618d1708e60e54210802900e6022c04294bb0aa609d405182210445142628481090aae07fc032853f1ac9155e08882331aca38f452745099a8e04340ff850900c90d666b1848f06b2155c1ba8fdf0d9e357a2abc1ff1fc2351c2ab8d5f1a2e1f240978f6f0ece1d7c3cb8e132849155e7f080cc86b3123c6b183590aad157e0328f210ec90d661ba8fdf0d3a07fc7f08d1701ee01941ac87668aaf351c7f081ff1a2e11ac44a45098a12359229fc75f1aa633cc68b45098ece3824a518d62891f0124036848e89b301cc067448f809200f4183848f0692123c024803d060e340401e8d0307ca33ac2af8cf4891f01242d385090c6a123c26c8d430a621b2c189ca530625136601e8307007a1f6c7a780330b4e18d46f7802914ce172a247c509009200f429f84f50fb6123c2ab8dc11b8e11948be8f7509b1155e9b685568afb26fc7c8913a8aaf26f46e8453f807a00cc29f84f50fb62f046f0453f806600f41ee84f50a020fec3f2895528463792284c0490a12155c6a18bdd185e14fa2abc0490a12155c6fc8c3b187a14fa2abc049007a0c1c28480491aa6155c2bbc3e50abf42043e9882f2671155e01e8dfb188230fc29fc5310d960c4e1898513a22615848224509809200f427a84e90a1237dc94f8dda8a13508c6af44f5876a49c495a803b0aba535421644e9a40641c42bc44c58ad610d45be42f3886a49ac5a742cb83e2144a024c2cb009234fa165c2cb05ba012417984c51a72348c85f87e91a21131616e843b09890b76165804905ba393469d42dd85e6012416e82ca88cf46743f286771e1613ec232849d1b4e03942108069072a07b47dc42dd85ba46743f28f0b09f611949008d350d62119c24e81ed29ed119e33b8f0b0d623fdc24c445b806634da1cec59525910b7616e8c951c9a01ac6e480e5021e45c46c1862b0ff90b767268dc924023a641878d351b0636fc1c383e126550b2e02484c505960b7466c839d18a202b47c6439d8066116c67442dd85960bcc262804905ba50dc28083dd09d2322216ec2f3098a0b2c22d83dd07390b2e26282f307ba119c02480411a860b7427a8501059633b41fa84650fca14248908c508a130f7400690e089eb0b7423380491a8615dc16e84c505e601241ee92a5192e1404274c025164d0b760248d4308ce0b7426244e7806633a216ec32d05b913660848f7e85bb13640198dc108460b72262c0491a71130ea118dc8892f0f2c5454467809234d40fb8f16875f19a41d7445781f6424a225d33704790fde632813518c50576a93815c85170f84a1d40c3851a0a2c5b240799c9a084c91a908f1a9901260618079009206ae0198d588187030c18780c3035601e402482f31c9a14041fb42ad8eea16841f7847f00b648d47ea90df08860ab21fbcf1519223c043f6878f19224d7491a8d4c835701e417980490356140429b80b714660bb605580a9192106ae024807905e6030c9008d4d0a020ffc3f388a30fd61d341ee81ab08423d6c17641ab872a15440d589b885db264c65341ab8356108c65341ab839e163c22b8f56818706ac1fb807900920bcc22d83b505da343429880c285db35e42a38a8b1a9a07ec17643f787ee012403c844b19ca473462e444b87ee012403c81ab05e618d41ee8501139614ec1fd844b0fca25546bb444b87de3f5443b804712b60e3c4dc8f8d10ee112c22b89c113ba0e9447d87270cf23fb4a5f85ee87ef012403c82f308ce14041ff87e711460fda233c04900f206ac1798501233e1f947c88467209632ca233c531065a085c6de8aee83571364024807903560bcc6b583dd07f61f9c45183dd10fe0fde7ad8c5c8357012428082f280f3012417983f7035601e491a8e4d042646fc3f6878f006614240bbd35d1a8901e60d583f705e6012421d806b1c7601e40bb44498c36125a0bbc3dd10f2270428083fb13961f940bb893d099643821fbc3f7061e06aa1fbc1ab00920bcc1ee83f700d610ec28089cb095a0e542a891ee87ef012417983dd07ee14041fd87e50fc61f9c33b88a30b2a3cf434e8f5b18ee14c447592c322590fde0d5804905e614041ee83fb0fce228c3f286771e1648042ca83f706fa3d6c63743f79a9231a40e7928b22fd0df69b98f73229d06ae1798049035613640a68349806632fa176c531076a0e3c21483910ab63f5401d832d042e2f3c45a9001069240cc9e088fb1c02139a0d5c04905e606ac176837d219e313a0d5c04903560bcc1768c6106fb073c74642ed85e6053402442eb88a22d3a0d5c04905e606ac298832d0a0207cc10b8aee8357012417981ab09ee0bac66183dd09ee0fec3f2846510f24382175c3dd200e0fea0d5c04905e60f741fc87e7114605340d58f5b18b106ae1ee84fb08ca23ac82c414d87ba119a061c50116a9020601d8419082a29c401140498092358a027c1cf205e43aa024c14d018639340a680c32402) (ReplayFast.packedGroup 6 0xcc8948dc0825700fc289809f018e184423d803f018e184427a80af018e027c9008222818f02bc01f8513013e04ac063842482570dd4062811f0d9e125c8d78a8b13ae0f4423e84290a624b0c09c40c7815e00f401f8513013e03140958143035605346b883dd0a02031a0a6d129029a35a20d5c3b50076287c47d8275047904ae057803d007e144c0958335035504ae057803d0066077c0958de3137a37a2095c0af006605346ab40af815e027c9008cc0815f04ac01f8513013e02bc6df82cb061e02bc04f803f0a2604ac6df82cb1b9203140a187908597151c54540af807e144c04f812b059600fc0578611025613d46a942cb9516151c6a9423da55a08f2095c09f2402330469c812b013e00fc0578611059648fc6b042cb807e027c0578611072e35942b582111c7a08cc27481f1158102be095803f0a26027c05789d71ac104ae69c803f0a26027c095861108f60b2a095c12b097a027c01f851306ea0314057811f0d9e125c8d78a8b0a6210a41e8847d027333847f188e9031a2edc47792d4825700fc289809f018a1ee40958611015e130a095c7b902220dd4366903d0ac2084422487b325ca0ca406e813d271102be01e809f007e144c1ba80c5059602bc6b0852b0de2358c6af8bf9276a345c0ff846b1ee2108c41e8765025e38dc41684ef093e120c24091ad0d3a3a8c3a140af8272358204fc12b013e04ac01f80af061f13d430840af807e144c095830f015e34d4062803d087a050c236844b199e2acc676446d84ea3f5a225cd3b1b7a34d46cf80650ece3e4470487e5233a25bc6ea443d807a04ac1da830f015e34d46e48dcd19d61ac40fc810d00523dbc74087670eca0f1c7048e370b6642e424f43f58dde1d0a095c0af1a6e11b4057c0af013e02bc09584f50c2200fa191c3b500764f044359270825702bc01f80c5007a144c187859d0286085c1da8fd704ea29cc0958a4a84eb0ed401d8a1f11f6017470292b4813f0ed41c89271013e49c4214842b0a8e00ec01f80c507de144c7588b310a6217642b885df21be18e400e801f0d7a1a6c191884d0e85050e1da803b143e0fbc21e826d1e1e112a057c1430a1202bc0a183f51c9a09d46ad8cbf005216a21fac14307ea14260198d4487eb02bc0a182751aaa356c8be83df0fca41a47c88d1524663a6465f42758066050a111c0331aaa143428441439a8e02bc6b28d5304ea1df2057c0af0446050c72683488287088c01f803d02d6144c06285f91d320fd40a18d4920d2344a1facd6b20d234720a1ce3b03da01ac072814307ea35520a1ce3b03da01ac0728e99070e0fd468c8c0123e6118c2388d690a5620b4413900f025e050c0b9842f1a1217dc3e694548bf302bc1a4822287eb1ac428683f4844702bc1118e4d1981088e01e8d631a8e02bc01e816b03fa357c6608e991f62345a057c03d02d607c41118033015e3512111c03f0a26088c01e8d631a8e00f40f8816b020e14c403287671c12354c1c38f3d0d3a4b0c5378d17268e3582111cd5f1a8e07c408680650eca38dc111803d1ac5054e3a1903502a517de99b80508be70f7c6a045f183fe18fc07a82c50ece1d7c16387971c264fea2f5c3dd27dd11ee3658531018a084491f91fb15162b2481a847d08f64b943a186652191112e01d83ef1662112a2f3c415096517763588981264d16a60fd92308b3b07cc6de8cee8aaf38244b7453fa6ae23ec7f645138c2a00f4309450980660ffc65f8daf1ab500fe01f87052229139e55287c31c8e39048de43f59ca21eec1e3921907e912461ee8cc4891f1a9c3548d48811704243538f711b2a1d941e393c2807f00fc0459201061e3a6472680331b9511ce0198d54807f022c01f84730066410c6ae4473811600fc01e8473060e139c045848f007e00f42d38635060e11cc0198dc7228a1f947c891291b8248fc2e58d3503da3dba239c03f007a0c1c0458033197e022c01f803d0066123c2d3863504e245143f28f910052459c423806103da07ec06685cb0272375a138c0331ab500fe2398d3f08e6022c2478d4317ba00cc2488bc319d200ec1f683b51d6200fc90588df004609c487692bb072112465ee8d4308b600ec1f68b31007e4f1c6a044738116123c2398635198e06ac6bc83ed00763ac42b28b31007e35dc014849088e7022c24785090692332c1f683b51d6211cc2898cc313ae0e4493886552066085c5e74513876a14ac2868b548a13022c01985130a123572289c48f01160cd4284c3b51bba1d9c70492811c4912461ef898688e700ec1f68b31076a00fc46f8e84866b00cc01491291aaa275c0b58bae811734e4045806d06690d661d5920b0efd0cd60458e4d1abe358c9008d4700d6039474c86b1066a0e542a88d1708d6108c24f88011c124dca19acd470d6203942108d1708d601cca35849e811734e40458cc085471d143a48e0705662c62045c08b091e0a8c6b3923f1a8e149488286cb14a64b0c68b8029100a1d9c3cb8df3007a30fc28942a3811613d401e8d651aa609d4014856b130d09d61f18d528117022c69c4221a0120e5209cc3750a56028a01fc52b076a04e401f8e1504da209a045c08b198104e6378803b0a560ed49c28a1f007e455c21e83768117359c6b18359091e08840458d5f1aca275c6a3810703fe01943b38e0929b242ea045c3ed1aca)) (q (ReplayFast.packedGroup 6 0x17ac1b883131992467c3f5882f19963f0410c87e711460fcc30680c71eb104e62f580411992331465e8501233e1f9c45187f1075e332c1898cb9015a3d5c09c85510b122b7c1ca4139a33e1fb43c785010b26509c09c82f705e23ca21d7c1f725fd0c4e29882dda33e1f8ca22918b01561f9c3f888a30fd620bc3f286770a02164c5df8f5922721084230845d0b0e50ba0ddc60d0375055e66180250ec235b2099d11d0a8d035e099815701ae331c2f58265a11a34ba0abc0d71ad6331c1f9855728121ee4380860d1aee35c48fc8d7881af035c2f583f302ae09940728fad0416451c7ea8561202e2efc83b42658dae082c491853b0329055e36b820b0bd6047c0ab8025032a13dc1fd87e71146451c7ea856120c20eba0cac4bb161d055e8a38fd50ac22efc1b440d79986082c2f583f307f21f947c88eb501ca035c29b8e7f0876181c74389d11ade02dc4878db50dce03ec6dc40d784160fcc1b8814d01ae37c429a82fb1ada35a49048d6e829b40d474386cd064904ce0a68cc71a9a00942f58132829b055c16e814d004a17ac1f9819508ce13dc36586070625065601285eb0eed05360a680250bd60fcc0ca846709ee1b2c303856114a65104683419588fe017401285eb07e6473c1fd80e50fca1f9c7c888a31dc607b48a38fd5107e1584a2190610a760ebc0ca89ca829b17ac1f982650b3a11ec0a689c488f70de430385612802411488986cb1c85099601285eb07e6044c23f907b04ca119e09989c484cb044c23f907b00ba00942f583f307f61f943f38f9111463b8c0f6883f0ac203548308265032b42542db802107ae06cc1d0819484cb09942158429075d0b7616e8156875f173496b8b3120ed0b762f5802508ce43e20abccc305ba0ebc23d83f30296081c81e8561024602dca21853b250624e44e68927121e19bc0ab8ce6875f0ebc23dc50119890ebe1ff903d0842081c284847a85bb330c16e83af0a02338a1d7c3ff207a1084a27847a85bb330c23f811320f604f416e84f722624b0c21486bf212a110400c8021075e0e442d48bcd0a0e2f422d4c429085611fc02e91130c720f5c1d08b9c875f43241c583ae88f71f9c3f8847a8b3b00943bb45578bd60fe43f28f910a8d12ee25b84bb07962c041c58b0a8a8f033475a45098c0e172a233c1f51a910b761ff87e70fe2330c089847f20f640f4210847a847b0ffc3f28f911dc6331a044c08918ce08f4044845a827304e41ff423d81120fcc28482dd007a34fc2338d231c7608f41078d3488cf14242a3810f07e600f469f848d1e3e34d423386b11a7a3f8428986df021629da233cd350d62119a16ec08905ba53bc69142dd811214242ab82dd0a8f36dc68842dd9a7e350424683f31c7607b42a3913d0c220b722abc06d0a11151e08791b518f21a5c2d2854520e114268948cba866b03dc2358334879300cc6354223870e11ac2c983c90ef6363441487cd0ad6442483c85d3001210bc37287728113022411143c38aae200219ac59703ea0b141e187e08447088c19a8c750a8e1434632850918d23c7c631855d9dd631f2284c23d0a11151e74c920118d22acc631450987e600f46394335a252312a111c33528b20cd410682231c7607b41ef850d07f60f7c3f28f0b0a1231f463d45098fca19dc3f1934f0c4e320a111c335041a0f7c74c850d07f61f946348c7304463192277c1f90115130e6e9937d0aba41da194c0190761035e10586cd0c0e035c19443358e9e312a044c08906690bfe4e489cd0b06271a0d5cf550d2e0bfa044c817011104e67a585aa8113022409c81ab004a0f7c2868109239d06ae1ef905d197904e60449129198e32f4286917d0fca3c2c085903d084231242508ccb0d3a5132088c3df029a3532044c08909860b8c65c8bbd05b22ee409c408983560f7c02084c30b261d3c8be87e51e161db41b88203004e108c05591b90222022466283ed08490226971914300221a746d48088898744a4663917d0fce1fc481e856108424df423dcccb08db02ac970444b8d4e44da21ec42314b106ae21e874f07be06ac109910b0fca19dc7858033232632fc3318d451e3e36dc68a41ab87be00cc65f8e99240234540d58d44887b1d3c0198d59041a32fa0efc38703bd10960a0848525563b6403bc9d300f63f8c101848501ba01dc9554335866a538c212912926a21f94785876d0fce228c3f8802718fa4a347d480ab084632dc072810b001202249708cbd04e6332c10193031fc21a746d38cc4884f16547524425a252332219ad4e3251a042407f8cb8861f4c8485a909a8597356c01e8d5884eb34bc01e8d30847b145473087e504473c2c33b8662827303fc09c41df8b2a0a2a0d5c1f71f6105360fa8eec82870f747764139814e14548a287e50fce1fb43b688a30f1e434c7c38f571c3a05c42138009005e00b40e8832f1c46364a095c1f91231031e0e593c4815f047c23c88ab0a4a0fc476b922e813f07b4a1a403f813e480401f8513015e031c09582cb069104ae06380af013e48041a484f5007e027c90080af018e04ac2898349018a050c308412b818e02bc04f9201007e031409584f50c2206ac6618491237104ae04f9201018e0d2405740c7815e027c01f8513018e18440958139247e36141658029019a1f6c0198dc30a02473a09cc03f0256031c30880af09ea) (ReplayFast.packedGroup 6 0x40f40e781c11c9e0abc17b91cd043e34c2159c9d513ba160c4ec42afa07a0fcc01e8cd083830fcc01e82b283370fb41f98009047600f431a8561207a20fc0e783290c2614ac159819f148e070410886cd23f6531c05f80a316ce0b5c4b182af03360bbc5c541c19c9e002411d8a4706520fcc01e81ab03820ccc28682fe866700346618f4f1ad90bde4bb897d0b0625e20e0c0090476291c710819f07e600f4309838503820d2c1bb81b303da170c175841d19790ace81e856107da531c17b868305663a8c85183b08653002411d895713aa393c94343138de245dc2f783d1074a403a181cedf07fd0bde1c28b670af606c40d782830cb2084413d42f1839e143493b42ef88724d92175cee31f221f9477683ff0a1a0032174c02529ad0b761ee8c70829f22947ef40c7823a22ac8ad852508f2016c1f88ed714aa031c270400d87be35b2004c00d0012319a063c05b229616841f7811d22b6149445590d514aa10e479d40898702441c5064009801a0104063805b011200cc0048be11a6e48d41568d351a22078c05582c51c9a044605b890480132f8400488511a7d00266a085f307f21f9433b876d0f2a009c05594450016002491a8d3503ee45b49a682e928a5031e00683f301120b7401e8cbb1a7e031c0888d3c818f32ec1f98041006634dc01e8d3f07de2f8423c81f91dda031c0a788611a46076c10b42dd81120fcc00680410be62f8465d802521f207b416e80250ec2350216ecd3f0ac240f488980e28253047c95c4089801a022469d400d801a04a41e44139822614940a09161060622aa094c817025100d62c9851b23ea509c3f287ed0cee1e3c01a4129801a022402081390252312c90b8c64825331bc62583f3007a31cc5d3859503f200a40948c71233e1f947c8867704b6019c77a85ad18d2039402e847f027a50242a8853f25d60a6a094c5950252076c63b882318d104e60208089001a31bc16e8ba71faa081c2b09147027241dc1b4827b0b9a06cc35f936885c7444c89842dd98e6312c9e38c7484b708047b742578aa242ea11ec0330595078e7e593591fa1003640b800c83ab0bbc9a6413f96c20bac50c40c7804a07e47df8ef11f221a743f28efd1d5d003604480c7001a04fc019802507e600f41dd8d59072215442ca81f921f904fe1f9803d008204fc0ea81e3242e34ba0f1c1f91dc63bb43b38f9107820f7470487e51dde0ffc27b851b17b234b469991390c0221dc7a941d587e600f46b58025292234aa09fc3f30082009401e813f03aa078c6068d7116de0f748cf88a70fca1f9c7c887f11d6a3f540fa8d4d045249846bc80ab019a2c0c970847f085e10848ef90de84530dc4300825a83c70fcc01e812903b635e46a6851903ea08f20edcfd508f20fbc2928ed7023e4ae445584291ea61b0c9178f4d1fc6007c7f441d5827e00942ca81f91f7e3aa43b387631f221a7470488a31ec21f942d683ff0aa213dc1ca92c3084202ac755413f87e600f46b5813f03f2500c776413f804a16540fc8fbf1d523e4434e87e50c463bbc6b7400d818e022400640af8cde2c42006c3490082330c00680af07e632e428d80ad016e244448786010a7502be1f780b7177e32e4056885712223f548a592291ea617640f1400d8082330c1f9803d198e04fc057849107de0fe43f287e711461fc47ea800d00ba11fc3dc83d70b422efc66590df0886146433780ab2526477a09fc3f3007a331c057849107de0fe43f287e711463f54006805d08fe044c0ea813f215e006403d8b3121bd075623f805d07de4c4c8ba81ab00f60a4c86f400d892232dc6628fa90b2a11c400687d6815f0fbc23c85251dae075408f88ab25721b542148f53015e3d3400b801f0ae2153c1c583ac83ab0fbc85881ab03760fbc85881ab0a4a04a45d68ccb196e19bc28c8b2f058a32f2094cfd508f214941f78ed70c02188c1bc8f3b0de21af49a0843922ae3f8c1598129245105869fe867882af10d466a414384161b5c08f8bde8273076c0b0411183f2050a06bc5232271031e1f980c7022200cc06b4111869200cc0ab40c7818e02241f9804107da075411482dd022235dc09c921704e9044623c802507da0f7c08890f903da3f542b091470272095c83b83d7236a405c132c0cd10b504461ef8111228a1f947c88eb504ca109492f42dd9ada35ac1ef83f91dda1f9c0fa87f1207a15846a4842126fa11b46b7413988f2149476b8138845307541718c13181e009405581f91f7e22a43b38763001600bc01687971146436c8b68f5906660744114425796622f64015912a83c710e419481e283ab0fcc02081d50b4e330c12b8cb90a3602b405b8911121e148c3064257999202ac292859308f22efc8a287e50fce19dc3b688a30fe244e421090d325c2039466584b713ae1a74a2b8cbc83ab0fb46618bbf198e11e409c903d1972444c05b80ad10ae0f5a0ddc141262504e62928207207a15840b0833d2226405c12a81d503b6063440c8190818f031c1a480330272055e1718d5a827300cc1f980d79f8e3562063c0890082035c063802502721d846b94139804a17ac59440c787e601040ab85a70bd604e46648cc50a02031c12b8ccb0a761b9c0dd425786e6467c3f388a3197202b47ab81cb0fd620bc1018b2d04ae02dc16e87370432244c2c3937a818f331466485930b4e))) (q (q (ReplayFast.packedGroup 6 0x241f9803f041a32fc105917d0fca00a4084876d207a158421093be811f022403e808f018e00cc8c98111842634dc8478d44818f464c10983df0066512c65f83ff1cde1f947ed8d14811f01f410983df289601f4044820d0691022603e80331ab601f4044821300120fcc01f8817006601f43a78cbe811301f40198d5b006601f46ac83df0066022428a807d23ea1f947858677011e198c69b8d451e3e34542359510811f0f7c019808900fa34dc42e8cbe8113022403e8270811301f40448e3b04120f7c28a803307f61f9478586771ab2198c6a2408980fa00cc6ac8049197d01f6183800880d30a0c4ba404983f23ba2006c3b500760fb41d58439068d0026006803318d6023c00682dd01120444024800900fa01a40068ba30272318c2f881db18d10226063808882230034637912900d1031e006851b18c9023e3b4800900d2377403e4049801a01241ef8c7480930fcc004823b011201f42d380c70222012404484f7001201a4047807c818f003463a408f818e039404740c78b2607fc5d4869d28ed023e0478068809314643088048811f0024163807c81130024034807d03fe3b9c423406980d200cc0068c6a80d301a4044800d18950226044800d05ba31c48cf85010fd61e84417808f18ea00345d1807d0012467c3f68ba703e6165491382ad032a318c23882c501e20bf2047c07d001207cc10f91ef261a16141224089801a0b746388c6f09f6023c9138c6880d300346258069001a01f4004823b0b4e0fcc0b28fd5244e016c5d18ba7018e08d463280b70a4602a42898088822300340cd406980b60fb4006807d0222059423c811d11560f5c034869d0b2207b42d78e090fd6451463a419b8a1a31ba0cac00d18d10446088816580d6039471d81ed001a01f49138c6918de14343dd808e82230594088800d27a905960b287ed0f1e00340048111192648d49ae8c9e82cb00348a293d507fd0446004807d228a1fac41787e50cee0f7c0f98e25043e4c342c2933c814b0f7c6ff400d801200cc03e85a7014a00340ff80251bd61d8c7c888a3039e3bdc77684e51e0606547ab8edb17de2fac01682d90552059438b81ee801b00341a480a58012073c03e84c900120294006849113160fe2052c009039e01f426480a503820fb423c8fd5001a002411d807d0b4e0444292819b1dae03140ed821703e6218411a41c18012073c03e81c103fe37ac77b8eed09ca1d8c1a883bf09ee228c7ab80a103c6063c0c8812f02820394769850d1a31078e28d850d1a5507060068ec51e2a00220cdc009039e26ac4ab819b0de214ac1898e9522ad066e0068009039e255c72389dd0cde332a088c00d0012473465c40a587da0fcc004823b039e01f42d3861110ee255c08884791faa0f5c553859113ba02940ff80251dee13949188ea906a21c6427b93a71af502961f98009047601f42d38611039e255c11b80a512f5044600483f3047601f42d38611039e255c11b897b014a01f400481ff05d5029600681c1001100360528e4d07e60034019819b048500360528e4d014a48d4006805b217e078c00491cd24c602ac08840a58012489c0e7807d043a35240fe80a50fca1fac3f386770f2a1e844518f3d04920b7c8b680051d79029603e8009001a489c10e85951a9207f405281cf07f2467c77783bd077e35a46b78fe11a323e0c7ac82c504c508760528155244e002403e93510a1a1f94785867706fa2f8c5f381f3043902969138009014a473469540a580124734052421d8012073c03e850d26a23b843f287eb0fce30843d088a3043908d61f7847924523abc21c8f3b1901029603e800903e6073c28693511dc21f943f587e71e1619dc61087a111460df41228f57184a309c05241ef80fa00240f981cf0eaa1e74781824516f209220acc0271ed23d5a098c13102b100360068e4d016e0fcc03e85a7001208ec3088488801b002403e94e3001a0fe43f587a11ada073c8e68d2b240235240fe9050833747340044199817e10b42d2841707ad023e03e800907f61f94785867706f901f6047803300fa35620cac3f302d60ba2071c3df1e9e2f1a047c3f31f8e01f603e808f18e50356119861112f5023e036807d07e600f463a83df00123d3c625407d801201f404780d5246a353431a81ef239a3d6c0d18d2f1146087c3f38d7707fe031c5b740d580fa00241788d6a811f01f40048a91198d01f6036819b07e6002411d803d046618d40e782ef239a023c06a807d023e084436b819480fb0fcc004823b0c6a066c01e8233107e073c17791cd011e03547ea9147207a15840cc819f1c42291c727911300fa038a0ccc009039e0bdc1738945047e252a06ac03d0a4a14c430980d4811f087c13a407da30e41042468635046a170c961807d1caa023c0cc83a3074e061c833408f90f6219443e808f049908d61f9803d208a171c15980d5094e08d41d083a509d50bde0f6800907e600f40e7823b10be255c32b86130b7214c44a8850105fe0f5c23c85eb05ed0bfe1ec83ed05ef3bb466242ef907e40f42b0800904760fcc4318947033e3884727911305ee038c1d083a707ae1edc0cc41c1843e33220cdc19b2552422407283f3007a00240e0928d055f087c6b641c180124a346a481ef0345066e00483f3033600f40e785eb1319066e1f98009047600f4119819b0ac2) (ReplayFast.packedGroup 6 0x9c62908ba884df3ab404d922a84c717141c740c7818e13b2126c52f277635fc6d0818c801300245664245801238f2121c009276908fe0048d46847b00245fb423780122fe211ac0091a2d08b60048d64845700246b0422980122fd210ec00917e508560048d528413002463641e38012358a0dfc0091acd066e0048d38822304440cd8d2a834717440a4419b8222078c0cd85d1038235541068c6e8337078c0d181110ba2066c0df856b1aa906fe7b283b9240626a20d1c1e30ba206fc08881e30ba233dc2b583b909d226a2088c1e3034608240888cb884270f9c02d84951d6e0ecc8f286550cd6482c21488f7088214840ea94eb0b6a1514062860f246a3f8c86a86ed0d7a045c915884b151219e43a142098412349c1068c64841332e403591e31b4612b41094069a40e49c495a92bb0a8601a49c241a39c9a078c104821504360ecc41f83e70a5e0ecc20385d11d6e32ec62581cf0156183c0d191e5085239642208e2113e9068e65d89d7088e087c0d1421b9896083465f421583c64af429782139b4652941dc926b134e2694227844d121249044d6420983c60824625820d298a32fa106c031296108260f192bd0ba23d941dc9203274a26a45d6856b135a19bc67e41e38262078c0f7c0091a51078e72681e1801233020edcb9111da062a0eac3ed0a3d070693980c5029106fea548b368337016c1f3803b076e3a641ac41778c163c720a4c4951d6e479409cd4c7097104c60048d5e82230f9ca8e806a81a31a541698efa818f35fc27540b3a94a01f421a8cc4811310d403ecda307723d949358b48806b4d4c6a240338cde2c0c268871a8033108c41540098012485c03e4009806602241f98009003200fc0a48035007a174466380810595022600480b30032031c1f98009007e0222063c0c7069203441f98009003200fc10980330a3639843f28f0b0cee3f9c6a28f1f0aba3452068c0331aaa0fcc0048019007e084c28d83f30012006401f821300660ffc3f6878f246a05da065ce130f2638247b0878f21ba032c79e808702e2086c09840c78032116a059c3b507e6006401f803b09b600d2040c3ef1d6215c401d83b5143e016c1c8838f04ce020466e8e59247a034203ec3f30012006401f821309ba00d200cc01907e600d42e881110479012630083710c461c3c06386c9154100660048fd9003202cc00481b7006a01f409c8049042504e610181dd07120654116822b09ce06fc7f98c19012f108c277407d803202cc00481b7006a01f4044d217042501f610181dd07120654116822b09ce06fc7f9866b180230645f880890cde07e4602843515d900660048fd90066006405984271a8900660598019042600cc6a294891d25006600480b303f200d40db81dd003235146aa8bf10b2a00a408388231d02357434e860106f214c404b401980120774059805f036e00d41ed80191a9230044928d6f0c0203247f58fbd1ad208ac21a8ebb1fe6178c554401987b600240ee80b303f200d41f981b70032139c2ca8139033635444e28d4b0cde01f421a8ebb0aa22f6c555419b84b6208c7c893911ae904e60fc84bd07e211e429281391dae03342ca838700523bd47e18e810ebe1d8c2a885550aa61a743e590e31ec20e5475786610d0211dc210801f2075006600481dd036e00d430083790a6206547f593a91f7a07b411581c11fe63854973818f0032005c01588ef22963d4c1f885910c9d0656300910c82cb165411041119fb20022063c0c706e2188c295826e81c7108c73a40c983ba18047f083790a563fac84b836b045638549e940c78c020de4378852b1ffd02ce0048fd9102e0d22052c1dd071208a4116822b175a06fc7f940978546023e29881c08113047c1b883f108f242c40948525115610ac21483c51dae024c9179229016638540f0801f27c615cc0e4407d9dba16b201ac07d006901e63658531096500d61388033011200d403e8079011e0fcc004803f0426146c1f98009007e0442047c5a70c6a08547ea8561228e0da40718c2a80f3002401a820d00fa0f7c04482b11faa07741438293052e2f1c8528239211a09ec1c4821280d30ed4063806924ce025c141857b064501a601d93c1075640cc1e78068806b002404483f3019200fc03e8213006a371428d8f0100f21f944aa8cfa806b02240b2923500120fcc064803f00fa084c0478551014a0fcc004803f042600d469a408f8112059491a800907e6032401f807d04260e5421091450fca1fb433b876d0f1e023c1f98009007e084c69a851b015203f498b81f703aa021a0b2c0c900fa0fcc004803f042645143f28f91011e0fcc004803f042639dc67440c980fa356403e8165042602240cd8195001207742c981b717e23514014825b1b22041c3b3875f0ec6357470487971c263d8429891390382108468a80c900e604bc04280a11fe1065603e81650426065404441c1822611fc9619131283e425435e8429204e3f8c8e0419b8012077404483f3023e0dc41c4939d0c1a14c4a0f89d70f72135a0cace4d197d059603e881725b232fa063d20b21e629c2047c51b07fe1fac41783df043e4c340f991ef0b0a0c0a044c07d08e601f41f980890b4e08f4044808f07e6002401f80c720de0022063d17d0fd620bc03e8089011e031c1f98009007e0f7c2cb856b0baa047610c8388818f)) (q (ReplayFast.packedGroup 6 0x3bfa0e2c1c504c11156446845511ce1164445445588aa114c44945019f020cfa27dc6f1067e1c3a0e2c6c5007a0fac17b859b0e3e19e419181c5297d013671d806b1eca0ee479881a70099105e20b9272876f01ac1db818122dd13be2878018884f0b14213441f88d6108c20f861c8933108c24c4263914638dc13144ed83fe0334353850f00ca1d9c3b28e091c6e3f947fe44e592a22564229844d08b225344a792d11201026629483f100ba05044f4848522e6337476c88272836135c09c809889c3180ca6e44dd8212108ca308f7080ef050411d804100ed136e162888481931ac410080d51d021d941e38e371e09012611d80410092032226bc3eb0a5e12e2268d3ab1001131e9418e4123d912ee2ca81f9271d01fe21a807e8973017489884a7a0d6168416944a58a063eba0a7c69d0d62053a248d20516c511863378a3c882f031424a83b3071e195402d83eb085a04e420b84610751122e09c929a891328bc08b84eb19021054856447b8c0649ba23bc0c508f20fc42908ed700ba3d4c7578a2f1e7e045c08c8c8088ab0284210845511190d8e33788f286530d8c194401d802e007452142e1882e0b8215cc59b05ee171c3a2873f057236ca147c3d7094a11f414785c685eb17b42b7914c851f0a3c2f642b585ea2272147c6ff056a0a3c3d542e1a3b60b84216447388ce4892236c0a9120d11a62108da2876f0edc8084441820a144405484230881119e3ab878888c317649f6445f87022a243e443f387d610241f98e1688bb24e4202893c883b0fac263841c88b70174a8a444781f607fc0274443a4e6176406c443b83e2013a08bc52108f23d8c915404780b63374a3c811708763d4c289804688830d4c991443b8a4613848974117872a045c89793190a46488c7d344398c064a8a213c66f16650e6e21a839a884b14743378a34883b0ee41f58e1707e63cc21ffc68d06cd0fe621180ff01520fe21fdcb9911e6097a1fcd40d1ff2435a1d1c6b10d4e0e8a1e0c3c125350fce2ff853887bf39a403242cd8a920b342d2439b87361f443f9845e87bb383c1ed420f87823ada093cda31eca19542e08da31eca19541dc806b1c76016ca638449017e10b410781a1034e10640cc812700b20fa44ba828115063d549d043db87d238ba174c3e905d2102a1e4c511016e0f0e05483a687830ecc21c83b0877b02b42888f128777182c3ec43b5a09e4fb209cc3b323ca04e41c843b19fc60e421d7c3b312110e9e48883a59212101448743a3a9b635421d0c56b14c500661e18018871b4094802431f8ba20c7a1bec42306a10dce0ff8d9486d7108c30e90b509410d66037907286a3528c358943c855b51e4156428b870e0a2a1a5c027221d038e28880e281b30ecc06c4081a936020215ac3d105690d261f1933881bf121c06f4347a9ea00f2199c469007906e617b81b8865302348734323932a00f2189ce3100790c0e6d2803c85ff4dc401e42fd9c3200f217bc5fb00790bd602e80cd1d3a016c0738cb685e319742cc42d38856110a163c3e11d8502be28780ae84bf1a3436c41618ad62e1a04ac2950a660de43058161072a0254727864b05a505862b1853306f2182c0b093cf034e097a04ac53306f2182c20683cd05e21d1c3a482c7040e080c04a42c7a7520b1c3a3874904be1a2455788e8836706bc82081b285e314cc1bc860b058e4f3a10dce5d04350bbe0e58f8885070504242828285d745c43fc87fd05d642da03bc48500ee4aaa175cf6100220212174d51908110b9e30294dc85bf18149cf42dd880e23745ac868d0b7e1b64328838c85a7097c0b0c161058d0b2e3379204858f1d1c17a874882af49e421180ab09f2055a141d173050613c2131c9db0089091630594dc8427033451f40d58402019a046c3eb007900d6036808d048a174440b815501aa084c91a8263039e02b47ab875b0ea61e843e592ed0069098e63587cf18e509162e8881702aa03541098d37218a319a046c5d1102e055406a8213246a01ac71d94a50772368c7b28e5d04c649ac0d3805500b200dc9208b97011a174416383531a8a1f3c6a640d58ba2091403680d4858f05540cd806b217e01a4a5280e51a2234dc4038d3c816702cc66142a38cde117a06cc3e72982479205ec56b011102ce08881e1016602f41638c4b1976055405681cf1eae1d6c3a9880d0f964bb465f83e701b2331415182a9199503666258cbb039e3d5c3a987cb25da32fc2e884790a4208cc10f8903128e036427942c7977e02f4159c60906790aa63028fa48547141415140bd8166174462580ad017a32ec1548cc5039e3d5c3a987cb24f20aca154cc4b197602b48f581cf1eae1d4c3e592ed076632fa05ec0bd198a331c05985d105520ace14a8cbe8553312c2828593015a055415586e71996182c296848a817b02cc62580ad02aa0a1c663852107d211e42c98c4b0ba232fc2b582ab0dca48ac275809b1e0e18bc31985a50af20f5c05e888e852b0f9c1d983911d6e47942ad841508820a542bd8b6a84eb14b4a0940b3816639742e88275197e32ec3e78cc685470d7433786e70e3509be29683e908f23b5c1dc83911b4610a47f186ed04de13aa059c5d11c3e02cc65f42978c1249ca149c60b25650a1e1d991ea85071a5487d427b969e100c5a5427587ce4b141db84090a5a183a059c56b0165) (q (ReplayFast.packedGroup 6 0x8ea8f90d0800b00d40f74003800604c491a823f004200fc0f780fd0152066c1a98035045a00f40f18005046a020410a816b008e08ac282843502e21e343c287890f421f2c3f8824909be0e62002c0c10042066c0018131007e07bc01a822d007a078c91a823f03fa03f4054835300b608dc11482c501020854403822b28be452c22f8f5326b20e545918acf14120684289804b0a1a3cea001c021007e07bc0cd848d0a22003401e81e3004608d40548423061e000c00280ed0a2208f40548423264220043fc87fd0196200a011c48d001a00f40f18021007e07bc288801906b1008601081e3007a08dc158800c80430654010876700ee205c03281e0804301dc0ee881703c201240ca9245012e1d8c2a88f61010600848518273210500860418195012e1544024881703c249143b28e370f161d8c7b080290f2e165403b81dd02aa008c010819303d60b0c047909b010e08d413981b5040608fc17282db05f204c423f92c085f3123424f812d21d1020e0ca8f73012d008e0ca80970aa2012440b81e1248a1d8c7b0875f1c2600a43de879700ee077492c81b1040609cc11f83390046017411a8073058a509417c80828673012440b81e1032a49143b18f61012e1544014807703ba02a48594195902e07e40f040978b2a01dc40b8e5f03c1023e054804880ef205c0f080fb0093012440b81e0809301dc0f7906f011e04c411f81e30402025c02481be811f01dc11f81ef20de078c1008fd9042a077411b823d043a08a4083825b0ebe05341168595104606fc7f5808f04324e4c11a414d84b61d7c3e58767105e382401481070402164ca5d83e30ad61f149b090bb210241e474085d30d02104c2a9855506721efa03bc1dd03de4e7403b8131001a00f430080a583c6025c0df4077840607740f780a5037e065403b40a583de07749ce823704521c14273814d014a18320a6c1ef023e080c1b8803d0dae48fc0a6898e860f025c0f040498262017c0069435009208aa12bc1ff04ad02f604491eb0ba22cdc69e85d1017a34da03ec56b00f902261fe8d3b18de120c2e883071aaa04c47b283b91b4617442b592030926149c0448d68892735bc941880e890731bc0988da30772103c204860b07d235bc94184a51ad112060f8883106910ff6637813104761744119821f09250d861b083d6863b46dc98941af83220ff40c741978d960e020c3c187032e1564a2e8575063a06ba1dac03502210e7e2c982aa86c336ec1b084ea871318bc24183611bfa13aa1b0c48329d10d4631985a513690cbe2b584650b261ac49b08d8d0ff21f34414849d28660e7a175c355160d0a7e3fc881b277a42e452c425780ca38448c442398806062a0bec20b0c124b2c747817c837b3adc11d8041027106ce02e83b482fb1824505413ba2264bd203bc379023e14c4a0f91af13ae2a2c367818d248211f489f874280e3108c05580270a7d00360388817001901c60068131045a0784211813b00e201dc0f780a902fa078c10181dd03f204247b887670ec638247b0808704e6095c0da417d826201dc0f7851100e204ec006822d041613d410a84e90ad615849be853d001205f45c3407780e204ec0068237026208b40d981e3037a11942358077045506f61c48fd904320854a5d8d8d105106ce0068071027604c40f08109084608dc11684f5042a41f411581b30f8201de03b82348367082c114823709ee143c0df84c30c0e1b349eb941909024b340de86f5047101c609d82d903c200a40988423001a08ec10480ab036607bc05b8511224e0ef418794230c76243c3b18765053e14f47b0878b0e0a1dbc70e807106c106ce10480ab0276078401481310212108c0068237045a1cac11a807705d608aa09dc1e1001a04c4116823f027607bc28881b309ba078a0d9c00d02620784116813b03de02a4084812d213a0774103856109ea4294a2e864d148104ee11f81e1005204c409d82a703c504ee09d80ab065d04ee09881e1027608d411f80290212108c103903d0ac206cc2cb81f505d600840c98f7104561d9c242814121b104ee11f842302761874197d06f041104ee23581090ed61dc47b08e130eca1ff479594071ee10036098822d033604ec211835103de1444006806d03c60cbc1accf1f047d003609d813106a207bc0548511084608b411a846b00e60d640f1830f26423fd401387f9045608249b0800d04290d6609d813122a60d460cd822d007e08242a28235021e42240f185350846042ca518351103e11947b0822b06b20d2a2a2c423033611ac079854503c60d4429a454580e64604067823e8a6b489c11f432f8d6a3a7ca51413b826207842118109005214d40f785110152459ca11830f0c761d8c3b28f610f1638dc3b7816902e21284038832f02761e043d3893a8a6b04c40f08109084600fc10480ab0a6914fe288830e82b3073c0ac453b86923074735882889bb1ac40fc84dc8a6f087c0ff8e3e8a6b1ae48b34523807e0fac7994165847e080423c81648a3f0fc42428ed7214109260fe82488a37166c8c887508a3303ec7e14515a20e26821dbc3b723c5143685f877e8a13158481e9147040e3f541b49113036617341c286bf11d1141e35384dc85eb18b434494f885c30bf42cd82f7007a0fac29783d705c200f4299852907d60bdc1d9859b05ea0e5222cc5ed0ade) (ReplayFast.packedGroup 6 0x97e240800b1839091e4e889b1080a2782120d06509a508be91c8e3909fd086e234918483d7029c78941e1804a3e4c25d8d5c83bf164c23281c918d231ac08682011c360cba0e4c025287e0a9c6a241c580da00146b8404b858a012a0dac11f0a5e183c57f8a8b21ea0dd423e870b023e1ce40c88aa5248246ba0d9c8251e223bd206fc4bd0a5e4b0c898811303660e5c06f8d411a9e4afc18b83c50f721b0c21486fd239624dc6bd8503086a2cd459d40df8a5e4b0c898865100ba0fac46d925120d629541858be101be3d320d9c1ad07d6494483584431a6d06b6a628d5a834b441c4ce41a3811232a20ccce131e91065e01e822c832b016c00a4053816e349c0298d5482d7123402f83b4819f001403681e2800b02cc2e8800d0166393400240b3819e055401a80b30791059e41d8d148293411c4b24127902e319a067c035091a02cc2d385d100b6033c74c8c65102e3c7c6918d2503fa528c0e786b110361f2c9768d2707ce12541ff8233043e2b1c0d38a8e819f00d406780fd091a05240939201102e34d20a4c9651a45049e01a86b10b2638ec0f685af006a367440d40fd902e3442067c035091a02cc2e880cf18c6343c5e992011a26528c40d87cb25da052468a40cf819e00d423580b318ca50fc6938bd7091a068a067c073006a02cc07e9201019e31a207ec03501e611ac24685d1287e48041be8be50292351201ac05f022200d440b8d3b0ba21f3c074c1c11aa902ce71d8205244e000c1dc83910aa20e3c210806b01ca38ec0f680430b26016c05980bd1a6a1ac42d888211c6e127c250846b08ca13dc68883dd1a7902ce2e8823300060ee41c885511c7607b402180b32176206c3fb848d034e015401b85d1076e056c0d081c900b2156c913838f0caa01ac2d3805b017e10b40938449172e066431b8e991c2a05cc1ec82d5069e1b942eb40b380be044401a808880a714441e1401580a6331c0748cc901fa32fc00a87cf197500560f080b30c16540407e8cbf01d2332400a8cc300a6331c662846509c502ce0748cc901fa32fc1f18053198e005466181e11996143c0598cc508ca10d4373880b09a6312c3ef83b9053d02ce0f083e9016503f60f080e9002a0702074c1e1002a2eec074848b03c203a46d183b901fa059c2938cc50bfe0bcc65f40e9802a330c0f080fd02ce149c662846500a6331c62580e903be32fa074c0e91972078407e8167189602b42938cc509ee00546618053198e2eec5df83b301b2108c1c885430ac616540b58cb7036604e405b85e901fe284c4448a1d099e430a0b5d3210ff63de20b3c0e91972332c0298cc7002a0fe466140fd80a6078407e918f07d6331c00a8cc319961a9c0748cb90a2e0b7207ec1e101d232e400a8cc30a2203f42ff8ccb175a0b2a07ec1e101db0fac20640e983c20fac41c80b3999619bc00a8cc30a1e014c66386a703c22eb404b856307f60276248825f11c210144764097872a0e4404e840511da025c5c7409d91e6265c5c440978ca2097a029c0531992424403bc077002a014c66482f70b3607842b085c7037240f41f589b305ea406c7848cbb1cba312c0e78cbd197e0ccc04b8cc524d6140421a8aa916562cf40d282db1639025e1f585270de22ab419f915680ef00540298cc905ee166c0f085610b8e06e481e83eb13660bd480d81c51986144427c8cb909f63312029c1e11366086a00ac48d00ee00540598cbf00a6312c01881e107d63e948aa92a3081a332c65c8cc509ee19bc05683e1073500560f085ff175a07842ff8ccb0cde26b40f085ff199619bc0298c4b0c0632ec0e782f7016632fc018838717762efc04b8503198a11dc8d480271f1202ac3aa875b0eda00543a6858f0aa20e542108f5314ca03844494097a40a0782029c0b3197e078404b8cc5086a02742ff8ccb0cde139c1dc88e116a250a402988ce819710fc2228621050a19e204ec09d197602cc65f8097198a10d40f083eb1f4a455466584e7197219bc1ae8b7f168a336c222409d816632fc04b8cc5086a07841f586030a82332c273866f16fe50a4222809d1d95025e0f08097087232ea04bc1e10a4208ec0658cc703e603a4665808f0cde025c0768cb906ba14745a08af1070206b418a827081db52a40f040e983c202cc5dd826e819702cc82d82f70b36032c7bb8b7281970784665808f06c502ce0658ccb016633140f083eb17762efc281866f07662eb48f28b571442256a065c1e10a5a236a059c28703c1025e95181e0811f4a0c92b90ac810712d418c84b281030174253407781663322031c5cf032e2b6202bc0030411012e2ca896f08d653fa024c69d00c5011e2ca8e5e807f20a41a44021a2b2192455080568007008401f81ef0006078402381310a22003c3e08234801f07bc098800d007a078400794230455003e0f0819b03c607fc91c87631ec21d9c3cb81030a22121401480a9231a1dbc1ef83c700de003c0978ec6808f008401f81ef00060784023823f0202066c0fd835300ca1d9c3b287a10f1602a498b816723a2141409781bf04561f24123822c808f008401f800303c207bc0cd8047046a03a4014905501521d7c3b187651c263d843c590d1213647441158421037e11e49a54047804200fc00181e1023207bc0cd80a901f623f498f933b01720adc14082bb1242245c120822f1235))))) (q (q (q (ReplayFast.packedGroup 6 0x23c0a2805d002e0f140288191059e060c46b8d211aa231dc05584da830712c422a41298a4a023c4418525116613848f5873b02524a0c45c844d07663ab4458412987d2149423c84b30252320406394c5239505d608b81f9028a0174068805f10c2085c08f8264828b05942fa817502ca0fa42928479028a13ac51794dc828b14940ba8165011e0ecc1f4847907ae1684928811701a23b5c02f814503f2085c16e8f072396060c1468eae8307295406d41458a4a047c0948145051a3ab20bac0d102ca14942fa83b302c70fa423c836107120d44179411781a205940b181171a7e07c41f4847907ae35e4604805f0a4a05d44138cdd0b42060c2ed922b09d6050468e82d7028a047c1758d4d042e30c20a2c47907d23b5c0a2418388f2149441381171a7e07c402f8183096a12cc09491310d1e353410b8d9b1a39060e6048e2c82eb183ca6e411787d211e41eb85910a4a13846bb94a9298a31cc6ac838905560d44372811682c703446bc816502c634fc2708d770b2e52a4a628bad18e649846ac866f01560aac44f88930dca05cc915416381a207c40b294a918e6498402741459e7e105486a40d182ca48fc0b181bb07d2149471a80d1028a05d482d8e291af635046a781f11a3e1bf4162834105c905d6068923f02ea060c6a7417582ca14941f48e35247e058c0dd80d1028a0bfc0ba41838a4a0bfa0bac1f51af6350468f8355058a23244578341049e2a5473d9154828b03440b2923f02c606ec1f485251c6a48ac0a28183035605d46a741ab85ee0ca20bacd7b1a82347c1aa8899058a05d4464418381a2059491f816303760fa42928e3508f2416c6bd8d411a9e07c468f82c501ea0b94175933514a1058e1f481c703560d1491540d1a47e05941f485251c6a174411981631c5207940c181c701a2050491541e587d211e40b183d7247e149471a8d351aa207c410f81e515862afca7e8271158e023c17587130e2e2c220f2cbe508f20fa476b85b90b7616f41a14183837605941f485251c6a060c0f28d20830707d40dd816507d211e42928e350ba208cc0b183d703060b1407a82e505d64eec2de8a4885d70fa423c817522aa48ac1a08a9c85cb11e4292816507d20b945688acf0e2e2b4ca7e8ad485cb05941f4847907ae16e4a6e418383ea0fa423c83d70ba2149471a8d11043e0d540c182eb0b722ae20c1c3e908f20f5c292818329fa36842de873115f9060e5e984790a4a0fa476b91132159058e91f83e90a4a38d423c805d05ea0c2c0fa82cf02c6344410f8355061e230445688bf1ce2060c13888c525a60b9445d416383ea38d4162830f115e232c18988c902c6170c8aa43138e2e233473888d0859f0b3c3d4922a861f087c1aa88bd106622fa185cd35043e023c33788c285eb01746908d5103cb05e46a1416582ca0bd40f181d5a47e08fc114823703aa08d40bc830103350756292805d03ca44c488981d48603174417cc229046e142217ac1650006082401281bf0a4a11e46c8823f023e012425b4165832e08b40f181f907e2000c1048229046e149425c82351dea090c03987670ec638247b0834b084204a40b242f39e0e045c14886fc85c701cc1a542df81120bfc6b642dd9902179a16dc6a705ab143c1b542c78b2a4e3215ecc7718e21b9c63a410b80da35340858d6a85730cec18081aa83b740b43bc41998212013a0beca8d1bd501f61f38d5d07d235d421a85d100f9050e05780b318e9039e2d3883f18e502be0368c72813f0c6c2c54077819a039c6264023826a008a01fc077050a31c49638c67013e31bc01f8485213231d40a18f710ece20bc4d9834918d500fe142809f18de01dc63892c718ce14a40be8c75015e47741d98955007e31aa057cc7518ce31dc119821f05f602ba0bec09f18de318c2358285019a01dc63892c718ce14a40be86f1169a0ae4634869d03f6157a0bec2f718ee09843c3409f80ee31c49638c6707d20a145d38ba308f248fc634809f18c60b140bc8c7522920bdc15e88cc82f300a40bc409f80ba05f41ed4077897a01dc04f83cb07d60f9c63a8c6b033231bc2978113258644c483d8e8924d610d49fb8c7683330a1404f83e718d60fac63a8109084641f204fc285174e2e8c03b819908fe432c63781db013e0c4a0edc077033211fc5d38ba32196121c1e8805d18ea31bc14284bd286a108c0f68a7d0b9a31dc0c5925723b61b9c3378b7083332e9c5d1807700ba0f5c2cd814302fa31bca1a828482fb14bc1714143850a07c40fa8c6718d203740be407798c601dc6348285020e050c6338471005220140cc875e80f31b2c302852f05be10341e594c9071601e20a1c2850c1249cc63583e1027631bc848833518e904ee3048ba7067901de03b804103b6319c5d38c6f0c1204ec0a141db850a318c27c87c080ef06e40ed82c300ee068a161c52f1d7101de0dc823b00da01dc63a84bd019a40f414a842120fa31aa0edc1b918ea0b0c3028c770dce0f2c25e823b00da01dc33785032846022429790ff2506076a161cba707a206e425e82c3091a54141e58c75097a102c1d9841b18d615e426242c3974631bc36b8ada8577055407d89ee856f0dbc85642b183fe3e4433b80672312039488f4241870e10d4120429f88ca0e1c3a582c70ebe0004892428580da312a139c551092909be2b5821f0b2e) (ReplayFast.packedGroup 6 0x41241c08c65016e2eb40548a0f0cde31da04ccc6500ae08ec05b809907d626bc03592271c7648ec824846c8133050c02b408b891a00ac006804593660112028c1bd001901160368015004a349c893876311463d8494b8ee48057029402894a9005600540368e99240201ac71d80e503da01146398c63009631a2022c02b002a01ac07292011d3201b40518051008a34fc6888d350d62107a022c0a50056005474c806d00a2073c04580b30089022e41d8d1c80c301b40598d1d09b23532022c0a50056005471d81ed00d603949008e9900da014402288371aee347c0258d4e808b01b40228d4d1aa20b6c689404580da011468e84ef1a41011602580f71af100ae02280a5005652a401f8fab00a1011605294a9005600fc03080450116414c6ad408b814a26cc0154061814a00ac0518061136634da030c0a3014a00ac0228d41295200fc0288c4325d9011605294a9005600fc01280a30a52014417b83032132166c1d980611a6e344401888b70ec61d944518e37008a276c2b0903e80c30294015852906060ecc84c94a9007e01440e78fab02cd00ae052808b01320334052808b0132018429494a9014601440158c671a22009406485ff231e053c1d988b71a6e1d8c3b2803104c5032616d8d428057018402880a501160264a54802b09da028641b8c76805701840ff80650ec6228c3b3874d00c207fc052808b013201440e78f931c7e08640158d1503c217fc73e82d0805702941f483b3039e3b3401583ad0aca4a042c64061814a14a404580512952028c69f8c7301420094030876311463e146ac83b3271635e4263920c81430424028408b8142022c0518d3f20a635da050c08b014602846a081ff00a2029424694510382356a050c08b00a202840ff81988143028c05080a50a5212141f4814109e21b9402e83db0d223b5c4f4839f041e34da050c02500a2028c05086db1a21028605280a1076607fc0688dea814314dc02880a31a22541c69b408b814a52a46398c750b260294a5480a318ce07fc02885290192050408484230052022c7b88e5f054e31dc3b1855118d220447b092ab0142153472590b281930294a5480a318ce07fc02880cd01920ecc03280d18ece382494090ba8193318c23580cd0b2607fc635838707c64d843d6875f0f2e45ec03340a3814a14a41f48051258e028c12284e1081252a41d98c7318ea050c6358283002a0f8c1118c628147028c05292c7047614a41f48051019200540bb847b1d3203f424680d10166042c6bc8d4d01ef1aac16a40d1891a35dc6a788351f06107a064c0a3014a4b1c29483e900a2009412284e108120ecc1418cd301a203dc6bb8d4f1af6143c06440f788d607246bc8d591a9a160483692ec81a3347468f82a71a25028e0529179002a0144294837101464b1c1f4824509c210241d980d11af234746bb8d590cde4bb423580f70a1e1f343e98f0b0e9a126c7b98fb681a302941f4852908120ecc270824522f2005402883710146080c5d6945d01f211ac07b82db01a103e66908d1f1a2a143c337816081a335eca1f8d5c814b03e411a80d1002a0144246800d007a3f8405240f980060824068801500a203dc012848d001a00f430e81e30ee21d947d940d1902e066c028806d03c6033c116805b0006082424680d1037e1a9c66e8513039e489c1b3823f156e0d547248b4681a34804067822d1fc208d403681e3033607cc028823f01f2012a028c0d1018e01440a280d1048a04a44eb8d35022e07e4a548c6704b61d9c3af8e090f9605cc6a090bb25da154424a8d36828b04a402080d100a214ac11b814503c6275c11f810704b61d9c3af87971c26059411683f109721f247a8823482cb05140f180d100a2000c104812913ae08fc12d87631ec21d9c7048201020e009411b80410a56164c740869d22724b0c21082e30469051606881d5032d045e0948051048a045c69f412982ca04a40688051028a275c0f894a918e631a40a6883718e9053612d87671c122e945d0814d217609cc6354173907201420b2c12901a201444eb81cf099207c46a68107009d0516068805113ae08fc09481e3020e07fc001804f041104a6068847900a241ec91f8113022e08d40cb8179047d045e173805081a3014409883e9022e005409480d11a7504a602882450261045e098806d1e3a35ac2ff80b31ad903460988051295231bc0f880d11ad604a471f938b055d034609894a918de009402891dd0766414c6aa8d6d1f0a2d3484c87551a9234647c8880480a3014409883e90a52034408b8e3505be34ec0f88561072a38fc82982191ada0c8c17b859b03721bdc93d411780a203446b581f9026214a41f494a918de102408b83b302520f4c6aa8d3b006213846b6839f12ba1b942a884f109d631fc1ca412982620ecc7c98d54822f014409894a918de03446b581f90a520fa46008bfd08120ecc6aa83890ffe34ec2708d6d06a20e7c13586e508c613c42758c7f23590346028813107d235bc0ca801500da35ac74c8d192402123c6a486df26b62eb4213405180a2031e726801480a305940688117028a05d402881f902510146292816523d613841f49155028a11e412880510306031c0b9924b298a4b420b9c01f023e05cc8a8922b1b0206c20c1c01f04e242b408f9151071606c2028c16507d2455412982510a4a)) (q (ReplayFast.packedGroup 6 0x31d404f80d10216020204fcc6b00ae0194638809f00ea31d204fc09f0aca0f94040835b01a1027e03280d8810300046334075813e319402b83eb0842034403a806518e215fc63789af17462e9c040808c813f03440328001002631cc02b8ba7174631c4633809709ae318c6ee875f013e4e641d9839d18d5027e02b8ba71746025c26b80d1019a14bc1f5806518e231dc94185030cde23b42548a6a812f019463880af01a101de032942318e101d6000801303f207c464c40658032005404b81f900ea019404b802b18ca015c0008c6718de4e5c050407580ca00ac632805700ea023c8f58c7700ee4a8a03ac05707d226ba032c00118ce31d40158c65012e029406680650ece1e840e687651c6e1d8c7b0882f282a154c12b86410d3a318c04f82d900ae01d415b81a280eb00ac63280970b2601d2052c097005631942c9809f05b2015c05287670ec61d9470487a1105e3d8471b85af0b5a073434e86410aa603240d180758d4200a408185110ede108c054849b04d201d431d83bf04ee197c1b240c98a424e52052cddd012d027e04b805718ea05346344097802631ca03bc51d059500060098c73000231c403b8097013e015c41c850518c9027e04b805700ee00046388ba30a0a0254632409780ae01dc305809718ea0294635809f0ad631bc2968b8524062abc1c28b83155a16241ca837f1711029604b805700020a5204fc00118e2025c63a83e5003200540fc805700ee182c63581df0ad6080ca2e8af6812f015c00c801503f2165403b860b000231c441c80970a5a0266a1a8c6e812f319402b83eb18e2006400a8407076631ac1f08435053e20246378c6304ea41ac05b80a90b4628ac065815d2a1901de63b800118e201dc6378097100210f204bcc7700ee31bc35380192756005203bcc77000231c402b807718c611c4281808d24a2531463a82bd18d6164c1f28240811b31dc3378c6318e2006400a805718ca052c1fb80cd100e31ac26380b7015227ca03bc00100ae31dc03b8603057a31d402e8c7100320054281866f011a319404b8403031602a405b80fb1b2227c408c8c68812f02a405b8a3522ca28da046cc7718e2140c15e847f00ae14bca628113226231ac935824d279101de0008c7100ae018c63292510a5e0c7c63a406388fe017402b8019002a018c08c8c69104636442c88c7507d60f5a031c0190576005201fc10d09f2254a000c063007e015ca81802b18ca31dc28e8c6b18ea015c1f480130cde00046378521011e23b40b140018a3a006400a80570026040c24681f90e0a1a9c163866f175a025c000855112b9018e02b83b3003200540fc805707d247ac63783bb081231dc27b8506807f006400a803f0e0a00ac63280570c06018c28e80f718c619bc03b80e318dd01de35384d11d7d018e0158c65007e147400c801503f20f442c883d517462e9c02b92450ece38242838c6f0a423d4c110403f98ee20dc02b4013807e015c0318077040e084400983e9050a092c62380c88027018c01f8c6500ae01dc103808d0346319c10881ed0132004c04f8cac80270c843b387970f421d7c7158013216e4d4c6a5409980ae01dc103808d18ce006462f8c5b1366026203bc06300ae01dc04681a3014a006463380f901fa26cc62a40fd843e165c01f8c650ad614ea052c07718ce03e410f8063007e319402b808d034607c419087670f2e38ac0c9803f00ae023481e89b30ac22c541bf8e21148e08c42798ead158a27e42288abc813f119404f4099803215dc62a407780c6424463a803f18ca015c30489b309d202dc05494ed18d5018e02b813b022e00fc6328057011a006481e82fb1faa15848a38875107e018c20284010132444c1b4906b220e0e0403b8123014a226c0c38b0c8133045c01f805718ce00643358b9f01fa07c44b44063807e319402b8875228e15844d98fd505f640f404680190132074c2e4907500c6173ca2e859f173e067c0808c1b1489045e02b86050a5a1b2c529903d0ac221d44dd410b843e15ac12f40c998ca319c06480a481f303e402b40fd98ca319c2dc80c9014a41ac066406398ca00642e786d718a610cc883806281f3023463a403f807e015a073c3e72015038e290808f1711034600c8014814b023463a8019002a02640718c67011a039c63280d103da03e40d1851724721d943c580a50dce05b4631805d0316091a07cc09901c6319c04685b901ce319406881ed00ca1d943c5906b18c605b405240d198ca100c638850b01a1039e65a801904b23182071cc77013200ac2dc83e90b86023463380e308f2023c13883d718ea48ec10f85e481c702640158c6501ce101404681a30a2e038a07bc05d07b5038e01580d1933648ec49340c98422412204cc099007e319204cc0990422069204cc15504220e02046c2f7011a20dc1308098811b00fc04640999f9e31da046cc65011a166c63882fd05fe1414064853920d60262064c285011a0aa4057d42318dd029613c8cae81474a0c38440198032049a04ccc7100ae052c1fb845c803301b410480af003239346378019028620e4913806b021e039401592fd08963c8c79e4019813231bc02b80a3003220dc0a14019a44e319400c8cab0882352a00cc0af00ae050c04c922718ca015c03580e522e21ff43f8851101c610d420b80191935028e9138c650476) (ReplayFast.packedGroup 6 0x1ac10b4097805608ac0018005007a078c11f81f7012e066c80a94350029025e0018005007a078c11586b11e7a208471b8498807f000c002803d03c6119401f8014812b000c002803d03c6025c0cd8099046a02540f7802b04561a9c79e88211c6e03cc7934097902e025a04cc09503de00ac11584fd08ca000c002803d03c61a9c02b80270132311400a4099812a3a640f74095812e025404c8f1f0469026602b80ff0006001401e82db03c5025e0018005007a0c1c0f140958a2e015c11f8357012e02540f58014812f000c002803d0e0a123436f815503c6066c1c08f8a812b08fc1ab8003000a00f4382848d0dbe05540f186a700ae029c0468205140602d456e408d807a07dc0f1408b973623d477f40898c8e19e2040c0891ad901de000820d002501961e584b307165322028c3c5023e0dc4552818d236e2e4201ac00d000a004c028801500da00d40b58d6a80a300ac0028013000200940328d2b00a201846aa405180ee01940284077800a0194009800120a634ea032c00d07d200ac00980010a4211e476b8065010201dc045808d20a634da046c02500c1022e0408065001a004c000808b0056148423c83e91dae01dc01280611ab1022e006852108f20fa476b82b280ef34bc69383110566348a032c06504760104009800d00020204106807681030a1c00640778b260fa429084791dae00ac69380ad01f639dc3b383930ec5019600685a708f2148400080250056004c17483b300ca349c69b80ad05623e5a032c0251f260184691400d805607bc0008013000a04c40678015001a078c0568593045208dc74587670ec638244518f6101f602dc86989110842035c3064061a5da40647cf400d800a04c401580b7005607bc00080ad045208dc42b947d07da431c81e400580ca01840008005002a004c0068109004a08ac14a8d571f6a4bb2006c02b001a07bc1f4800103de018400985a7091a070405b84e90156108c6938031221215ac231888f1de62892006c48d001a00ac1e440759a8a36446ae406180c20196002806280c301840028015091a004c000800d00ca01d403b8c0306224bb48558d3d0faa34b4304875d040e158481e945d012a4a0c1778ab080ef00ac18892ed0f9a1f547c8876d0eba449c6918025021202ac7c481cb263901d60458d5680cb001400a801300020e5c032807520a634f203ac08b000101962468297001901860008005002a009400981e300c234fc0328d7100560fa469791250ebe1d8c3e587f125da35641d98eb7077610bc6bc850f015a0a8a032c465097a078c14a826b1ab1018ea11801480c3001400a801303e2000482b8014800b01ac0368013000a019408780cf0002018c40b80611a7d0196009800100c6004c002806d1a5e35340008065102e34fa032c0a708e5018e002806d0236045468e800500da34bc053848d0c3a1dc40a487591f2a34fa009c0010026005400c8d6d004e108c055806300ca353c08d81151a6214fc68f406581ca01b46bb86b1083e347c0878d31102e11046a040638026011603580148033004c00a8019102e350200cc013002a0064019ce4d1a61006600080ab002600540368d77246a353c1a981cf1f2a3d0412440138002004c6a08045006634c405680191ada009411680fb1cee02dc3af87630eca384c451878b1f3e356c1f383b3052635ec28e817102d20d5c0978d4f074a08b41d98d3129d635cc06c90d11a3e11fc22d82cd261d011611680191ada004c0228d40806700646b680131a8200cc11680458c12305419e4033805635cc000822d002600646b68d41035a49e43ea875d0f9a3e446bb852f18223e2412d81cb1a9e0dc41e2811f0a9a063404980bb050223bc06f88728033004c6a08001003235dc0198d31005635cc0228b931ab501160158295045900ce11680252156356c1f383b3084644943b28e37020608b486b838d1af60eec6b940198026350400080331a9e043400c822d0c1200940158d7324e6119427c8d5b070e0f8493c857d0f9900ce0098d41041608b43048001003200ac6b9927308ca356c1458591150900661168d3121560112009c22d000201946b980331a62004c6bb80630a660062031c0131aee00cc69880651ae6018c6a78075284635b203acd7b045a14bc161811f21fe1b5ca0b83cb07a6347c0c580ef014500ce0328d73000202b4019817d1aed00ce11680251ff6356c1f38505015a3e543aa875b0eb23e44406878b0fe6449c6b682a91af60d74019816e80cb0004116802b07d234c405680650eaa1d647c8878b1bd635dc62380fb23a235ea032c02b1efa34c2031c001020e07ec02740198c0a039ca598d5a80270dec000c097000231a40098c730b2a006400a8ba3174e015c03a825b0ece38244118c770a5a44e2000c01318e6165400c80150002319c0ff805700ea018c632806518de14bc89893830d3a06cc2d74065802631cc0008c6700ca31dc2ca801906e60052032c01300c631946398019002a000463381ff00ca31c403a91af0131018e00c8015002631cc0008c6703fe0194638805700ee31bc03182751c06318a031c05700ee31bc0aa801318e601d40328c77011a11fc08c8063096a10141c74077803201dc00a407ba55e04649178f5d00f642f4371407580ea004c040809f0b2e32c204fc08100ea164c63a408180ea))) (q (q (ReplayFast.packedGroup 6 0xf2c014402f9c9a005400194c50a5e01d408f8371078a024c15f402da0721d1c1488281069a4de2014c0030a5e00a43638089154206ba014c0030a5e4b0c259924118464b52007c0030a5e00243048e3500f249b41e680652a263a241608c1906790036a5980008017010c00180bd1a810026006800300160ee401580b700120004056800e802310946bc400f8006148423c83e91dae4a8c41b890f10ae03140478f531226114c485400d8006529401a400ba3d6000a004c00307d2148423c8ed7005612345eb800b032a0054088806d1a623d4c79f91e50011002e01580030052002ca528001006a47ac05b80ab0c060ecc69380311f521d547c88fbf1a5e224482d400b8056000c2908d2303e2002c006800123d6013c1d992a3106e0bfc23b80cc801b00ac0018bd70a42368c7b283b9085210ac2a883030a3e34bc0668046801700ac00180351a6201a41378d2680130484951852108f20fa446d84888007000c004800d07e2003c0988229046e004400a802d00ba129c005402d80ae0024015801103de005474587631ec2009c11a92890842002a008c0090056012c11f805b000600341f8800f026207bc85f823526b60b1440b819b08be1a12005c009005607bc001800d007a078ca4685188013003c09880570456002c116802d0012004401f81bf0dce0124055802f0a06019c0e3831c80cf274448a84ab126e06144c740498016002400782f9026100fe00781310012002c1168301001e04c400486cb005a14c4961802f801608b4067819b046a01cc00a80cd0022108402b80ab02b1004681e8009801608b4067801503c6015c01280091576066a004c00b045a078c0678015001208fc01780111b2206fa008c00f026200b42989131046a015c005822d019e005401280f501aa1d7c709822b08e20f942c992ef00223d1a017c00b045a033c00a823f001e04c40168057004a10846c8810704b602ac0df87630a623d841a5903700de1ec411a4009801e04c4005822d019e00540168057004a0dc400487b915161b3c8d7823508c610841218073015602143b58e131ebe080c9d74009801e04c4005822d019e00540f18057004a00bc0048049255d002602b802d001e04c4055800b08fe0374380811f027a08b411581bf0dce0dc416c823b02aa087411e902b00124f7c49b829d27fa28145088a31044a089c21b835e8013003c098847f005a002c06e8701045606fc2818009001608b4016800f026208ac3738371172212ac4c7402f801608b40678015037e003c098802d023e0dc41218203175a1834743836c805b015c005822d019e00540078131000607bc017823f005a08d408c8456805b0304016402f801608b411580cf002a00bc11a81ef0202015c0128597214e408a017c1ef001608b406780150202000c02b802504560f94007813108fe00bc0f185930402019c3af80a7007e02dc42c874b011a4c6c47f9035099a2452046c12f01360f7c25f890c807f07bc02b822b001608b41f280cf002a0094080802f03c6164c053820100ce1d7c04688590e9600fc097815107be0d342608914811b000c05b403f83de002c11680cf002a040401781e30402015c0128067007e08ac00180a70eca1e2c16c80b7243e132c266890d122a23ec81a8ab4807f07bc02b8003212500be007813103de002c11680cf002a0404001822b00ae029c05b850511fa243c256903c805b002c11680cf03de015c00a802504563acc11a400b801600fc00a400b807a078c00581bf0456003c0988057005a07bc28580a701f639dc3af87651c261e2c8688171046a0d741ab819b047e080c08c812a805b00f40f1800b037e08ac0078131045208dc02b8fd5005a165441181f9047e0dc4101811f005e20947888ef508fe037409e8009175a502c28180ab1402057c0bd8af0805f16b42d785510d3a03ac19285e113cd00b60168056801700f40f18057007e0054005802d86f6066a005c00f0262002c298803d03c600fc00a822b045208dc02b8601065a08fc0fc825b0ebe1f2c4cc823509720fbc93c8214801700fc00a81ef011a015c01e81e31d161d8c45187670f2e174410e823d0b2a07e40128ee51ef6002c017802d03a245b487281e6811b00fc0f78015007a078c22380568097003c91a8130807f08ac0078131046e015c91a823f102e066c0e7803f046a0ab4a598214807f015c23880f1058a076c7af400f8006001404b8095037e1bc425e809f0132012c00a8057011a07bc01f848d077a0284101800f0249025e04f804b012e0052050c0a105b212344b9896106621a1c19b884f0f6a51ca050c309060a0c344b9895f12e219fc193893a813f012c00a8003000a00f40fc81e28133000c025801500ae02340f78103212502360018005007a078c015822b009601c6a5e8014809700fc90081ef007e015c78f8071046900fe01f88170006001411f808d002a012c0158097a86a08aa025c097091a04b201fc19b0006001401e81e3047e1ac402b81cf007e07bc1a98249054a1e7201fc02b0456000c002803d03c6066c11f81fd00ae012c00a8025007d012e04b80e5047e000c002803d03c6043c0258234812f026480a8003000a08fc046809703de041401e81e30d62123400a822f10b624bc11583f107fd026611f809703de04140018005007a078c0cd81fd1232) (ReplayFast.packedGroup 6 0x13420e4005800e35cc002800b001a35c40e2801500063f147b2400d9cba000a003c00d000e000c0028da300123d9432a842d08322cdc93594c70772003c0ca8015038601b483f8d58801f001427c84650436000a006c007000600141dc883f1aed001e2328003000a368c59b8421000e356c1c383e1001643c4802400b81ca04240224007800602cc00a8109000602cc00a859307ca00146d18421200a430c40180071e223eca004c00b0006004400083b9273200340048da324d6003c00b8f6500424884291819500ba007c066801d096212b48d08013110e235a008c011001e065402e802e8023010c007819500ba0034004800b000602ac066801124a210ec00c4011801a003c02e8d150012355c05b8ed51a4e04d4440400f8006002c0088f65001a003c0008023001200a45f68025072900a6001800b00223d94006800f0002008c014801500120e54000802d00060fac06184a7005f00c4099402d980a53cc5ec402980063d9400080230012002c1f583950186009403590bf01ca12a45ea8bd9100e3012012c42100060fac5f88d571a4e129c1958d148047031c001800b24a2002400c81cf1eb21d547c88deb1ab252cc6b840199a7a52cc69b4011801a000c008852d1c82008c6d180c3000600340088009001614b472080231b46000400c800f07d60e3c20284590b461684012802d005200bc0f484af1f4e233c035807b033a152c00a80cd148900be0088003001a0024005852d1c82008c1c784051b46000400c852f07d600b401481e9088a233c14881a11dfe38ec00a94f301a634ca014c0291ab900b66ba802981561182012c66b180a07a45f840238006002c00480190a5a14bc1f58429085649ac1c584ab09460f5c2d185a127ea008c4ad8c0517b210d40548a128047000c00583eb001209fc14480c5182e030c0db83830115006629783eb016e368c14c895b051a09fc05c4011801a0024005800307d6006430185ff1c8210241dc838b00020044a1480e1153e073c69e8d3708de350a008c00300160fac204838b0772002400c85ff1c82003c0068813087e106c85e88cf05ba020c0c792350342005406d81f905da00446974019801603b4001400f801a000c005800905fe0bdc2cd83eb0a5a0a3a006c0030766002c17e800d001e0652006c00307660e442ad91e50012002c9cc84c707d62c2c00682d30076031464394b5027d003e00191e508520ecc1c8855b0012002c9cc84c707d62c2c00b83ab075a52d4700902b04ce0a44007852f095a0ad2009c05d001234cc6ba8d212492008a007c05d0852002c00193990012103c30185df001e12c49178e711b7a033444b400f87aa0f4c02e800307d612dc34d82b91caa21bc478811f1a65003658583ab075a52d42b882d28017000c004800d166e000400580b701560ebc001400d8016002400780131a5a00346934013801e0004009800b001202b405b816b002a009403080031aae14141d3400f8032002c69380a90012355c28280031b460ee4009816b002a03ec01484ad001e490450a400f8006002c00c8d270772004c6d180091aae14140b5801501f649ac7b29203001e00a42568431086e2fb45f88beb08524684164802d16a62a042b68567026e0bc433e83b0805b349c6ab850516ad00a65308d57000614b49418d5d0cde1b9c44f8a7b047229d200cc0090006368c93583b91eca004c0059203003241fc6964019802605ac00a856b0006368c21583b901f6076405483a1142e12b45508b53089a2d7a009c00b0012000c0098d311ae62cdc6d183b91ab649ac1f084350a0a135468f90bf002a03ec007cb4b095a297a005c00b001e000c29780191a6e2fc45f680290396073c01680008053002c00c8fd5001e2fb45f88009000600a4553802f0002388407080ab12261114486844d074d00be00580191faa003c5f88bed00522a9c001852f0012368c7b283b91e6639740eb842924d606a40ce81a7081e0ec41e791a10122183c0da86bd06ee054c6a240299faa000c2978029005b368c1dc8e5d1e6a016402a84292482103c1d880b100723eec30786bd06ee0fd2014c0010156240455084e480335314001400b805a00640078009091a0554088856b072e000c297800b062200046d18f6524d6480c0ec8b53089e113450b924116bd002e0058028805b006400183b9005308340004019872e003c0018009002635cc6d1926b0006004c1dc843502aa00cc00a83e11e663d946a0827b0a0635ec03c84971aee07c46a78ae104b6069c3af80550f965152007c0030a5e002400c83b9274a2eb40078d73094a35ea007c0290006531400c8f65240600246d1926b0772003c016907f1ae100b60078019005200b4726801500060ee49d28bad24da53147b292031e66368c297856b005e12c401e817f04aa016201ec59307b2154401e86e50ba620a433b81f9217500f600193a504ba01f2017c00307724e945d68f331c9a005411d80410a5e3f243128fdd03ba4afc109402d8b26000c1dc852f13c63d942a8811f27761a742d5881b0fee0474a5d4029800600641dc93a5001e393400a94c50a5e00246ac8d571ab6357403a85030cde1b9c0284019801e393400a8003298a14bc004801900ee3564014802d00ea357408f8371031a46dc0c4402d86f2182c01640298006002401783790a82)) (q (ReplayFast.packedGroup 5 0x1c00080ab016e108c004800d102e348a006c1cf13ee289c50c8e4f298e0e2c1d98a3d147239142c18a3a8017002c0008003000a0fa400392688017010c002802b0792000a003c00b0006001400380350bfe00ac6998001016e02ac28783a6801700140018007006a180c00585ff1a860bdc1fc8d3e801703fc0038001014e001c0008003000a00d417b85ff001635e423387988017001c0008005006a002c3ab881e801707cc2ca80030bfe16b479e855108960e441d981e1244e0052003c00d000e000c002852707d23cc2003c0050056000c1dc80071b464a0c00480bf1eca16fc008800f00150046a908d32801f067400d400b8152000c1dc800504da0fa40158da3001600247b280bf0812003c1eb85910caa10b420c85bf0892001c2a884bd10da00dc01c80110026005471d8817244e48ec1d1851480270314015805f1cbe04b409281ed246e0a6c0a38f1a80230014015806b002a397c0f68be912ea27aa007c01f0e420072003c0031b463d9432a855108420ee4062800507d200ac0048d2f181a301c6058d790016145c05f9283085a0f04054866f0822356413e809d02b61fbc3fa869f0d4a1aac5af876d0e9a15a404382a10b1d00160048003000a35a40038081296603a2003c009000a000c0078015000e105c6aa40079ad2000c003800124f21f543ae8f89039e205c69d400f801200140078d6b1ad22ff40018011000248846d18f65077234ec05f94c70aa2099c94d8d550b2a10d40ff80030b5a3f0c40f8b4f0fe217fc03f8d6e802300240028d69002252cc6aa4011801200140558043000635a41d980111a5602dc28283a51431004600183b3299a35bc2638ed0801f000c1f58009000a35a45fe806d0b360bdc00a90911a7600641a38001009e033407d94b300ba146c6958d55002e171a002c005001e0004008909100da005417b859b002600660f68a84802f0b840734013821250d40278d3c8023003c0008423000600441d980131aae35c47d58015102e34f40e78f890eaa1db423a861d1a963c7c68d40138002108c23284f902ae356403885950006002440b8d370bba35149008052802300240078001002e508c00a8391002202ac00183eb002638ec035840907e6069c0c081cf13e9004e00980030012105c69b4017801e0004008800307d6355c6b88017293e34f200bc5951806002400181f3039e0e4409c8551075216b42b288148023004c0ab8d710b2a4a040084013a4fe000a008cd711a7a07cc0e785ad1c4e3e22007c0031eca0ee42a8800b001e0bf40038d711f860052007c00f00da018a007c0032442001c00a943503f207c469f400787d6) (q (ReplayFast.packedGroup 2 0x28f2006c009000e002c0008005005602dc0018d2b014e00d49c58d6f175a286a005c0070012000c0218081000a0ee49c58f2d1add001e001800507d2001c93480050056002c000800d002a0424007843b1a45003e00a80350056003c8488d2e801f042400080ab004e108c35c8fb2801b0014015800b0006) (ReplayFast.packedGroup 1 0x9000e00140158d2b001600040538035000602dc006800f106e35ba007c7050a3a19bc5d68a35080a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31402 : (runProg 6 (evenMask 217) (s31402,get4 s31402 0) p31402).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [24, 58] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h7 h8 h10 h21 h36 h38 h44 h52 h56 h71 h72 h74 h82 h85 h98 h102 h108 h116
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u82 (R u65 Z71 65) 82) 98)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s31402 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3747,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1115,Z4963,Z1115,Z1115⟩,⟨Z2043,(R (R Z6148 u7 7) u71 71),Z2043,Z2043⟩,Z2894⟩,⟨⟨(R u10 Z475 10),Z4054,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u91 Z1379 91),(R Z5270 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2313 101),Z6774,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 Z3111 57)⟩,⟨⟨Z685,(R (R Z4735 u8 8) u72 72),Z685,Z685⟩,⟨Z1529,Z5507,Z1529,Z1529⟩,⟨(R u44 Z2440 44),Z7011,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3262⟩,⟨⟨Z816,(R (R Z4827 u8 8) u72 72),Z816,Z816⟩,⟨Z1656,(R Z5833 u56 56),Z1656,Z1656⟩,⟨Z2646,Z7332,Z2646,Z2646⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3814,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1155,Z5022,Z1155,Z1155⟩,⟨Z2117,Z6276,Z2117,Z2117⟩,(R u121 Z2933 121)⟩,⟨⟨Z565,Z4182,Z565,Z565⟩,⟨(R u27 Z1396 27),Z5383,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2355 u38 38),Z6848,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3166⟩,⟨⟨Z717,(R (R Z4757 u8 8) u72 72),Z717,Z717⟩,⟨Z1548,Z5650,Z1548,Z1548⟩,⟨Z2463,(R (R Z7067 u7 7) u71 71),Z2463,Z2463⟩,Z3292⟩,⟨⟨(R u82 Z916 82),(R (R Z4857 u8 8) u72 72),(R u82 Z916 82),(R u82 Z916 82)⟩,⟨Z1797,(R (R Z5957 u7 7) u71 71),Z1797,Z1797⟩,⟨(R u101 Z2738 101),Z7390,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3550⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3866,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨Z1206,Z5082,Z1206,Z1206⟩,⟨(R Z2219 u108 108),Z6624,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u57 Z2951 57)⟩,⟨⟨Z618,(R Z4406 u56 56),Z618,Z618⟩,⟨Z1446,Z5426,Z1446,Z1446⟩,⟨Z2385,(R (R Z6893 u7 7) u71 71),Z2385,Z2385⟩,Z3193⟩,⟨⟨Z754,(R (R Z4782 u8 8) u72 72),Z754,Z754⟩,⟨(R u91 Z1586 91),Z5735,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2511,(R (R Z7116 u7 7) u71 71),Z2511,Z2511⟩,Z3312⟩,⟨⟨(R u91 Z971 91),(R (R (R Z4879 u8 8) u56 56) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1880 37),Z6054,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2792,Z7654,Z2792,Z2792⟩,Z3614⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z3990 u8 8) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1253 u72 72),(R Z5150 u36 36),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6730,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z669,(R Z4578 u36 36),Z669,Z669⟩,⟨Z1505,(R Z5465 u36 36),Z1505,Z1505⟩,⟨Z2416,Z6940,Z2416,Z2416⟩,Z3209⟩,⟨⟨Z787,(R (R Z4801 u8 8) u72 72),Z787,Z787⟩,⟨Z1628,(R (R Z5783 u36 36) u56 56),Z1628,Z1628⟩,⟨(R u98 (R u82 Z2586 82) 98),(R (R Z7147 u7 7) u71 71),(R u98 (R u82 Z2586 82) 98),(R u98 (R u82 Z2586 82) 98)⟩,Z3373⟩,⟨⟨Z1032,(R (R (R Z4900 u8 8) u56 56) u72 72),Z1032,Z1032⟩,⟨(R u37 Z1969 37),(R (R Z6124 u7 7) u71 71),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2839,Z7782,Z2839,Z2839⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3753,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1135,Z4991,Z1135,Z1135⟩,⟨(R (R Z2059 u72 72) u102 102),(R (R Z6158 u7 7) u71 71),(R (R Z2059 u72 72) u102 102),(R (R Z2059 u72 72) u102 102)⟩,Z2901⟩,⟨⟨(R u10 Z483 10),(R Z4083 u36 36),(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R u91 Z1383 91),(R Z5330 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2322 101),Z6781,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u10 Z689 10),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1534,Z5539,Z1534,Z1534⟩,⟨Z2444,Z7024,Z2444,Z2444⟩,Z3267⟩,⟨⟨(R Z825 u72 72),(R (R Z4838 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5847 u56 56),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u52 Z2662 52),Z7344,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3471⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3820,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R Z1173 u7 7),Z5026,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u98 Z2148 98),Z6450,(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z4246,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u27 Z1400 27),(R Z5393 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2362,Z6872,Z2362,Z2362⟩,Z3173⟩,⟨⟨Z721,(R (R Z4762 u8 8) u72 72),Z721,Z721⟩,⟨Z1552,Z5677,Z1552,Z1552⟩,⟨Z2470,(R (R Z7074 u7 7) u71 71),Z2470,Z2470⟩,Z3297⟩,⟨⟨(R u82 Z924 82),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R Z1812 u97 97),Z5966,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2771,Z7426,Z2771,Z2771⟩,Z3570⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3879,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5090,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u44 Z2226 44),Z6706,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z639 u5 5),Z4470,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1470,Z5431,Z1470,Z1470⟩,⟨Z2394,(R (R Z6899 u7 7) u71 71),Z2394,Z2394⟩,Z3197⟩,⟨⟨(R Z771 u71 71),(R (R Z4786 u8 8) u72 72),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u91 Z1596 91),Z5750,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2525 121),(R (R Z7122 u7 7) u71 71),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3316⟩,⟨⟨Z985,(R (R Z4884 u8 8) u72 72),Z985,Z985⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6070,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R Z2802 u102 102),Z7661,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3620⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),(R (R Z4006 u8 8) u72 72),(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5174 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2284 37),(R (R Z6737 u7 7) u71 71),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z673,(R Z4658 u56 56),Z673,Z673⟩,⟨Z1510,Z5478,Z1510,Z1510⟩,⟨Z2427,Z6973,Z2427,Z2427⟩,Z3234⟩,⟨⟨(R Z799 u8 8),(R (R Z4805 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1640,(R Z5792 u56 56),Z1640,Z1640⟩,⟨(R u52 Z2597 52),(R (R Z7158 u7 7) u71 71),(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3380⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z4910,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1986 101),(R (R Z6128 u7 7) u71 71),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2843,Z7788,Z2843,Z2843⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3763,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 Z1139 82),Z5011,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z2064,(R (R Z6162 u7 7) u71 71),Z2064,Z2064⟩,(R Z2908 u116 116)⟩,⟨⟨(R u91 Z541 91),(R Z4106 u56 56),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1388 91),Z5339,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2341,Z6790,Z2341,Z2341⟩,(R u121 Z3142 121)⟩,⟨⟨Z700,(R (R (R Z4747 u8 8) u56 56) u72 72),Z700,Z700⟩,⟨Z1538,Z5569,Z1538,Z1538⟩,⟨(R u44 Z2448 44),(R (R Z7056 u7 7) u71 71),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3274⟩,⟨⟨(R Z829 u72 72),(R (R (R Z4845 u8 8) u56 56) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102),Z5851,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102)⟩,⟨Z2700,Z7365,Z2700,Z2700⟩,Z3508⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3825,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1196 u85 85),Z5035,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2171 44),Z6470,(R u44 Z2171 44),(R u44 Z2171 44)⟩,(R u121 Z2941 121)⟩,⟨⟨Z596,Z4338,Z596,Z596⟩,⟨(R u91 Z1423 91),(R Z5404 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2374,Z6881,Z2374,Z2374⟩,Z3178⟩,⟨⟨Z725,(R (R Z4767 u8 8) u72 72),Z725,Z725⟩,⟨(R u27 Z1560 27),(R Z5703 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2477,(R (R Z7080 u7 7) u71 71),Z2477,Z2477⟩,Z3303⟩,⟨⟨(R u82 (R Z933 u66 66) 82),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u82 (R Z933 u66 66) 82),(R u82 (R Z933 u66 66) 82)⟩,⟨(R Z1817 u97 97),Z5998,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R Z2778 u38 38),Z7462,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3579⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),Z3883,(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,⟨Z1240,Z5131,Z1240,Z1240⟩,⟨(R u44 Z2233 44),Z6719,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z2978 121)⟩,⟨⟨Z648,Z4506,Z648,Z648⟩,⟨(R Z1495 u85 85),Z5447,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2401,Z6921,Z2401,Z2401⟩,Z3201⟩,⟨⟨(R Z775 u71 71),(R (R Z4792 u8 8) u72 72),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1606,(R Z5765 u36 36),Z1606,Z1606⟩,⟨Z2541,(R (R Z7127 u7 7) u71 71),Z2541,Z2541⟩,Z3341⟩,⟨⟨(R u52 Z1009 52),(R (R Z4888 u8 8) u72 72),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u101 Z1901 101),Z6100,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2806,Z7676,Z2806,Z2806⟩,Z3647⟩⟩,⟨⟨⟨(R u10 (R u1 Z408 1) 10),(R (R Z4022 u8 8) u72 72),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5183 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2291 37),(R (R Z6743 u7 7) u71 71),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u52 (R u44 Z3072 44) 52)⟩,⟨⟨(R u10 Z677 10),Z4670,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1515,Z5491,Z1515,Z1515⟩,⟨Z2432,Z6983,Z2432,Z2432⟩,Z3245⟩,⟨⟨(R Z803 u8 8),(R (R Z4811 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1646,Z5815,Z1646,Z1646⟩,⟨Z2632,(R (R Z7164 u7 7) u71 71),Z2632,Z2632⟩,Z3417⟩,⟨⟨(R u21 Z1098 21),Z4920,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 Z1998 101),(R (R Z6136 u7 7) u71 71),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2855,Z7803,Z2855,Z2855⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3799,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1148,(R (R Z5017 u36 36) u56 56),Z1148,Z1148⟩,⟨(R u121 Z2100 121),(R (R Z6168 u7 7) u71 71),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u91 Z554 91),Z4142,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1392 91),Z5366,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2350 u38 38),Z6826,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u121 Z3150 121)⟩,⟨⟨Z707,(R (R Z4753 u8 8) u72 72),Z707,Z707⟩,⟨Z1542,(R Z5604 u56 56),Z1542,Z1542⟩,⟨(R u44 Z2452 44),(R (R Z7062 u7 7) u71 71),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3283⟩,⟨⟨(R u82 Z910 82),(R (R Z4851 u8 8) u72 72),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R Z1786 u36 36),(R Z5869 u56 56),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7371,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3840,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1200 u71 71) u85 85),(R Z5043 u56 56),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨Z2207,Z6600,Z2207,Z2207⟩,(R u121 Z2945 121)⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4358,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1427 91),Z5420,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2380 u102 102),(R (R Z6886 u7 7) u71 71),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3184⟩,⟨⟨(R Z749 u7 7),(R (R Z4777 u8 8) u72 72),(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R u27 Z1571 27),(R Z5714 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2484 u108 108),(R (R Z7110 u7 7) u71 71),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3308⟩,⟨⟨(R u27 Z947 27),(R (R (R Z4872 u8 8) u56 56) u72 72),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u98 Z1857 98),(R (R Z6029 u7 7) u71 71),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2783,Z7477,Z2783,Z2783⟩,Z3599⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),(R (R Z3975 u8 8) u72 72),(R (R Z193 u66 66) u72 72),(R (R Z193 u66 66) u72 72)⟩,⟨Z1249,Z5141,Z1249,Z1249⟩,⟨(R u44 Z2242 44),Z6725,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u121 Z2982 121)⟩,⟨⟨Z660,Z4546,Z660,Z660⟩,⟨Z1500,(R Z5460 u56 56),Z1500,Z1500⟩,⟨Z2411,Z6934,Z2411,Z2411⟩,Z3205⟩,⟨⟨Z780,(R (R Z4796 u8 8) u72 72),Z780,Z780⟩,⟨Z1623,(R Z5772 u36 36),Z1623,Z1623⟩,⟨(R u82 Z2574 82),(R (R Z7142 u7 7) u71 71),(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3355⟩,⟨⟨Z1021,(R (R (R Z4894 u8 8) u56 56) u72 72),Z1021,Z1021⟩,⟨Z1958,(R (R Z6112 u7 7) u71 71),Z1958,Z1958⟩,⟨Z2833,Z7770,Z2833,Z2833⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z447 65),(R (R (R Z4035 u8 8) u56 56) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u82 Z1344 82),(R Z5189 u56 56),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u101 Z2304 101),Z6767,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R (R Z3102 u108 108) u116 116)⟩,⟨⟨Z681,Z4726,Z681,Z681⟩,⟨Z1521,(R Z5503 u56 56),Z1521,Z1521⟩,⟨(R u44 Z2436 44),Z7004,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3257⟩,⟨⟨Z809,(R (R Z4821 u8 8) u72 72),Z809,Z809⟩,⟨Z1652,Z5822,Z1652,Z1652⟩,⟨(R Z2641 u116 116),(R (R Z7171 u7 7) u71 71),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3445⟩,⟨⟨(R u21 Z1105 21),Z4952,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z6140 u7 7) u71 71),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2887,Z7811,Z2887,Z2887⟩,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3749,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 Z1132 82),Z4964,(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨Z2045,(R (R Z6150 u7 7) u71 71),Z2045,Z2045⟩,Z2895⟩,⟨⟨(R u10 Z480 10),Z4062,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u91 Z1380 91),Z5282,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2316 101),Z6776,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 Z3112 57)⟩,⟨⟨Z686,(R (R Z4737 u8 8) u72 72),Z686,Z686⟩,⟨Z1530,Z5508,Z1530,Z1530⟩,⟨(R u44 Z2441 44),Z7014,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3263⟩,⟨⟨Z819,(R (R Z4831 u8 8) u72 72),Z819,Z819⟩,⟨Z1657,(R Z5839 u56 56),Z1657,Z1657⟩,⟨(R u52 Z2649 52),Z7335,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3465⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3816,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z1157,Z5023,Z1157,Z1157⟩,⟨(R u44 (R u10 Z2130 10) 44),Z6292,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u44 (R u10 Z569 10) 44),Z4210,(R u44 (R u10 Z569 10) 44),(R u44 (R u10 Z569 10) 44)⟩,⟨(R u27 Z1397 27),(R Z5386 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2356,Z6857,Z2356,Z2356⟩,Z3167⟩,⟨⟨(R Z718 u74 74),(R (R (R Z4758 u8 8) u36 36) u72 72),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1549,(R Z5659 u56 56),Z1549,Z1549⟩,⟨Z2464,(R (R Z7070 u7 7) u71 71),Z2464,Z2464⟩,Z3293⟩,⟨⟨(R u82 Z918 82),(R (R Z4858 u8 8) u72 72),(R u82 Z918 82),(R u82 Z918 82)⟩,⟨Z1798,(R (R Z5958 u7 7) u71 71),Z1798,Z1798⟩,⟨(R u101 Z2740 101),Z7391,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3563⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,⟨Z1212,Z5083,Z1212,Z1212⟩,⟨(R Z2220 u108 108),Z6626,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u57 Z2952 57)⟩,⟨⟨Z621,Z4410,Z621,Z621⟩,⟨Z1447,(R Z5427 u56 56),Z1447,Z1447⟩,⟨Z2388,(R (R Z6895 u7 7) u71 71),Z2388,Z2388⟩,Z3194⟩,⟨⟨Z757,(R (R Z4783 u8 8) u72 72),Z757,Z757⟩,⟨(R u91 Z1590 91),Z5736,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2516 121),(R (R Z7117 u7 7) u71 71),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3313⟩,⟨⟨(R u91 Z977 91),(R (R Z4880 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1882 37),Z6056,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2794,Z7655,Z2794,Z2794⟩,Z3615⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z3994 u8 8) u72 72),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1254,(R Z5152 u36 36),Z1254,Z1254⟩,⟨Z2276,(R (R Z6732 u7 7) u71 71),Z2276,Z2276⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z670,Z4594,Z670,Z670⟩,⟨Z1506,(R (R Z5469 u36 36) u56 56),Z1506,Z1506⟩,⟨Z2418,Z6941,Z2418,Z2418⟩,Z3210⟩,⟨⟨Z789,(R (R Z4802 u8 8) u72 72),Z789,Z789⟩,⟨Z1629,(R Z5786 u36 36),Z1629,Z1629⟩,⟨(R u98 (R u82 Z2587 82) 98),(R (R Z7149 u7 7) u71 71),(R u98 (R u82 Z2587 82) 98),(R u98 (R u82 Z2587 82) 98)⟩,Z3375⟩,⟨⟨(R Z1040 u116 116),(R (R Z4901 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 Z1970 37),(R (R Z6125 u7 7) u71 71),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2840,Z7784,Z2840,Z2840⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3754,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1136,Z5005,Z1136,Z1136⟩,⟨(R (R Z2060 u72 72) u102 102),(R (R Z6159 u7 7) u71 71),(R (R Z2060 u72 72) u102 102),(R (R Z2060 u72 72) u102 102)⟩,Z2905⟩,⟨⟨(R u10 Z484 10),Z4086,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u91 Z1384 91),Z5333,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2325,Z6782,Z2325,Z2325⟩,(R u121 Z3136 121)⟩,⟨⟨(R u10 Z690 10),(R (R Z4742 u8 8) u72 72),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1535,(R Z5545 u36 36),Z1535,Z1535⟩,⟨Z2445,Z7026,Z2445,Z2445⟩,Z3268⟩,⟨⟨Z826,(R (R Z4840 u8 8) u72 72),Z826,Z826⟩,⟨(R u98 Z1752 98),(R Z5848 u56 56),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R (R u52 (R Z2668 u36 36) 52) u56 56),Z7347,(R (R u52 (R Z2668 u36 36) 52) u56 56),(R (R u52 (R Z2668 u36 36) 52) u56 56)⟩,Z3472⟩⟩,⟨⟨⟨Z88,Z3821,Z88,Z88⟩,⟨Z1181,Z5029,Z1181,Z1181⟩,⟨(R u98 Z2160 98),Z6460,(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z4250,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u27 Z1401 27),Z5394,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2367,Z6875,Z2367,Z2367⟩,Z3174⟩,⟨⟨(R Z722 u74 74),(R (R (R Z4764 u8 8) u56 56) u72 72),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u27 Z1554 27),(R Z5683 u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2471,(R (R Z7076 u7 7) u71 71),Z2471,Z2471⟩,Z3298⟩,⟨⟨(R u82 Z927 82),(R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R Z1813 u97 97),Z5968,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7438,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3572⟩⟩,⟨⟨⟨Z176,Z3880,Z176,Z176⟩,⟨Z1232,(R Z5092 u36 36),Z1232,Z1232⟩,⟨(R u44 Z2227 44),(R (R Z6713 u7 7) u71 71),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z2975 121)⟩,⟨⟨(R Z640 u5 5),Z4486,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1476,Z5432,Z1476,Z1476⟩,⟨Z2395,(R (R Z6900 u7 7) u71 71),Z2395,Z2395⟩,Z3198⟩,⟨⟨(R Z772 u71 71),(R (R Z4788 u8 8) u72 72),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u91 Z1597 91),(R Z5761 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2529 121),(R (R Z7123 u7 7) u71 71),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3319⟩,⟨⟨Z989,(R (R (R Z4885 u8 8) u56 56) u72 72),Z989,Z989⟩,⟨(R u101 Z1895 101),Z6072,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2803 u102 102),Z7662,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3642⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u102 102),(R (R (R Z4010 u8 8) u36 36) u72 72),(R (R (R Z295 u66 66) u72 72) u102 102),(R (R (R Z295 u66 66) u72 72) u102 102)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5175,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2285 37),(R (R Z6739 u7 7) u71 71),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z674,(R Z4659 u56 56),Z674,Z674⟩,⟨Z1511,(R Z5484 u56 56),Z1511,Z1511⟩,⟨Z2429,Z6974,Z2429,Z2429⟩,Z3239⟩,⟨⟨Z800,(R (R Z4806 u8 8) u72 72),Z800,Z800⟩,⟨Z1641,Z5793,Z1641,Z1641⟩,⟨(R u52 Z2600 52),(R (R Z7160 u7 7) u71 71),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3412⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R Z4911 u36 36),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1987 101),(R (R Z6133 u7 7) u71 71),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2849,Z7789,Z2849,Z2849⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3767,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u82 Z1140 82),(R Z5013 u36 36),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u57 Z2076 57),(R (R Z6163 u7 7) u71 71),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R Z2910 u116 116)⟩,⟨⟨(R u91 Z544 91),Z4110,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1389 91),(R Z5348 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2342,Z6791,Z2342,Z2342⟩,(R u121 Z3143 121)⟩,⟨⟨Z701,(R (R Z4748 u8 8) u72 72),Z701,Z701⟩,⟨Z1539,Z5587,Z1539,Z1539⟩,⟨Z2449,(R (R Z7057 u7 7) u71 71),Z2449,Z2449⟩,Z3276⟩,⟨⟨Z830,(R (R Z4846 u8 8) u72 72),Z830,Z830⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),(R Z5853 u56 56),(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,⟨(R u37 Z2703 37),Z7367,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3833,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1197 u71 71) u85 85),(R Z5038 u56 56),(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u44 Z2172 44),Z6482,(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u121 Z2942 121)⟩,⟨⟨Z608,Z4342,Z608,Z608⟩,⟨(R u91 Z1424 91),(R Z5408 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2376 u102 102),Z6882,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3180⟩,⟨⟨Z727,(R (R Z4773 u8 8) u72 72),Z727,Z727⟩,⟨(R u27 Z1564 27),Z5705,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2481,(R (R Z7081 u7 7) u71 71),Z2481,Z2481⟩,Z3305⟩,⟨⟨(R u82 (R Z934 u66 66) 82),(R (R Z4868 u8 8) u72 72),(R u82 (R Z934 u66 66) 82),(R u82 (R Z934 u66 66) 82)⟩,⟨(R u98 Z1845 98),Z6000,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7467,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3589⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),Z3888,(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,⟨Z1242,Z5135,Z1242,Z1242⟩,⟨(R u44 Z2235 44),Z6720,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u121 Z2979 121)⟩,⟨⟨Z651,Z4526,Z651,Z651⟩,⟨Z1496,(R Z5450 u56 56),Z1496,Z1496⟩,⟨Z2403,Z6924,Z2403,Z2403⟩,Z3202⟩,⟨⟨(R Z776 u71 71),(R (R Z4793 u8 8) u72 72),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1620,(R Z5769 u36 36),Z1620,Z1620⟩,⟨(R u52 Z2542 52),(R (R Z7137 u7 7) u71 71),(R u52 Z2542 52),(R u52 Z2542 52)⟩,Z3351⟩,⟨⟨(R Z1010 u18 18),(R (R Z4889 u8 8) u72 72),(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R u101 Z1902 101),(R (R Z6106 u7 7) u71 71),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2827 u56 56),Z7677,(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3649⟩⟩,⟨⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z4026 u8 8) u72 72),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1307,Z5184,Z1307,Z1307⟩,⟨(R u37 Z2294 37),(R (R Z6745 u7 7) u71 71),(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R (R Z3099 u108 108) u116 116)⟩,⟨⟨(R u10 Z678 10),(R Z4710 u56 56),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1516,Z5492,Z1516,Z1516⟩,⟨Z2433,Z6986,Z2433,Z2433⟩,Z3246⟩,⟨⟨Z804,(R (R Z4812 u8 8) u72 72),Z804,Z804⟩,⟨Z1647,Z5817,Z1647,Z1647⟩,⟨Z2633,(R (R Z7165 u7 7) u71 71),Z2633,Z2633⟩,Z3420⟩,⟨⟨(R u21 Z1099 21),Z4934,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z2011,(R (R Z6137 u7 7) u71 71),Z2011,Z2011⟩,⟨Z2856,Z7805,Z2856,Z2856⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3810,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1149 21),(R Z5018 u36 36),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u121 Z2102 121),Z6246,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u91 Z557 91),Z4146,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1393 91),(R Z5369 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2351 u38 38),Z6830,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3155⟩,⟨⟨Z711,(R (R Z4754 u8 8) u72 72),Z711,Z711⟩,⟨Z1545,Z5606,Z1545,Z1545⟩,⟨(R u44 Z2453 44),(R (R Z7063 u7 7) u71 71),(R u44 Z2453 44),(R u44 Z2453 44)⟩,(R Z3289 u56 56)⟩,⟨⟨(R u82 Z911 82),(R (R Z4852 u8 8) u72 72),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R Z1787 u36 36),(R Z5870 u56 56),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u101 Z2729 101),Z7376,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3841,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1201,(R Z5047 u56 56),Z1201,Z1201⟩,⟨Z2209,Z6610,Z2209,Z2209⟩,Z2946⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4370,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1428 91),(R Z5421 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2381 u102 102),(R (R Z6889 u7 7) u71 71),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3186⟩,⟨⟨(R Z750 u7 7),(R (R Z4778 u8 8) u72 72),(R Z750 u7 7),(R Z750 u7 7)⟩,⟨(R u91 Z1580 91),Z5725,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2486 u108 108),(R (R Z7112 u7 7) u71 71),(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3309⟩,⟨⟨(R u91 Z964 91),(R (R Z4873 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R Z1869 u108 108) u116 116),(R (R Z6030 u7 7) u71 71),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2786,Z7637,Z2786,Z2786⟩,Z3602⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z3978 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1250 u72 72),(R Z5144 u56 56),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6726,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,Z2998⟩,⟨⟨Z665,Z4550,Z665,Z665⟩,⟨Z1501,Z5461,Z1501,Z1501⟩,⟨Z2412,Z6935,Z2412,Z2412⟩,Z3206⟩,⟨⟨Z781,(R (R Z4797 u8 8) u72 72),Z781,Z781⟩,⟨Z1625,(R Z5773 u36 36),Z1625,Z1625⟩,⟨(R u98 (R u82 Z2577 82) 98),(R (R Z7143 u7 7) u71 71),(R u98 (R u82 Z2577 82) 98),(R u98 (R u82 Z2577 82) 98)⟩,Z3357⟩,⟨⟨(R u82 Z1026 82),(R (R Z4895 u8 8) u72 72),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u37 Z1959 37),(R (R Z6121 u7 7) u71 71),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2834,Z7771,Z2834,Z2834⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z450 65),(R (R Z4038 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1356 u74 74),Z5191,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u101 Z2307 101),Z6768,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R (R Z3103 u108 108) u116 116)⟩,⟨⟨(R u10 Z682 10),Z4730,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1524,(R Z5504 u56 56),Z1524,Z1524⟩,⟨Z2437,Z7006,Z2437,Z2437⟩,Z3258⟩,⟨⟨Z810,(R (R (R Z4822 u8 8) u56 56) u72 72),Z810,Z810⟩,⟨Z1653,(R Z5824 u56 56),Z1653,Z1653⟩,⟨(R Z2642 u116 116),(R (R Z7172 u7 7) u71 71),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3446⟩,⟨⟨Z1109,Z4957,Z1109,Z1109⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z6145 u7 7) u71 71),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2888,Z7817,Z2888,Z2888⟩,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3750,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 Z1133 82),Z4978,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z2054,(R (R Z6152 u7 7) u71 71),Z2054,Z2054⟩,Z2899⟩,⟨⟨(R u10 Z481 10),Z4074,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u91 Z1381 91),Z5292,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2317 101),Z6777,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u57 Z3117 57)⟩,⟨⟨Z687,(R (R Z4739 u8 8) u72 72),Z687,Z687⟩,⟨Z1532,Z5535,Z1532,Z1532⟩,⟨(R u44 Z2442 44),Z7015,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3264⟩,⟨⟨Z822,(R (R (R Z4834 u8 8) u56 56) u72 72),Z822,Z822⟩,⟨Z1658,(R Z5843 u56 56),Z1658,Z1658⟩,⟨(R u52 Z2651 52),Z7337,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3817,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1161 21),Z5024,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u44 (R u10 Z2133 10) 44),Z6305,(R u44 (R u10 Z2133 10) 44),(R u44 (R u10 Z2133 10) 44)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u44 Z574 44),Z4226,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u27 Z1398 27),Z5387,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2358,Z6862,Z2358,Z2358⟩,Z3170⟩,⟨⟨(R Z719 u74 74),(R (R Z4759 u8 8) u72 72),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1550,Z5661,Z1550,Z1550⟩,⟨Z2465,(R (R Z7071 u7 7) u71 71),Z2465,Z2465⟩,Z3294⟩,⟨⟨(R u82 Z920 82),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1799,(R (R Z5959 u7 7) u71 71),Z1799,Z1799⟩,⟨(R Z2748 u85 85),Z7396,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3564⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3873,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5084 u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2221 u108 108),Z6670,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u57 Z2953 57)⟩,⟨⟨Z628,Z4414,Z628,Z628⟩,⟨(R u21 Z1455 21),Z5428,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2389,(R (R Z6896 u7 7) u71 71),Z2389,Z2389⟩,Z3195⟩,⟨⟨Z760,(R (R Z4784 u8 8) u72 72),Z760,Z760⟩,⟨(R u91 Z1591 91),(R Z5747 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2519 121),(R (R Z7119 u7 7) u71 71),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3314⟩,⟨⟨(R u91 Z980 91),(R (R Z4882 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1883 37),Z6058,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2797,Z7657,Z2797,Z2797⟩,Z3618⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z3998 u8 8) u72 72),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5154 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2278 37),(R (R Z6733 u7 7) u71 71),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z671,(R Z4606 u56 56),Z671,Z671⟩,⟨Z1507,Z5474,Z1507,Z1507⟩,⟨Z2420,Z6943,Z2420,Z2420⟩,Z3211⟩,⟨⟨Z796,(R (R (R Z4803 u8 8) u36 36) u72 72),Z796,Z796⟩,⟨Z1631,Z5789,Z1631,Z1631⟩,⟨Z2594,(R (R Z7150 u7 7) u71 71),Z2594,Z2594⟩,Z3376⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R (R Z4902 u8 8) u72 72),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1972 37),(R (R Z6126 u7 7) u71 71),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2841,Z7785,Z2841,Z2841⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3756,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1137,(R Z5008 u56 56),Z1137,Z1137⟩,⟨(R (R Z2061 u72 72) u102 102),(R (R Z6160 u7 7) u71 71),(R (R Z2061 u72 72) u102 102),(R (R Z2061 u72 72) u102 102)⟩,(R Z2906 u116 116)⟩,⟨⟨(R u10 Z485 10),Z4094,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u91 Z1385 91),Z5337,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2329,Z6785,Z2329,Z2329⟩,(R u121 Z3137 121)⟩,⟨⟨Z691,(R (R Z4743 u8 8) u72 72),Z691,Z691⟩,⟨Z1536,(R Z5546 u36 36),Z1536,Z1536⟩,⟨(R u44 Z2446 44),Z7035,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3270⟩,⟨⟨(R Z827 u72 72),(R (R Z4842 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),(R Z5849 u56 56),(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R (R u52 (R Z2670 u36 36) 52) u56 56),Z7351,(R (R u52 (R Z2670 u36 36) 52) u56 56),(R (R u52 (R Z2670 u36 36) 52) u56 56)⟩,Z3473⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3823,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1183,(R Z5032 u56 56),Z1183,Z1183⟩,⟨(R (R Z2166 u74 74) u108 108),Z6462,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u44 Z583 44),Z4314,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1421 91),(R Z5399 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2368,Z6876,Z2368,Z2368⟩,Z3175⟩,⟨⟨(R Z723 u74 74),(R (R Z4765 u8 8) u72 72),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u27 Z1558 27),(R Z5689 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2475,(R (R Z7077 u7 7) u71 71),Z2475,Z2475⟩,Z3299⟩,⟨⟨(R u82 (R Z930 u66 66) 82),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u82 (R Z930 u66 66) 82),(R u82 (R Z930 u66 66) 82)⟩,⟨(R Z1814 u97 97),Z5982,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7453,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3574⟩⟩,⟨⟨⟨Z177,Z3881,Z177,Z177⟩,⟨Z1236,Z5095,Z1236,Z1236⟩,⟨(R u44 Z2229 44),Z6715,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z642 u5 5),(R Z4498 u56 56),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1483,Z5441,Z1483,Z1483⟩,⟨Z2398,Z6917,Z2398,Z2398⟩,Z3199⟩,⟨⟨Z773,(R (R Z4790 u8 8) u72 72),Z773,Z773⟩,⟨(R u91 Z1598 91),(R Z5763 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2532 121),(R (R Z7125 u7 7) u71 71),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3326⟩,⟨⟨(R u52 Z1007 52),(R (R Z4886 u8 8) u72 72),(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R u101 Z1896 101),Z6084,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2804 u102 102),Z7664,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3644⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u72 72) u102 102),(R (R Z4014 u8 8) u72 72),(R (R (R Z296 u66 66) u72 72) u102 102),(R (R (R Z296 u66 66) u72 72) u102 102)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5178,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2287 37),(R (R Z6740 u7 7) u71 71),(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u52 (R u44 Z3066 44) 52)⟩,⟨⟨Z675,Z4662,Z675,Z675⟩,⟨Z1512,Z5485,Z1512,Z1512⟩,⟨Z2430,Z6976,Z2430,Z2430⟩,Z3240⟩,⟨⟨(R Z801 u8 8),(R (R (R Z4809 u8 8) u56 56) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1642,(R Z5798 u56 56),Z1642,Z1642⟩,⟨(R u52 Z2601 52),(R (R Z7161 u7 7) u71 71),(R u52 Z2601 52),(R u52 Z2601 52)⟩,Z3413⟩,⟨⟨Z1095,Z4914,Z1095,Z1095⟩,⟨(R u101 Z1995 101),(R (R Z6134 u7 7) u71 71),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2853,Z7790,Z2853,Z2853⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3794,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1141,(R Z5014 u36 36),Z1141,Z1141⟩,⟨(R u121 Z2093 121),(R (R Z6164 u7 7) u71 71),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R Z2911 u116 116)⟩,⟨⟨(R u91 Z546 91),Z4114,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1390 91),Z5354,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2345,Z6821,Z2345,Z2345⟩,(R u121 Z3144 121)⟩,⟨⟨Z705,(R (R Z4750 u8 8) u72 72),Z705,Z705⟩,⟨Z1540,(R Z5594 u56 56),Z1540,Z1540⟩,⟨Z2450,(R (R Z7059 u7 7) u71 71),Z2450,Z2450⟩,Z3277⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R (R Z4847 u8 8) u72 72),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102),(R Z5857 u56 56),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7368,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3835,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1198 u71 71) u85 85),Z5039,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u44 Z2175 44),Z6570,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2943 121)⟩,⟨⟨(R Z612 u74 74),(R Z4354 u56 56),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u91 Z1425 91),(R Z5412 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2377 u102 102),Z6883,(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3181⟩,⟨⟨Z728,(R (R Z4775 u8 8) u72 72),Z728,Z728⟩,⟨(R u27 Z1565 27),(R Z5709 u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2482 u108 108),(R (R Z7107 u7 7) u71 71),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3306⟩,⟨⟨(R u82 (R Z935 u66 66) 82),(R (R Z4869 u8 8) u72 72),(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨(R u98 Z1848 98),Z6006,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2780,Z7474,Z2780,Z2780⟩,Z3591⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z3891,(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,⟨Z1245,Z5137,Z1245,Z1245⟩,⟨(R u44 Z2236 44),Z6722,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u121 Z2980 121)⟩,⟨⟨Z654,(R Z4538 u56 56),Z654,Z654⟩,⟨(R Z1498 u85 85),Z5452,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2404,Z6926,Z2404,Z2404⟩,Z3203⟩,⟨⟨Z777,(R (R Z4794 u8 8) u72 72),Z777,Z777⟩,⟨Z1621,(R (R Z5770 u36 36) u56 56),Z1621,Z1621⟩,⟨(R u52 Z2552 52),(R (R Z7139 u7 7) u71 71),(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3352⟩,⟨⟨(R u82 Z1016 82),(R (R (R Z4890 u8 8) u56 56) u72 72),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u101 Z1903 101),(R (R Z6108 u7 7) u71 71),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2829 u56 56),Z7679,(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3651⟩⟩,⟨⟨⟨(R u10 (R u1 Z415 1) 10),(R (R Z4030 u8 8) u72 72),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u10 Z1319 10),(R Z5187 u56 56),(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R u37 Z2296 37),(R (R Z6746 u7 7) u71 71),(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R Z3100 u116 116)⟩,⟨⟨Z679,(R Z4714 u56 56),Z679,Z679⟩,⟨Z1518,Z5493,Z1518,Z1518⟩,⟨Z2434,Z7001,Z2434,Z2434⟩,Z3247⟩,⟨⟨Z806,(R (R (R Z4816 u8 8) u36 36) u72 72),Z806,Z806⟩,⟨Z1648,(R Z5819 u56 56),Z1648,Z1648⟩,⟨Z2636,(R (R Z7166 u7 7) u71 71),Z2636,Z2636⟩,Z3441⟩,⟨⟨(R u21 Z1103 21),(R Z4942 u36 36),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R Z6138 u7 7) u71 71),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2857,Z7807,Z2857,Z2857⟩,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3811,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 Z1150 21),(R Z5020 u36 36),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u121 Z2106 121),Z6248,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u91 Z558 91),(R Z4150 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1394,(R (R Z5378 u36 36) u56 56),Z1394,Z1394⟩,⟨(R Z2353 u38 38),Z6833,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3158⟩,⟨⟨Z712,(R (R Z4755 u8 8) u72 72),Z712,Z712⟩,⟨Z1546,(R Z5628 u56 56),Z1546,Z1546⟩,⟨(R u44 Z2454 44),(R (R Z7065 u7 7) u71 71),(R u44 Z2454 44),(R u44 Z2454 44)⟩,(R Z3290 u56 56)⟩,⟨⟨(R u82 Z913 82),(R (R (R Z4855 u8 8) u56 56) u72 72),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R Z1788 u36 36),(R (R Z5883 u7 7) u71 71),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u101 Z2732 101),Z7385,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3854,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1202,(R Z5051 u56 56),Z1202,Z1202⟩,⟨Z2214,Z6612,Z2214,Z2214⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z616 u108 108),Z4374,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1429 91),Z5423,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2382,(R (R Z6890 u7 7) u71 71),Z2382,Z2382⟩,Z3187⟩,⟨⟨Z751,(R (R (R Z4780 u8 8) u56 56) u72 72),Z751,Z751⟩,⟨(R u91 Z1584 91),(R Z5728 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2487 u108 108),(R (R Z7113 u7 7) u71 71),(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3310⟩,⟨⟨(R u91 Z967 91),(R (R Z4874 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1878 37),(R (R Z6031 u7 7) u71 71),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2788,Z7640,Z2788,Z2788⟩,Z3603⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z3982 u8 8) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1251 u72 72),Z5146,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6728,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z666,(R Z4562 u36 36),Z666,Z666⟩,⟨Z1502,Z5462,Z1502,Z1502⟩,⟨Z2414,Z6937,Z2414,Z2414⟩,Z3207⟩,⟨⟨Z783,(R (R Z4799 u8 8) u72 72),Z783,Z783⟩,⟨Z1626,(R (R Z5775 u36 36) u56 56),Z1626,Z1626⟩,⟨(R u98 Z2584 98),(R (R Z7144 u7 7) u71 71),(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3359⟩,⟨⟨(R u82 Z1027 82),(R (R (R Z4898 u8 8) u56 56) u72 72),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u37 Z1960 37),(R (R Z6122 u7 7) u71 71),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2836,Z7774,Z2836,Z2836⟩,Z3666⟩⟩,⟨⟨⟨(R Z455 u74 74),(R (R Z4042 u8 8) u72 72),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u27 Z1377 27),Z5199,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2310 101),Z6770,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3105⟩,⟨⟨(R u10 Z683 10),(R (R Z4733 u8 8) u72 72),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1526,(R Z5505 u56 56),Z1526,Z1526⟩,⟨Z2438,Z7008,Z2438,Z2438⟩,Z3259⟩,⟨⟨Z813,(R (R Z4823 u8 8) u72 72),Z813,Z813⟩,⟨Z1654,(R Z5828 u56 56),Z1654,Z1654⟩,⟨(R Z2644 u116 116),Z7296,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3447⟩,⟨⟨Z1110,Z4959,Z1110,Z1110⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R Z6146 u7 7) u71 71),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨Z2889,Z7834,Z2889,Z2889⟩,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3752,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u82 Z1134 82),(R Z4987 u56 56),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R Z2058 u102 102),(R (R Z6157 u7 7) u71 71),(R Z2058 u102 102),(R Z2058 u102 102)⟩,Z2900⟩,⟨⟨(R u10 Z482 10),Z4078,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u91 Z1382 91),(R Z5323 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2320 101),Z6778,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u10 Z688 10),(R (R Z4740 u8 8) u72 72),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1533,(R Z5538 u56 56),Z1533,Z1533⟩,⟨Z2443,Z7022,Z2443,Z2443⟩,Z3265⟩,⟨⟨(R Z824 u72 72),(R (R Z4836 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5844,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2656 52),Z7338,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3470⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3818,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u21 Z1163 21),(R Z5025 u56 56),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u10 Z2136 10),Z6307,(R u10 Z2136 10),(R u10 Z2136 10)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u10 Z576 10),Z4242,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u27 Z1399 27),Z5390,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2361,Z6871,Z2361,Z2361⟩,Z3172⟩,⟨⟨(R Z720 u74 74),(R (R Z4761 u8 8) u72 72),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1551,Z5674,Z1551,Z1551⟩,⟨Z2469,(R (R Z7073 u7 7) u71 71),Z2469,Z2469⟩,Z3296⟩,⟨⟨(R u82 Z922 82),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1801,(R (R Z5960 u7 7) u71 71),Z1801,Z1801⟩,⟨Z2753,Z7397,Z2753,Z2753⟩,Z3566⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3875,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5085,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u44 Z2224 44),Z6688,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z2973 121)⟩,⟨⟨Z634,Z4426,Z634,Z634⟩,⟨(R u21 Z1456 21),Z5429,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2392,(R (R Z6898 u7 7) u71 71),Z2392,Z2392⟩,Z3196⟩,⟨⟨Z766,(R (R Z4785 u8 8) u72 72),Z766,Z766⟩,⟨(R u91 Z1592 91),(R Z5748 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2523 121),(R (R Z7120 u7 7) u71 71),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3315⟩,⟨⟨(R u91 Z982 91),(R (R Z4883 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1885 37),Z6068,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2800 u102 102),Z7658,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3619⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z4002 u8 8) u72 72),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5161 u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2281 37),(R (R Z6736 u7 7) u71 71),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u10 Z672 10),Z4610,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1509,(R Z5477 u56 56),Z1509,Z1509⟩,⟨Z2424,Z6945,Z2424,Z2424⟩,Z3219⟩,⟨⟨(R Z798 u8 8),(R (R Z4804 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1635,Z5790,Z1635,Z1635⟩,⟨(R u52 Z2595 52),(R (R Z7151 u7 7) u71 71),(R u52 Z2595 52),(R u52 Z2595 52)⟩,Z3378⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R (R Z4903 u8 8) u72 72),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1985 101),(R (R Z6127 u7 7) u71 71),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2842,Z7786,Z2842,Z2842⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3757,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 Z1138 82),Z5009,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R (R Z2063 u72 72) u102 102),(R (R Z6161 u7 7) u71 71),(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,(R Z2907 u116 116)⟩,⟨⟨(R u27 Z532 27),Z4102,(R u27 Z532 27),(R u27 Z532 27)⟩,⟨(R u91 Z1387 91),Z5338,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2335,Z6788,Z2335,Z2335⟩,(R u121 Z3138 121)⟩,⟨⟨Z699,(R (R Z4744 u8 8) u72 72),Z699,Z699⟩,⟨Z1537,(R Z5548 u36 36),Z1537,Z1537⟩,⟨(R u44 Z2447 44),(R (R Z7053 u7 7) u71 71),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3271⟩,⟨⟨(R Z828 u72 72),(R (R Z4843 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102),Z5850,(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102)⟩,⟨(R (R u52 (R Z2673 u36 36) 52) u56 56),Z7362,(R (R u52 (R Z2673 u36 36) 52) u56 56),(R (R u52 (R Z2673 u36 36) 52) u56 56)⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3824,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1195 u71 71) u85 85),Z5033,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨Z2170,Z6464,Z2170,Z2170⟩,(R u121 Z2940 121)⟩,⟨⟨(R u44 Z584 44),Z4322,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u91 Z1422 91),Z5400,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2371,Z6877,Z2371,Z2371⟩,Z3176⟩,⟨⟨Z724,(R (R Z4766 u8 8) u72 72),Z724,Z724⟩,⟨(R u27 Z1559 27),Z5690,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2476,(R (R Z7079 u7 7) u71 71),Z2476,Z2476⟩,Z3302⟩,⟨⟨(R u82 (R Z932 u66 66) 82),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u82 (R Z932 u66 66) 82),(R u82 (R Z932 u66 66) 82)⟩,⟨(R Z1815 u97 97),Z5986,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7459,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3575⟩⟩,⟨⟨⟨Z187,Z3882,Z187,Z187⟩,⟨Z1238,(R Z5111 u56 56),Z1238,Z1238⟩,⟨(R u44 Z2230 44),Z6716,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z643 u5 5),Z4502,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R Z1494 u85 85),Z5443,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2399,Z6920,Z2399,Z2399⟩,Z3200⟩,⟨⟨(R Z774 u71 71),(R (R Z4791 u8 8) u72 72),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1603,(R (R Z5764 u36 36) u56 56),Z1603,Z1603⟩,⟨(R Z2537 u97 97),(R (R Z7126 u7 7) u71 71),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3339⟩,⟨⟨(R u52 Z1008 52),(R (R Z4887 u8 8) u72 72),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u101 Z1897 101),Z6090,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2805 u102 102),Z7673,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3645⟩⟩,⟨⟨⟨Z406,(R (R Z4018 u8 8) u72 72),Z406,Z406⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5180,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2290 37),(R (R Z6742 u7 7) u71 71),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u52 (R u44 Z3069 44) 52)⟩,⟨⟨(R u10 Z676 10),Z4666,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1513,(R Z5490 u56 56),Z1513,Z1513⟩,⟨Z2431,Z6979,Z2431,Z2431⟩,Z3241⟩,⟨⟨(R Z802 u8 8),(R (R Z4810 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1644,Z5799,Z1644,Z1644⟩,⟨(R u52 Z2604 52),(R (R Z7162 u7 7) u71 71),(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3415⟩,⟨⟨(R u21 Z1097 21),(R Z4917 u56 56),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u101 Z1996 101),(R (R Z6135 u7 7) u71 71),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2854,Z7796,Z2854,Z2854⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3795,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1145 u85 85),(R Z5016 u36 36),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u121 Z2096 121),(R (R Z6166 u7 7) u71 71),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z2915 57)⟩,⟨⟨(R u91 Z548 91),Z4130,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1391 91),(R Z5359 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2348,Z6823,Z2348,Z2348⟩,(R u121 Z3149 121)⟩,⟨⟨Z706,(R (R Z4752 u8 8) u72 72),Z706,Z706⟩,⟨Z1541,Z5596,Z1541,Z1541⟩,⟨Z2451,(R (R Z7060 u7 7) u71 71),Z2451,Z2451⟩,Z3280⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1765,(R Z5863 u56 56),Z1765,Z1765⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7369,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3837,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1199 u71 71),Z5041,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u44 Z2177 44),Z6572,(R u44 Z2177 44),(R u44 Z2177 44)⟩,(R u121 Z2944 121)⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z4355 u56 56),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u91 Z1426 91),(R Z5413 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2379 u102 102),(R (R Z6885 u7 7) u71 71),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3182⟩,⟨⟨Z734,(R (R Z4776 u8 8) u72 72),Z734,Z734⟩,⟨(R u27 Z1566 27),(R Z5710 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2483 u108 108),(R (R Z7109 u7 7) u71 71),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3307⟩,⟨⟨(R u27 Z941 27),(R (R Z4870 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1851,Z6026,Z1851,Z1851⟩,⟨Z2781,Z7476,Z2781,Z2781⟩,Z3596⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z3974 u8 8) u72 72),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R Z1248 u72 72),Z5140,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u44 Z2239 44),Z6723,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 Z2981 121)⟩,⟨⟨Z657,Z4542,Z657,Z657⟩,⟨(R Z1499 u85 85),Z5457,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2406,Z6931,Z2406,Z2406⟩,Z3204⟩,⟨⟨Z778,(R (R (R Z4795 u8 8) u56 56) u72 72),Z778,Z778⟩,⟨Z1622,(R Z5771 u36 36),Z1622,Z1622⟩,⟨(R u98 Z2573 98),(R (R Z7140 u7 7) u71 71),(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3353⟩,⟨⟨(R u82 Z1018 82),(R (R Z4891 u8 8) u72 72),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R Z6110 u7 7) u71 71),(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨(R Z2830 u56 56),Z7699,(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z443 65),(R (R (R Z4034 u8 8) u56 56) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1329 u18 18),(R Z5188 u56 56),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2299,(R (R Z6747 u7 7) u71 71),Z2299,Z2299⟩,(R Z3101 u108 108)⟩,⟨⟨Z680,Z4722,Z680,Z680⟩,⟨Z1520,(R Z5499 u56 56),Z1520,Z1520⟩,⟨Z2435,Z7003,Z2435,Z2435⟩,Z3251⟩,⟨⟨Z807,(R (R Z4820 u8 8) u72 72),Z807,Z807⟩,⟨Z1651,Z5820,Z1651,Z1651⟩,⟨Z2639,(R (R Z7170 u7 7) u71 71),Z2639,Z2639⟩,Z3443⟩,⟨⟨(R u21 Z1104 21),(R Z4948 u56 56),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z6139 u7 7) u71 71),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2858,Z7810,Z2858,Z2858⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3813,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 Z1152 21),Z5021,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R Z2112 u97 97),Z6250,(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 Z2932 121)⟩,⟨⟨Z560,Z4178,Z560,Z560⟩,⟨(R u27 Z1395 27),Z5382,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2354 u38 38),Z6837,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3161⟩,⟨⟨Z713,(R (R Z4756 u8 8) u72 72),Z713,Z713⟩,⟨Z1547,(R Z5648 u56 56),Z1547,Z1547⟩,⟨Z2455,(R (R Z7066 u7 7) u71 71),Z2455,Z2455⟩,Z3291⟩,⟨⟨(R u82 Z914 82),(R (R Z4856 u8 8) u72 72),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1791,Z5956,Z1791,Z1791⟩,⟨(R u101 Z2734 101),Z7387,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1203,(R Z5078 u36 36),Z1203,Z1203⟩,⟨(R Z2217 u108 108),Z6622,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u57 Z2950 57)⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4378,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u91 Z1430 91),Z5424,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2383,(R (R Z6892 u7 7) u71 71),Z2383,Z2383⟩,Z3192⟩,⟨⟨Z753,(R (R Z4781 u8 8) u72 72),Z753,Z753⟩,⟨(R u91 Z1585 91),(R Z5734 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u57 Z2497 57),(R (R Z7115 u7 7) u71 71),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3311⟩,⟨⟨(R u91 Z970 91),(R (R Z4876 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1879 37),(R (R Z6032 u7 7) u71 71),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2790,Z7652,Z2790,Z2790⟩,Z3613⟩⟩,⟨⟨⟨Z247,(R (R Z3986 u8 8) u72 72),Z247,Z247⟩,⟨(R Z1252 u72 72),(R Z5149 u36 36),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6729,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z668,(R (R Z4574 u36 36) u56 56),Z668,Z668⟩,⟨Z1504,Z5463,Z1504,Z1504⟩,⟨Z2415,Z6938,Z2415,Z2415⟩,Z3208⟩,⟨⟨Z784,(R (R Z4800 u8 8) u72 72),Z784,Z784⟩,⟨Z1627,(R Z5780 u36 36),Z1627,Z1627⟩,⟨(R u82 Z2585 82),(R (R Z7146 u7 7) u71 71),(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3372⟩,⟨⟨(R u82 Z1029 82),(R (R (R Z4899 u8 8) u56 56) u72 72),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u37 Z1961 37),(R (R Z6123 u7 7) u71 71),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2837,Z7775,Z2837,Z2837⟩,Z3668⟩⟩,⟨⟨⟨(R u10 Z472 10),(R (R Z4046 u8 8) u72 72),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u91 Z1378 91),Z5201,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2311 101),Z6771,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u10 Z684 10),(R (R Z4734 u8 8) u72 72),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1527,Z5506,Z1527,Z1527⟩,⟨Z2439,Z7010,Z2439,Z2439⟩,Z3260⟩,⟨⟨Z815,(R (R Z4826 u8 8) u72 72),Z815,Z815⟩,⟨Z1655,(R Z5832 u56 56),Z1655,Z1655⟩,⟨(R Z2645 u116 116),Z7301,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3449⟩,⟨⟨Z1111,(R Z4962 u56 56),Z1111,Z1111⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z6147 u7 7) u71 71),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2893,Z7836,Z2893,Z2893⟩,Z3746⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31402 ok31402)
