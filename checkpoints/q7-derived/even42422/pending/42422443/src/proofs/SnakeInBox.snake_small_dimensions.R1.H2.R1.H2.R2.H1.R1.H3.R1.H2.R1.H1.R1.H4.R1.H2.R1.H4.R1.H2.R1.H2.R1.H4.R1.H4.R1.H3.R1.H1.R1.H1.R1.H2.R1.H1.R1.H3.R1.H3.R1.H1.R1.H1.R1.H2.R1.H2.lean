import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s31185 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408175) (lf 57349) (lf 57349)) (node (lf 10994736881380318601226) (lf 1144024266716463128) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 14966972615) (lf 16577822828) (lf 14966972615) (lf 14966972615)) (node (lf 140203907735727) (lf 7231970443788607258660) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 106507) (lf 3244381) (lf 106507) (lf 106507)) (node (lf 12953460905) (lf 1144037461929738280) (lf 12953460905) (lf 12953460905)) (node (lf 14430036119) (lf 9395896332) (lf 14430036119) (lf 14430036119)) (node (lf 7852564533) (lf 14898937898) (lf 7852564533) (lf 7852564533))) (node (node (lf 5838725143) (lf 107212988186654) (lf 5838725143) (lf 5838725143)) (node (lf 12953526425) (lf 9396215820) (lf 12953526425) (lf 12953526425)) (node (lf 139103053717661) (lf 693635711844433940) (lf 139103053717661) (lf 139103053717661)) (node (lf 139105067180253) (lf 9445624786226239815748) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 122608365592731) (lf 1035935129564659776) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819226783) (lf 1112497971423395888) (lf 12819226783) (lf 12819226783)) (node (lf 61029808365639) (lf 738675004102967322) (lf 61029808365639) (lf 61029808365639)) (lf 9482770506747171569856))) (node (node (node (lf 1597573) (lf 3522871) (lf 1597573) (lf 1597573)) (node (lf 1062952877964951692) (lf 1116985077034582056) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 6107586579) (lf 7305604284502109274124) (lf 6107586579) (lf 6107586579)) (node (lf 70926084186193) (lf 8707755005684329529380) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1215988393071165446) (lf 3457383) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 93091568025198314593337380) (lf 1008922877649125440) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16711852233) (lf 8707529813608332689422) (lf 16711852233) (lf 16711852233)) (node (lf 974935) (lf 8191237171017337569328) (lf 974935) (lf 974935))) (node (node (lf 101165338640532) (lf 131954482839664) (lf 101165338640532) (lf 101165338640532)) (node (lf 138001394393243) (lf 846775146168942612) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202699612319) (lf 891794094777778196) (lf 140202699612319) (lf 140202699612319)) (node (lf 9335178535360133824700) (lf 990900775847329862) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 87650737709102135901454371) (lf 139651399532611) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 869299194305118384) (lf 999902483382517820) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7449960547) (lf 792718202181648410) (lf 7449960547) (lf 7449960547)) (lf 3260681))) (node (node (node (lf 1409392645) (lf 3227973) (lf 1409392645) (lf 1409392645)) (node (lf 91277957943850287122137102) (lf 1080969474155085888) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12544200348022960848916) (lf 891789696731267084) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 958515) (lf 9445804912619148918820) (lf 958515) (lf 958515))) (node (node (lf 5570256915) (lf 3391859) (lf 5570256915) (lf 5570256915)) (node (lf 93696104730989123072213014) (lf 1144031966519083094) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8255152219) (lf 7231916388498450808846) (lf 8255152219) (lf 8255152219)) (node (lf 8389615723) (lf 122057602613296) (lf 8389615723) (lf 8389615723))) (node (node (lf 86322065875085) (lf 123158389915688) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953559227) (lf 990890334647713818) (lf 12953559227) (lf 12953559227)) (node (lf 7181492323) (lf 7305757411287486660628) (lf 7181492323) (lf 7181492323)) (node (lf 9408965512754617893054) (lf 1062970465587003472) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8412526037914533249156) (lf 138553498501187) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1459221259480481796) (lf 135802974240838) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13429788193594314408036) (lf 8191246166121964421146) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3522835))) (node (node (node (lf 319495) (lf 3260753) (lf 319495) (lf 319495)) (node (lf 1369155862660497448) (lf 1135033560404557926) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 134705007206597) (lf 8707709956493916209164) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056419) (lf 13153894442) (lf 2056419) (lf 2056419))) (node (node (lf 99516071190675) (lf 3359103) (lf 99516071190675) (lf 99516071190675)) (node (lf 1515577) (lf 9372063014101892137072) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675162) (lf 9530114062) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9372081034554964132026) (lf 12617121852) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 2080595991) (lf 1135014320561684532) (lf 2080595991) (lf 2080595991)) (node (lf 4362592303) (lf 96760446189610) (lf 4362592303) (lf 4362592303)) (node (lf 13134604257418382426180) (lf 990873288056635412) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 141304358969569) (lf 129757271130206) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 2751782949) (lf 1144052856904466556) (lf 2751782949) (lf 2751782949)) (node (lf 8486466154191170060422) (lf 129749620490291) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1957999) (lf 140747824168986) (lf 1957999) (lf 1957999)) (lf 3326241)))) (node (node (node (node (lf 90119) (lf 3244337) (lf 90119) (lf 90119)) (node (lf 11879620749) (lf 109961767256094) (lf 11879620749) (lf 11879620749)) (node (lf 14966972559) (lf 7305550241306580729868) (lf 14966972559) (lf 14966972559)) (node (lf 9372026984762366017710) (lf 7305793448880598712356) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1155211) (lf 3162463) (lf 1155211) (lf 1155211)) (node (lf 434227) (lf 1144024268192858158) (lf 434227) (lf 434227)) (node (lf 14430150857) (lf 120955675049996) (lf 14430150857) (lf 14430150857)) (node (lf 16712114389) (lf 15972810794) (lf 16712114389) (lf 16712114389))) (node (node (lf 14429659287) (lf 107214464581684) (lf 14429659287) (lf 14429659287)) (node (lf 16711622809) (lf 1071933684510515212) (lf 16711622809) (lf 16711622809)) (node (lf 1135028616763703452) (lf 9445426601454356086804) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141304224719069) (lf 1071964470836330564) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 999886538786652302) (lf 1135014321366990912) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592305) (lf 11811577904) (lf 4362592305) (lf 4362592305)) (node (lf 131407143526599) (lf 8781388854094412939290) (lf 131407143526599) (lf 131407143526599)) (lf 3195139))) (node (node (node (lf 1597575) (lf 3178813) (lf 1597575) (lf 1597575)) (node (lf 26941189349391) (lf 837768497206870068) (lf 26941189349391) (lf 26941189349391)) (node (lf 14698602707) (lf 84671790792716) (lf 14698602707) (lf 14698602707)) (node (lf 13577380161132323242032) (lf 11006509092) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 11745222791) (lf 3195245) (lf 11745222791) (lf 11745222791)) (node (lf 101716973625493) (lf 1026943873228505152) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101141145) (lf 7231817309306648477710) (lf 15101141145) (lf 15101141145)) (node (lf 2023639) (lf 8117459201921619902512) (lf 2023639) (lf 2023639))) (node (node (lf 10404224882845061103626) (lf 878307491057238046) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1126003273486450842) (lf 1112497969544347668) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9371954918371161194654) (lf 1062930883167993876) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 69827243663455) (lf 1071965570347958342) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 1017911383462019235) (lf 1080980471888609364) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1153027620231119024) (lf 1062952874139287612) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8255266859) (lf 8781442897289941483546) (lf 8255266859) (lf 8255266859)) (lf 3195149))) (node (node (node (lf 4630683653) (lf 3162439) (lf 4630683653) (lf 4630683653)) (node (lf 131403519221903) (lf 117661167222870) (lf 131403519221903) (lf 131403519221903)) (node (lf 14832804051) (lf 1062926485121482764) (lf 14832804051) (lf 14832804051)) (node (lf 1007667) (lf 999895880608120874) (lf 1007667) (lf 1007667))) (node (node (lf 14161191059) (lf 3252619) (lf 14161191059) (lf 14161191059)) (node (lf 1515671) (lf 1144040762612105318) (lf 1515671) (lf 1515671)) (node (lf 6376087579) (lf 103363622961166) (lf 6376087579) (lf 6376087579)) (node (lf 8523833435) (lf 130853695766576) (lf 8523833435) (lf 8523833435))) (node (node (lf 121506572230797) (lf 1135014319756378152) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953559221) (lf 1112518860668239898) (lf 12953559221) (lf 12953559221)) (node (lf 15772475619) (lf 7305793440084505690132) (lf 15772475619) (lf 15772475619)) (node (lf 70927023841345) (lf 1062971565098647632) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 6912548903) (lf 1080989267981631588) (lf 6912548903) (lf 6912548903)) (node (lf 954873085387358340) (lf 16577511494) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1639378441600868452) (lf 990876586591518746) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3277077))) (node (node (node (lf 4764852231) (lf 3391829) (lf 4764852231) (lf 4764852231)) (node (lf 1450159) (lf 1080987066475347998) (lf 1450159) (lf 1450159)) (node (lf 9003002017000365523092) (lf 8191237151226128269324) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1859763) (lf 108857020432426) (lf 1859763) (lf 1859763))) (node (node (lf 99516071190661) (lf 3506559) (lf 99516071190661) (lf 99516071190661)) (node (lf 8120639541) (lf 846753699786547212) (lf 8120639541) (lf 8120639541)) (node (lf 191321265094740) (lf 8781641049076476379150) (lf 191321265094740) (lf 191321265094740)) (node (lf 68727731888189) (lf 8781641074365243818044) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 2080563215) (lf 123158390063162) (lf 2080563215) (lf 2080563215)) (node (lf 4228341791) (lf 107764152565802) (lf 4228341791) (lf 4228341791)) (node (lf 130307497681093) (lf 1071938082557263892) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304358772929) (lf 130857722298476) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 3825606697) (lf 810733705034629144) (lf 3825606697) (lf 3825606697)) (node (lf 745539) (lf 130849870561360) (lf 745539) (lf 745539)) (node (lf 69826572574823) (lf 891802890870800420) (lf 69826572574823) (lf 69826572574823)) (lf 3227941)))) (node (node (node (node (lf 286739) (lf 3473717) (lf 286739) (lf 286739)) (node (lf 15906250893) (lf 783718704608559144) (lf 15906250893) (lf 15906250893)) (node (lf 22549495889) (lf 666609716033650700) (lf 22549495889) (lf 22549495889)) (node (lf 9372022478413690945710) (lf 107763145932836) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 147335430619140) (lf 3514795) (lf 147335430619140) (lf 147335430619140)) (node (lf 1482931) (lf 9371810779537410097204) (lf 1482931) (lf 1482931)) (node (lf 16711950551) (lf 8781650055176219508748) (lf 16711950551) (lf 16711950551)) (node (lf 16980549813) (lf 1153052355081388074) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429642887) (lf 107215269888064) (lf 14429642887) (lf 14429642887)) (node (lf 33539064422427) (lf 9529876494) (lf 33539064422427) (lf 33539064422427)) (node (lf 1576329145188302934) (lf 7305649324896429572116) (lf 1576329145188302934) (lf 1576329145188302934)) (node (lf 139104664527069) (lf 122058944790596) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 4362330137) (lf 15034024131) (lf 4362330137) (lf 4362330137)) (node (lf 70922862567473) (lf 1112518862144634928) (lf 70922862567473) (lf 70922862567473)) (node (lf 1108016365720846502) (lf 84667764391962) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3318163))) (node (node (node (lf 1597587) (lf 3309885) (lf 1597587) (lf 1597587)) (node (lf 25841409253391) (lf 1080962877085319220) (lf 25841409253391) (lf 25841409253391)) (node (lf 1744981) (lf 738667310071709708) (lf 1744981) (lf 1744981)) (node (lf 141303419363505) (lf 120957285662756) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 11879440525) (lf 3342701) (lf 11879440525) (lf 11879440525)) (node (lf 134702322458773) (lf 1144037463540351040) (lf 134702322458773) (lf 134702322458773)) (node (lf 1008923978503880856) (lf 738668409583337486) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 1693419988264583224) (lf 9445624775231123537968) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 85232590957989897410068490) (lf 1080971123556745246) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 68723839311931) (lf 1062947928283119636) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101321437) (lf 7305703368091958116372) (lf 15101321437) (lf 15101321437)) (node (lf 141304358887647) (lf 8707863110767084290118) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10773132748219717271556) (lf 1135024766928781398) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 581699) (lf 107764152664132) (lf 581699) (lf 581699)) (node (lf 16040943843) (lf 8707709964190497603610) (lf 16040943843) (lf 16040943843)) (lf 3326221))) (node (node (node (lf 13221601413) (lf 3195211) (lf 13221601413) (lf 13221601413)) (node (lf 8781505959783715618958) (lf 139651399778430) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510330785941) (lf 792710505600253964) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023669) (lf 891816085010481194) (lf 2023669) (lf 2023669))) (node (node (lf 29138736029715) (lf 3449251) (lf 29138736029715) (lf 29138736029715)) (node (lf 1466519) (lf 1080987070233444438) (lf 1466519) (lf 1466519)) (node (lf 14832853203) (lf 882783597659455502) (lf 14832853203) (lf 14832853203)) (node (lf 16980599019) (lf 107764756545596) (lf 16980599019) (lf 16980599019))) (node (node (lf 121508719730837) (lf 1116999921649516590) (lf 121508719730837) (lf 121508719730837)) (node (lf 16980123837) (lf 882803944261713956) (lf 16980123837) (lf 16980123837)) (node (lf 1876069) (lf 107762072190996) (lf 1876069) (lf 1876069)) (node (lf 70926889590897) (lf 17180917840) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 15503532199) (lf 1117019164512288870) (lf 15503532199) (lf 15503532199)) (node (lf 1630279) (lf 120954265763920) (lf 1630279) (lf 1630279)) (node (lf 139104127639781) (lf 1071941381092147226) (lf 139104127639781) (lf 139104127639781)) (lf 3244315))) (node (node (node (lf 13355901063) (lf 3359063) (lf 13355901063) (lf 13355901063)) (node (lf 132504104607919) (lf 900822191330246696) (lf 132504104607919) (lf 132504104607919)) (node (lf 12618104422856248672326) (lf 891789697402585100) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8389599349) (lf 1062958370958917674) (lf 8389599349) (lf 8389599349))) (node (node (lf 7822122132367603810436) (lf 878307490654584856) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3825541145) (lf 76971183071244) (lf 3825541145) (lf 3825541145)) (node (lf 123709890978005) (lf 129751902421006) (lf 123709890978005) (lf 123709890978005)) (node (lf 68727329366109) (lf 130854501072956) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6375858207) (lf 1144021520219095098) (lf 6375858207) (lf 6375858207)) (node (lf 8523341855) (lf 120954265763882) (lf 8523341855) (lf 8523341855)) (node (lf 134705543946405) (lf 8707863083279293595668) (lf 134705543946405) (lf 134705543946405)) (lf 141304224686305)) (node (node (lf 828759099802173604) (lf 1026906487148806168) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1695939) (lf 14765416540) (lf 1695939) (lf 1695939)) (node (lf 69826438324271) (lf 11006197796) (lf 69826438324271) (lf 69826438324271)) (lf 3408169)))) (node (node (node (node (lf 1106053) (lf 3408183) (lf 1106053) (lf 1106053)) (node (lf 15906349197) (lf 109962438344744) (lf 15906349197) (lf 15906349197)) (node (lf 6107603027) (lf 8707529812508821061644) (lf 6107603027) (lf 6107603027)) (node (lf 62129856946225) (lf 891802891542118436) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1155205) (lf 3506533) (lf 1155205) (lf 1155205)) (node (lf 1482805) (lf 1144024268998164538) (lf 1482805) (lf 1482805)) (node (lf 16711868569) (lf 5682263785514463297550) (lf 16711868569) (lf 16711868569)) (node (lf 9298276040562678857908) (lf 8707709976285125509168) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 204821) (lf 117660831678550) (lf 204821) (lf 204821)) (node (lf 67623924883483) (lf 1112518859862933518) (lf 67623924883483) (lf 67623924883483)) (node (lf 1576329145188270110) (lf 8781388850795878055956) (lf 1576329145188270110) (lf 1576329145188270110)) (node (lf 9445872513900345131228) (lf 130855037943876) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 19327877144) (lf 131954818703472) (lf 19327877144) (lf 19327877144)) (node (lf 96718788228421268288241712) (lf 882808893070671932) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7449976939) (lf 1071941381091835930) (lf 7449976939) (lf 7449976939)) (lf 3383707))) (node (node (node (lf 106501) (lf 3522881) (lf 106501) (lf 106501)) (node (lf 61026049810447) (lf 123157785837626) (lf 61026049810447) (lf 61026049810447)) (node (lf 51132995510293) (lf 8707601870102859120652) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153054011731837104) (lf 129753378816036) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1441934) (lf 3342703) (lf 1441934) (lf 1441934)) (node (lf 9002839869819446395028) (lf 9298276011418640646208) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1117015867118911640) (lf 78070694625294) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 17249018041) (lf 1071953475720052784) (lf 17249018041) (lf 17249018041))) (node (node (lf 8043492070650799079562) (lf 109964250382376) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1423205656265465914) (lf 792718200235491354) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 140752589668572) (lf 96766955749396) (lf 140752589668572) (lf 140752589668572)) (node (lf 9445881521099734106334) (lf 140750776959046) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 15369281699) (lf 131956428636227) (lf 15369281699) (lf 15369281699)) (node (lf 1728707) (lf 16577495108) (lf 1728707) (lf 1728707)) (node (lf 62129722712165) (lf 107762474844186) (lf 62129722712165) (lf 62129722712165)) (lf 3260687))) (node (node (node (lf 882795696851353733) (lf 3342667) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 62125695688745) (lf 136354475507832) (lf 62125695688745) (lf 62125695688745)) (node (lf 14832803989) (lf 7231970430594467725324) (lf 14832803989) (lf 14832803989)) (node (lf 2007219) (lf 1071960072789655594) (lf 2007219) (lf 2007219))) (node (node (lf 10182981044251920580612) (lf 3219847) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1368215) (lf 1135043460572610680) (lf 1368215) (lf 1368215)) (node (lf 16846151899) (lf 108861181181966) (lf 16846151899) (lf 16846151899)) (node (lf 17114816731) (lf 8117459208518689669180) (lf 17114816731) (lf 17114816731))) (node (node (lf 990895282651873428) (lf 954870335466537012) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 16980091037) (lf 11006828580) (lf 16980091037) (lf 16980091037)) (node (lf 64328745918533) (lf 891794095449096212) (lf 64328745918533) (lf 64328745918533)) (node (lf 14167680482238152966208) (lf 122060555403356) (lf 14167680482238152966208) (lf 14167680482238152966208))) (node (node (lf 15503581351) (lf 1135039060579942512) (lf 15503581351) (lf 15503581351)) (node (lf 127008023060679) (lf 655411) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175177957) (lf 8707863086577828479002) (lf 16175177957) (lf 16175177957)) (lf 3178785))) (node (node (node (lf 145137145528324) (lf 3490135) (lf 145137145528324) (lf 145137145528324)) (node (lf 16174686377) (lf 9298023796645367906344) (lf 16174686377) (lf 16174686377)) (node (lf 14430134471) (lf 8707754992490189996044) (lf 14430134471) (lf 14430134471)) (node (lf 8389566565) (lf 129749620490282) (lf 8389566565) (lf 8389566565))) (node (node (lf 7822230220957885309060) (lf 1080971123154092056) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12416622761) (lf 990868890009886732) (lf 12416622761) (lf 12416622761)) (node (lf 139103053766813) (lf 6493947549655459119124) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672658288700) (lf 8191246189211708604484) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 87421577519247) (lf 123158188351552) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114341567) (lf 129749620252714) (lf 17114341567) (lf 17114341567)) (node (lf 1099004218327990436) (lf 140747421515796) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 141303956119745)) (node (node (lf 101166882300068) (lf 7084387477402337886232) (lf 101166882300068) (lf 101166882300068)) (node (lf 1925315) (lf 1062971569863491678) (lf 1925315) (lf 1925315)) (node (lf 13503584177088541573166) (lf 8117360116132747804708) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3195179))))) (node (node (node (node (node (lf 90117) (lf 3440943) (lf 90117) (lf 90117)) (node (lf 10994736881380117200906) (lf 1080987066072694808) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16040714439) (lf 16577839214) (lf 16040714439) (lf 16040714439)) (node (lf 140203773485287) (lf 7305757420083579682852) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 122891) (lf 3277149) (lf 122891) (lf 122891)) (node (lf 132504104607913) (lf 8855464068462118993960) (lf 132504104607913) (lf 132504104607913)) (node (lf 122609976533143) (lf 1062926485121794060) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852433461) (lf 1062971565098647594) (lf 7852433461) (lf 7852433461))) (node (node (lf 10268893331) (lf 107213659275304) (lf 10268893331) (lf 10268893331)) (node (lf 16711688377) (lf 16577036300) (lf 16711688377) (lf 16711688377)) (node (lf 1135030266232520916) (lf 8191048004439824875540) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 139105067180221) (lf 990899676335702084) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 122606218043535) (lf 1080969471201927232) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325167) (lf 990888681219186736) (lf 17114325167) (lf 17114325167)) (node (lf 61029808136231) (lf 7231862351899992031258) (lf 61029808136231) (lf 61029808136231)) (lf 9482770504547611443392))) (node (node (node (lf 1138823) (lf 3359035) (lf 1138823) (lf 1138823)) (node (lf 1433647) (lf 1134999475544096808) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 693631313797922828) (lf 14430150867) (lf 14430150867)) (node (lf 70926084186161) (lf 8781541981979301953572) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1215997189164187654) (lf 3506535) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 93091568025198314593337364) (lf 9371900858127027437632) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295834777) (lf 8781316789903305113614) (lf 14295834777) (lf 14295834777)) (node (lf 2040055) (lf 107763951239216) (lf 2040055) (lf 2040055))) (node (node (lf 1269787) (lf 136352529350776) (lf 1269787) (lf 1269787)) (node (lf 855787295844221082) (lf 1112492471986126868) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140202699579551) (lf 81369229508628) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445872510601273245884) (lf 999907975236288582) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 11208532131) (lf 139651400097918) (lf 11208532131) (lf 11208532131)) (node (lf 9445602264933595545776) (lf 12616958003) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8255299691) (lf 8117360110635189665818) (lf 8255299691) (lf 8255299691)) (lf 3293449))) (node (node (node (lf 2483134469) (lf 3260741) (lf 2483134469) (lf 2483134469)) (node (lf 97318524477583) (lf 1135012669683630144) (lf 97318524477583) (lf 97318524477583)) (node (lf 12544308438262509879316) (lf 76971182997516) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 974931) (lf 882802288551657514) (lf 974931) (lf 974931))) (node (node (lf 82814444134824463330082835) (lf 3473779) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1515699) (lf 131956429357168) (lf 1515699) (lf 1515699)) (node (lf 6241869851) (lf 96766553096206) (lf 6241869851) (lf 6241869851)) (node (lf 8389615707) (lf 8781650074967428808752) (lf 8389615707) (lf 8389615707))) (node (node (lf 103914386186389) (lf 1080956277062172683) (lf 103914386186389) (lf 103914386186389)) (node (lf 12685107381) (lf 10335182874) (lf 12685107381) (lf 12685107381)) (node (lf 6913024035) (lf 103364025614356) (lf 6913024035) (lf 6913024035)) (node (lf 2105473) (lf 1071977664975962192) (lf 2105473) (lf 2105473))) (node (node (lf 1368103) (lf 138553499082876) (lf 1368103) (lf 1368103)) (node (lf 11953940565910645915652) (lf 990900775847247923) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1639371844329750628) (lf 108861986488346) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3178773))) (node (node (node (lf 581639) (lf 3293521) (lf 581639) (lf 581639)) (node (lf 1369155863667154990) (lf 1144046257217454192) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 121510330671253) (lf 8781496932788888633356) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056403) (lf 1062957271447273514) (lf 2056403) (lf 2056403))) (node (node (lf 99516339626131) (lf 3383707) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362543157) (lf 9372081028500401651824) (lf 4362543157) (lf 4362543157)) (node (lf 1810525) (lf 1062927584633421838) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 1062952873400860732) (lf 2072701) (lf 2072701))) (node (node (lf 2080595983) (lf 1144021519816441908) (lf 2080595983) (lf 2080595983)) (node (lf 4362592287) (lf 103358119960618) (lf 4362592287) (lf 4362592287)) (node (lf 13134604257418382426148) (lf 999880487445594132) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 141304358969537) (lf 130856782774366) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 3288670247) (lf 711654513232298008) (lf 3288670247) (lf 3288670247)) (node (lf 8486466157489704943750) (lf 129750358917200) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129856929895) (lf 8781713113267584204826) (lf 62129856929895) (lf 62129856929895)) (lf 3391779)))) (node (node (node (node (lf 155655) (lf 3309873) (lf 155655) (lf 155655)) (node (lf 15906250917) (lf 954849992890810398) (lf 15906250917) (lf 15906250917)) (node (lf 16040714383) (lf 78074720927756) (lf 16040714383) (lf 16040714383)) (node (lf 8855513644349823500462) (lf 882795692287361060) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1171595) (lf 3211615) (lf 1171595) (lf 1171595)) (node (lf 483379) (lf 9372026949020989390894) (lf 483379) (lf 483379)) (node (lf 16711868629) (lf 8707854071681992327180) (lf 16711868629) (lf 16711868629)) (node (lf 16712114357) (lf 17180917802) (lf 16712114357) (lf 16712114357))) (node (node (lf 14429642899) (lf 102265051504698) (lf 14429642899) (lf 14429642899)) (node (lf 9150449853405299277976) (lf 1071933685114978316) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1135030266232471708) (lf 738671705568083988) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 141304224719037) (lf 1153029265336959044) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 999903581552459926) (lf 1144021520621748288) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8657575999) (lf 12013928496) (lf 8657575999) (lf 8657575999)) (node (lf 127008828350631) (lf 792718200034115610) (lf 127008828350631) (lf 127008828350631)) (lf 3227907))) (node (node (node (lf 1204363) (lf 3195197) (lf 1204363) (lf 1204363)) (node (lf 61026184060971) (lf 864790094971142196) (lf 61026184060971) (lf 61026184060971)) (node (lf 14430134419) (lf 8707556834106585333772) (lf 14430134419) (lf 14430134419)) (node (lf 13577380161132323012656) (lf 1062939679261327396) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 11745353871) (lf 3244397) (lf 11745353871) (lf 11745353871)) (node (lf 134702591025301) (lf 1080987068757049408) (lf 134702591025301) (lf 134702591025301)) (node (lf 16711950489) (lf 84671925010446) (lf 16711950489) (lf 16711950489)) (node (lf 2039929) (lf 8191246178216592326704) (lf 2039929) (lf 2039929))) (node (node (lf 10404368998033136959498) (lf 109964250300446) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1126004372998078618) (lf 81369229582356) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9371954918371161129118) (lf 1071938082556952596) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 69826438225983) (lf 1153030364848586822) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1351717) (lf 1135023667417153620) (lf 1351717) (lf 1351717)) (node (lf 1153027620096901296) (lf 1071960072789655603) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16040960235) (lf 9445525683944693301274) (lf 16040960235) (lf 16040960235)) (lf 3244301))) (node (node (node (lf 4630814725) (lf 3211591) (lf 4630814725) (lf 4630814725)) (node (lf 131404458745999) (lf 15034024092) (lf 131404458745999) (lf 131404458745999)) (node (lf 14295916741) (lf 1071933684510441484) (lf 14295916741) (lf 14295916741)) (node (lf 811091) (lf 11811553322) (lf 811091) (lf 811091))) (node (node (lf 14161240211) (lf 3375481) (lf 14161240211) (lf 14161240211)) (node (lf 2023609) (lf 1144046260170244208) (lf 2023609) (lf 2023609)) (node (lf 6107586587) (lf 8707709957593427836942) (lf 6107586587) (lf 6107586587)) (node (lf 8523833403) (lf 140749300564016) (lf 8523833403) (lf 8523833403))) (node (node (lf 121508719730843) (lf 878307492130979886) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557138589) (lf 90163376373796) (lf 106115557138589) (lf 106115557138589)) (node (lf 15504007331) (lf 882786896194338836) (lf 15504007331) (lf 15504007331)) (node (lf 70927023808625) (lf 1071978764487606352) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 6912532515) (lf 1117018065000661092) (lf 6912532515) (lf 6912532515)) (node (lf 1026930679425286276) (lf 1112518863621029958) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132507057873125) (lf 999883785980477466) (lf 132507057873125) (lf 132507057873125)) (lf 3326229))) (node (node (node (lf 10134610055) (lf 3473749) (lf 10134610055) (lf 10134610055)) (node (lf 16174686383) (lf 9372026940224896368670) (lf 16174686383) (lf 16174686383)) (node (lf 1761367) (lf 107761535320076) (lf 1761367) (lf 1761367)) (node (lf 1728691) (lf 990900775847247914) (lf 1728691) (lf 1728691))) (node (node (lf 117110136316053) (lf 3309953) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362543145) (lf 846753703746043916) (lf 4362543145) (lf 4362543145)) (node (lf 191323345494106) (lf 122055320911886) (lf 191323345494106) (lf 191323345494106)) (node (lf 70926889492573) (lf 122058407919676) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 6375596055) (lf 1080971125435793466) (lf 6375596055) (lf 6375596055)) (node (lf 8523341883) (lf 135802974158890) (lf 8523341883) (lf 8523341883)) (node (lf 125909316706469) (lf 1153002877057892372) (lf 125909316706469) (lf 125909316706469)) (node (lf 141304224751857) (lf 140753327095916) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 10920724719606218145828) (lf 864776900563173400) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 876611) (lf 135805658841168) (lf 876611) (lf 876611)) (node (lf 62129856897071) (lf 90165322530852) (lf 62129856897071) (lf 62129856897071)) (lf 3309861)))) (node (node (node (node (lf 548883) (lf 3506485) (lf 548883) (lf 548883)) (node (lf 12684927117) (lf 810740302372831272) (lf 12684927117) (lf 12684927117)) (node (lf 22549495889) (lf 8117234002149041668108) (lf 22549495889) (lf 22549495889)) (node (lf 1974385) (lf 8707745998485074772004) (lf 1974385) (lf 1974385))) (node (node (lf 147335430619140) (lf 3375461) (lf 147335430619140) (lf 147335430619140)) (node (lf 1532083) (lf 1144024268595511348) (lf 1532083) (lf 1532083)) (node (lf 15101255833) (lf 129751768203276) (lf 15101255833) (lf 15101255833)) (node (lf 16443547861) (lf 7231970450385677025328) (lf 16443547861) (lf 16443547861))) (node (node (lf 7895918115861830975622) (lf 13423050891) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 67624059232299) (lf 12013649934) (lf 67624059232299) (lf 67624059232299)) (node (lf 1576312102422495262) (lf 738671708118220820) (lf 1576312102422495262) (lf 1576312102422495262)) (node (lf 139104664527037) (lf 8707863109667572662340) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 158333969612824) (lf 125357748936804) (lf 158333969612824) (lf 158333969612824)) (node (lf 8657575997) (lf 1071953475719815216) (lf 8657575997) (lf 8657575997)) (node (lf 1108012517094375590) (lf 999883785980166170) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3326211))) (node (node (node (lf 1597603) (lf 3326269) (lf 1597603) (lf 1597603)) (node (lf 61026049810471) (lf 1135006072613863476) (lf 61026049810471) (lf 61026049810471)) (node (lf 51132995625029) (lf 8117306059743079727116) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303419347121) (lf 8781641061171104284708) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1163404) (lf 3211631) (lf 1163404) (lf 1163404)) (node (lf 6936804533563976614036) (lf 9150666030031676768320) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1117015867253227672) (lf 90169483231246) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 1693423836756623416) (lf 990888681219424304) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 102815008792731) (lf 810740296400142376) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723570860085) (lf 1112518860265586708) (lf 68723570860085) (lf 68723570860085)) (node (lf 141302345490653) (lf 792714903646765076) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358887615) (lf 8781650087062056714310) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10773348921001831055364) (lf 125359359549540) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 680003) (lf 13153894451) (lf 680003) (lf 680003)) (node (lf 16846282987) (lf 7305793443383040573466) (lf 16846282987) (lf 16846282987)) (lf 3162383))) (node (node (node (lf 11074183301) (lf 3244363) (lf 11074183301) (lf 11074183301)) (node (lf 1071961176664227982) (lf 123159530668116) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 117112149942421) (lf 8117360102938608271372) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056437) (lf 990895278289027114) (lf 2056437) (lf 2056437))) (node (node (lf 46730922074131) (lf 3473785) (lf 46730922074131) (lf 46730922074131)) (node (lf 1564839) (lf 1117024664016584816) (lf 1564839) (lf 1564839)) (node (lf 16846135515) (lf 8191237152325639897102) (lf 16846135515) (lf 16846135515)) (node (lf 16980599003) (lf 8707746011679214305340) (lf 16980599003) (lf 16980599003))) (node (node (lf 121508719730829) (lf 1135014320159031342) (lf 121508719730829) (lf 121508719730829)) (node (lf 12685058205) (lf 90167940087844) (lf 12685058205) (lf 12685058205)) (node (lf 59930162520133) (lf 8707745989688981749780) (lf 59930162520133) (lf 59930162520133)) (node (lf 70926889590849) (lf 1071986461069115472) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 11745419427) (lf 1135033563021803622) (lf 11745419427) (lf 11745419427)) (node (lf 1468229559387742274) (lf 135804450734160) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 15906726117) (lf 1153006175592775706) (lf 15906726117) (lf 15906726117)) (lf 3277083))) (node (node (node (lf 13356032135) (lf 3408215) (lf 13356032135) (lf 13356032135)) (node (lf 16174686383) (lf 1008908582387138600) (lf 16174686383) (lf 16174686383)) (node (lf 12618104422856248672278) (lf 8117459182130410602508) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121131109) (lf 120952453726250) (lf 8121131109) (lf 8121131109))) (node (node (lf 7822230220957885309074) (lf 109964250251288) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8120639529) (lf 98415686582284) (lf 8120639529) (lf 8120639529)) (node (lf 139103322218715) (lf 130851414065166) (lf 139103322218715) (lf 139103322218715)) (node (lf 68726792364093) (lf 140750105870396) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 52228882915343) (lf 109964250579008) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953575611) (lf 135804450734122) (lf 12953575611) (lf 12953575611)) (node (lf 1099008066820260036) (lf 8781650059574266019860) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 141304224686273)) (node (node (lf 828759099802173604) (lf 1116978479696379928) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1794255) (lf 14764925020) (lf 1794255) (lf 1794255)) (node (lf 69826438291503) (lf 1071946878649974820) (lf 69826438291503) (lf 69826438291503)) (lf 3424553)))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 1138821) (lf 1138821)) (node (lf 129754989985956) (lf 954855490448949288) (lf 129754989985956) (lf 129754989985956)) (node (lf 5704933395) (lf 8781316788803793485836) (lf 5704933395) (lf 5704933395)) (node (lf 70926084202577) (lf 8117459195324550135844) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1286285) (lf 3539301) (lf 1286285) (lf 1286285)) (node (lf 33538930286613) (lf 1080987068354396218) (lf 33538930286613) (lf 33538930286613)) (node (lf 15101239497) (lf 666610812995141646) (lf 15101239497) (lf 15101239497)) (node (lf 991351) (lf 8781496952580097933360) (lf 991351) (lf 991351))) (node (node (lf 466969) (lf 15033983132) (lf 466969) (lf 466969)) (node (lf 94905178124558541550665770) (lf 98416223141908) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 140202833862871) (lf 792714901499232276) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445872513900345131196) (lf 140750642741316) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1335331) (lf 136352865214584) (lf 1335331) (lf 1335331)) (node (lf 141300197744817) (lf 891816092325429308) (lf 141300197744817) (lf 141300197744817)) (node (lf 7315742819) (lf 6936768489915630878746) (lf 7315742819) (lf 7315742819)) (lf 3178761))) (node (node (node (lf 172037) (lf 3547567) (lf 172037) (lf 172037)) (node (lf 61026049777679) (lf 1135009371148746810) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327672045589) (lf 8781388846397831544844) (lf 64327672045589) (lf 64327672045589)) (node (lf 140753663541424) (lf 130852890460196) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 1441932) (lf 3457393) (lf 1441932) (lf 1441932)) (node (lf 9002857884217955877012) (lf 9372062987713613070400) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1794139) (lf 999877188910399502) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284664) (lf 8191345257408394657840) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8043618172539944263818) (lf 954870334661230632) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1423205656064114740) (lf 846775146571595802) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 6913040483) (lf 8781442893991406600212) (lf 6913040483) (lf 6913040483)) (node (lf 9445881521099734106302) (lf 8781713137456840015942) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12148088997) (lf 131956429316208) (lf 12148088997) (lf 12148088997)) (node (lf 1859779) (lf 1062957276212330564) (lf 1859779) (lf 1859779)) (node (lf 68727060930667) (lf 8707745992987516633114) (lf 68727060930667) (lf 68727060930667)) (lf 3326223))) (node (node (node (lf 1105927) (lf 3178833) (lf 1105927) (lf 1105927)) (node (lf 62126769446959) (lf 138553498763388) (lf 62126769446959) (lf 62126769446959)) (node (lf 16443416773) (lf 7305757406889440149516) (lf 16443416773) (lf 16443416773)) (node (lf 2056439) (lf 891820483057057834) (lf 2056439) (lf 2056439))) (node (node (lf 10182981059645284720658) (lf 3375485) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 2023591) (lf 1144050659827368056) (lf 2023591) (lf 2023591)) (node (lf 14967070875) (lf 8707754993589701623822) (lf 14967070875) (lf 14967070875)) (node (lf 17114816699) (lf 108864268189756) (lf 17114816699) (lf 17114816699))) (node (node (lf 990895282651873420) (lf 123158390014004) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9298023808194401697948) (lf 16577232932) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 64328745918501) (lf 108861583835156) (lf 64328745918501) (lf 64328745918501)) (node (lf 141304359002361) (lf 129757136912476) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 15503515783) (lf 1144046259834699888) (lf 15503515783) (lf 15503515783)) (node (lf 8486466157489772093634) (lf 1466448) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16980517101) (lf 8781650062872800903194) (lf 16980517101) (lf 16980517101)) (lf 3211553))) (node (node (node (lf 145138219270148) (lf 3539287) (lf 145138219270148) (lf 145138219270148)) (node (lf 1581233) (lf 8855392010868080934952) (lf 1581233) (lf 1581233)) (node (lf 14430134423) (lf 8781541968785162420236) (lf 14430134423) (lf 14430134423)) (node (lf 8389566549) (lf 130849266335786) (lf 8389566549) (lf 8389566549))) (node (node (lf 2080579607) (lf 1134990677303123992) (lf 2080579607) (lf 2080579607)) (node (lf 12416622745) (lf 990868891822161932) (lf 12416622745) (lf 12416622745)) (node (lf 139103322218709) (lf 6936669407425293664276) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224768237) (lf 108864805060676) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 122606218076311) (lf 123158187761728) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819325103) (lf 129754385449002) (lf 12819325103) (lf 12819325103)) (node (lf 9003074083391570215076) (lf 8781713109969049321492) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 141303419248833)) (node (node (lf 58827026554915) (lf 1008911879848329240) (lf 58827026554915) (lf 58827026554915)) (node (lf 1925339) (lf 15838576691) (lf 1925339) (lf 1925339)) (node (lf 13503584177088541540398) (lf 96768029491236) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 3244331))))) (node (node (node (node (node (lf 155653) (lf 3178801) (lf 155653) (lf 155653)) (node (lf 90068884532267569981440010) (lf 837756402578964510) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893165199) (lf 6493893502061884063756) (lf 13893165199) (lf 13893165199)) (node (lf 131407411994799) (lf 8117414159328276348964) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 221195) (lf 3293533) (lf 221195) (lf 221195)) (node (lf 16174686377) (lf 1008911881324724270) (lf 16174686377) (lf 16174686377)) (node (lf 9076798001593970114710) (lf 1071933684510752780) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980582645) (lf 1071978764487606314) (lf 16980582645) (lf 16980582645))) (node (node (lf 10671562903) (lf 107214061928494) (lf 10671562903) (lf 10671562903)) (node (lf 12416524441) (lf 1062926485121556492) (lf 12416524441) (lf 12416524441)) (node (lf 1008927827197329564) (lf 84672327663636) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 139105067049149) (lf 13153992772) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 122608365592719) (lf 1080971125838446656) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325151) (lf 990888683031461936) (lf 17114325151) (lf 17114325151)) (node (lf 13208400242012121219110) (lf 738675006653104154) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 9482761497348356702400))) (node (node (node (lf 1204359) (lf 3391803) (lf 1204359) (lf 1204359)) (node (lf 26941189349415) (lf 123156980531246) (lf 26941189349415) (lf 26941189349415)) (node (lf 14698586323) (lf 8117261023746805940236) (lf 14698586323) (lf 14698586323)) (node (lf 62129722499121) (lf 990882084149657636) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1215997190170861578) (lf 3539303) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 93091568007182266614972436) (lf 1008923977160769600) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16711852185) (lf 693632410759413774) (lf 16711852185) (lf 16711852185)) (node (lf 2089207) (lf 8707746005082144538672) (lf 2089207) (lf 2089207))) (node (node (lf 50031738740763) (lf 138551552606332) (lf 50031738740763) (lf 50031738740763)) (node (lf 1126004373065261234) (lf 882803943187972116) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9371954918371161194702) (lf 999880487445282836) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 2089087) (lf 13288210502) (lf 2089087) (lf 2089087))) (node (node (lf 15235063971) (lf 123159530987604) (lf 15235063971) (lf 15235063971)) (node (lf 1153027620231151800) (lf 12617932860) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449960491) (lf 8191147086930162090010) (lf 7449960491) (lf 7449960491)) (lf 3326217))) (node (node (node (lf 4630618117) (lf 3293509) (lf 4630618117) (lf 4630618117)) (node (lf 105015240155279) (lf 1144019868938387520) (lf 105015240155279) (lf 105015240155279)) (node (lf 12544308434414017740820) (lf 999876089398771724) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1007715) (lf 891809487940616234) (lf 1007715) (lf 1007715))) (node (node (lf 10134659219) (lf 3506547) (lf 10134659219) (lf 10134659219)) (node (lf 1564857) (lf 139653010751614) (lf 1564857) (lf 1564857)) (node (lf 6376087635) (lf 8781442890692871716878) (lf 6376087635) (lf 6376087635)) (node (lf 8389615675) (lf 9445732861622180626480) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506572230805) (lf 1080956277062393896) (lf 121506572230805) (lf 121506572230805)) (node (lf 12685107357) (lf 12013748250) (lf 12685107357) (lf 12685107357)) (node (lf 15504023779) (lf 8707709960891962720276) (lf 15504023779) (lf 15504023779)) (node (lf 70927023841401) (lf 1153042459476590672) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 2751782947) (lf 139653010145347) (lf 2751782947) (lf 2751782947)) (node (lf 125908377215173) (lf 990900777659367494) (lf 125908377215173) (lf 125908377215173)) (node (lf 1639378441600868458) (lf 8707755000186771390490) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3195157))) (node (node (node (lf 1543626759) (lf 3342673) (lf 1543626759) (lf 1543626759)) (node (lf 1369155863667154984) (lf 1144052854287220860) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 134705007206549) (lf 7305793435686459179020) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056371) (lf 1071964470836232234) (lf 2056371) (lf 2056371))) (node (node (lf 117110136283283) (lf 3441023) (lf 117110136283283) (lf 117110136283283)) (node (lf 3825639465) (lf 9372081032898448162936) (lf 3825639465) (lf 3825639465)) (node (lf 68725718605909) (lf 1071934784022380558) (lf 68725718605909) (lf 68725718605909)) (node (lf 70926889607277) (lf 120958896275516) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 4228112411) (lf 878307492936286266) (lf 4228112411) (lf 4228112411)) (node (lf 8523358271) (lf 103366105989162) (lf 8523358271) (lf 8523358271)) (node (lf 13134604253569890156580) (lf 9932767252) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 141304358904033) (lf 140752387571806) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 3288670245) (lf 756690509506084888) (lf 3288670245) (lf 3288670245)) (node (lf 13490512069) (lf 130849266335795) (lf 13490512069) (lf 13490512069)) (node (lf 69826572574827) (lf 792723697592254500) (lf 69826572574827) (lf 69826572574827)) (lf 3457315)))) (node (node (node (node (lf 286727) (lf 3375413) (lf 286727) (lf 286727)) (node (lf 12685025421) (lf 123155906789406) (lf 12685025421) (lf 12685025421)) (node (lf 22549495889) (lf 9445372553860781031436) (lf 22549495889) (lf 22549495889)) (node (lf 9372026984762365821102) (lf 8117450188125295378468) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1269899) (lf 3318163) (lf 1269899) (lf 1269899)) (node (lf 417827) (lf 1008911881727377460) (lf 417827) (lf 417827)) (node (lf 14430150809) (lf 8781641047976964751372) (lf 14430150809) (lf 14430150809)) (node (lf 16980549861) (lf 1071986461069115434) (lf 16980549861) (lf 16980549861))) (node (node (lf 10671546503) (lf 107214867234874) (lf 10671546503) (lf 10671546503)) (node (lf 1531963) (lf 693632411363393550) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 6493992585651732906004) (lf 1826911) (lf 1826911)) (node (lf 141304224653533) (lf 120959433146436) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 999903581552459918) (lf 116561655914580) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362575929) (lf 11812134960) (lf 4362575929) (lf 4362575929)) (node (lf 131407143297191) (lf 882790193923702810) (lf 131407143297191) (lf 131407143297191)) (lf 3252619))) (node (node (node (lf 1597579) (lf 3244349) (lf 1597579) (lf 1597579)) (node (lf 61027123601455) (lf 109963243651124) (lf 61027123601455) (lf 61027123601455)) (node (lf 14698569875) (lf 8781343810401557757964) (lf 14698569875) (lf 14698569875)) (node (lf 141303419363565) (lf 1071946878650286116) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 13892837519) (lf 3260781) (lf 13892837519) (lf 13892837519)) (node (lf 103915996881045) (lf 1117015865776078912) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711753881) (lf 8707556835206096961550) (lf 16711753881) (lf 16711753881)) (node (lf 1693423836756623476) (lf 108863462883376) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 10404369013426501148682) (lf 123155906060318) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1548349) (lf 81371847065620) (lf 1548349) (lf 1548349)) (node (lf 9371954918370892693662) (lf 1153002877057581076) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 115457138711704186634747966) (lf 120959567364166) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 55528088969251) (lf 123159665205334) (lf 55528088969251) (lf 55528088969251)) (node (lf 1597507) (lf 891820490371940420) (lf 1597507) (lf 1597507)) (node (lf 15906726115) (lf 7231970438291049119770) (lf 15906726115) (lf 15906726115)) (lf 3260685))) (node (node (node (lf 10000375941) (lf 3227975) (lf 10000375941) (lf 10000375941)) (node (lf 855780697969049742) (lf 136352864895096) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14295916693) (lf 7231916387398939181068) (lf 14295916693) (lf 14295916693)) (node (lf 679987) (lf 1153018270220419114) (lf 679987) (lf 679987))) (node (node (lf 7748434236364146507923) (lf 3408249) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564851) (lf 1144052857240010876) (lf 1564851) (lf 1564851)) (node (lf 8255135771) (lf 8781496933888400261134) (lf 8255135771) (lf 8255135771)) (node (lf 8255135803) (lf 7305793462074738245692) (lf 8255135803) (lf 8255135803))) (node (node (lf 103914386137229) (lf 109964250431534) (lf 103914386137229) (lf 103914386137229)) (node (lf 139101174472885) (lf 98417296883748) (lf 139101174472885) (lf 139101174472885)) (node (lf 15772442787) (lf 8117450179329202356244) (lf 15772442787) (lf 15772442787)) (node (lf 70927023808577) (lf 15838576720) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 6912598055) (lf 1135032463510175844) (lf 6912598055) (lf 6912598055)) (node (lf 8412670170696942895236) (lf 1112519963132674118) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 139104396091627) (lf 10335420442) (lf 139104396091627) (lf 139104396091627)) (lf 3162395))) (node (node (node (lf 11208351879) (lf 3490133) (lf 11208351879) (lf 11208351879)) (node (lf 11879702697) (lf 7084360464600666636328) (lf 11879702697) (lf 11879702697)) (node (lf 52232641470535) (lf 8707745985290935238668) (lf 52232641470535) (lf 52232641470535)) (node (lf 9224480056518695862450) (lf 999907975236206634) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 117110136348821) (lf 13423370251) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362543129) (lf 891789696731340812) (lf 4362543129) (lf 4362543129)) (node (lf 1567320846287716436) (lf 8707863079980758712334) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 70926889492541) (lf 8707863105269526151228) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 4228112399) (lf 1116999922454822970) (lf 4228112399) (lf 4228112399)) (node (lf 4228243487) (lf 5369126954) (lf 4228243487) (lf 4228243487)) (node (lf 134706081079493) (lf 120956211920916) (lf 134706081079493) (lf 134706081079493)) (node (lf 141304224751841) (lf 140753461313646) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 97318121824421) (lf 109961633005592) (lf 97318121824421) (lf 97318121824421)) (node (lf 876635) (lf 999920075568562268) (lf 876635) (lf 876635)) (node (lf 69826572574767) (lf 990882084149346340) (lf 69826572574767) (lf 69826572574767)) (lf 3326245)))) (node (node (node (node (lf 548899) (lf 3522869) (lf 548899) (lf 548899)) (node (lf 15906349221) (lf 837761900137103400) (lf 15906349221) (lf 15906349221)) (node (lf 22549495889) (lf 8191020978444014092300) (lf 22549495889) (lf 22549495889)) (node (lf 70926084202605) (lf 8781532974780047196196) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 147335430619140) (lf 3391845) (lf 147335430619140) (lf 147335430619140)) (node (lf 1466531) (lf 1080987067951743028) (lf 1466531) (lf 1466531)) (node (lf 16711868617) (lf 130851279847436) (lf 16711868617) (lf 16711868617)) (node (lf 16443547829) (lf 7305757426680649449520) (lf 16443547829) (lf 16443547829))) (node (node (lf 1253401) (lf 13423370396) (lf 1253401) (lf 1253401)) (node (lf 67624059232283) (lf 9530433550) (lf 67624059232283) (lf 67624059232283)) (node (lf 12913288357382577635358) (lf 8117306064141126238228) (lf 12913288357382577635358) (lf 12913288357382577635358)) (node (lf 139104664395965) (lf 8781650085962545086532) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 19327598616) (lf 126457260564582) (lf 19327598616) (lf 19327598616)) (node (lf 4362543153) (lf 1153018270220443696) (lf 4362543153) (lf 4362543153)) (node (lf 9076870067985174806694) (lf 10335109146) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3416479))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 34637770743823) (lf 864793393506025530) (lf 34637770743823) (lf 34637770743823)) (node (lf 46734814781461) (lf 8191093036038052151308) (lf 46734814781461) (lf 46734814781461)) (node (lf 140753663541484) (lf 122056797306916) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11812323468) (lf 3285391) (lf 11812323468) (lf 11812323468)) (node (lf 9002857885867424759972) (lf 9298239982621621616704) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1117010369560772760) (lf 846754799298101262) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 17249018101) (lf 999895880608383024) (lf 17249018101) (lf 17249018101))) (node (node (lf 102815008776339) (lf 878300894658461736) (lf 102815008776339) (lf 102815008776339)) (node (lf 68723839311925) (lf 806234503587856410) (lf 68723839311925) (lf 68723839311925)) (node (lf 17248821471) (lf 8117360107336654782484) (lf 17248821471) (lf 17248821471)) (node (lf 140204578824415) (lf 129755660517446) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 10773348927598900822020) (lf 126458871177318) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1614019) (lf 13154803780) (lf 1614019) (lf 1614019)) (node (lf 1126030764565946594) (lf 882790194729222170) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3211535))) (node (node (node (lf 13221666949) (lf 3260747) (lf 13221666949) (lf 13221666949)) (node (lf 1450033) (lf 123159664885846) (lf 1450033) (lf 1450033)) (node (lf 14832804037) (lf 96766418878476) (lf 14832804037) (lf 14832804037)) (node (lf 2007267) (lf 12616957994) (lf 2007267) (lf 2007267))) (node (node (lf 46732801155093) (lf 3539321) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564823) (lf 1135039062526099568) (lf 1564823) (lf 1564823)) (node (lf 14832853147) (lf 107761669537806) (lf 14832853147) (lf 14832853147)) (node (lf 16980598971) (lf 8781532987974186729532) (lf 16980598971) (lf 16980598971))) (node (node (lf 846763051944411276) (lf 878307492533633076) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16980091061) (lf 11006271524) (lf 16980091061) (lf 16980091061)) (node (lf 59930162520101) (lf 8781532965983954173972) (lf 59930162520101) (lf 59930162520101)) (node (lf 70926889525313) (lf 1153051255569743952) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 15503515811) (lf 1117024657037197323) (lf 15503515811) (lf 15503515811)) (node (lf 1468220762288046086) (lf 122052099571763) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 16980484331) (lf 120956614574106) (lf 16980484331) (lf 16980484331)) (lf 3293467))) (node (node (node (lf 2751668231) (lf 3424599) (lf 2751668231) (lf 2751668231)) (node (lf 12953460905) (lf 900825489865179176) (lf 12953460905) (lf 12953460905)) (node (lf 12618104419007622332438) (lf 8191246158425383026700) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8121131093) (lf 122052099571754) (lf 8121131093) (lf 8121131093))) (node (node (lf 7822230218758660702340) (lf 123155503407128) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8120639513) (lf 76973800554508) (lf 8120639513) (lf 8120639513)) (node (lf 139103053766869) (lf 140747018862606) (lf 139103053766869) (lf 139103053766869)) (node (lf 114852675792889672658419804) (lf 8781713131959281877052) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 52228882882575) (lf 954870336271843392) (lf 52228882882575) (lf 52228882882575)) (node (lf 12953575599) (lf 122057803939882) (lf 12953575599) (lf 12953575599)) (node (lf 1099008066820260004) (lf 129752305074196) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 141304224555201)) (node (node (lf 96768366002340) (lf 8855193843688383250456) (lf 96768366002340) (lf 96768366002340)) (node (lf 1925327) (lf 16577691740) (lf 1925327) (lf 1925327)) (node (lf 13503584177088541573222) (lf 7305703376888051138596) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3457321)))) (node (node (node (node (lf 1204357) (lf 3473719) (lf 1204357) (lf 1204357)) (node (lf 129754184581260) (lf 123156577878056) (lf 129754184581260) (lf 129754184581260)) (node (lf 6107619411) (lf 9445399575458545303564) (lf 6107619411) (lf 6107619411)) (node (lf 70926084202545) (lf 8191246171619522560036) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 10537246853) (lf 3359079) (lf 10537246853) (lf 10537246853)) (node (lf 33538661720085) (lf 1080973874617516096) (lf 33538661720085) (lf 33538661720085)) (node (lf 16711950549) (lf 6936642382528994508814) (lf 16711950549) (lf 16711950549)) (node (lf 1040503) (lf 9445579739234849751088) (lf 1040503) (lf 1040503))) (node (node (lf 10268893333) (lf 126456924700774) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558541550665754) (lf 792714901700608020) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123710025097375) (lf 846758097832984596) (lf 123710025097375) (lf 123710025097375)) (node (lf 9445872513900345000124) (lf 8781713136357328388164) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 2885984291) (lf 138551888470140) (lf 2885984291) (lf 2885984291)) (node (lf 141300197728433) (lf 1112497972228702268) (lf 141300197728433) (lf 141300197728433)) (node (lf 8255283307) (lf 7231916395095520575514) (lf 8255283307) (lf 8255283307)) (lf 3211529))) (node (node (node (lf 303109) (lf 3178821) (lf 303109) (lf 303109)) (node (lf 61027123585039) (lf 109964048957504) (lf 61027123585039) (lf 61027123585039)) (node (lf 64327135043605) (lf 792710503452721164) (lf 64327135043605) (lf 64327135043605)) (node (lf 140753663525040) (lf 140748495257636) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 1204243) (lf 3482023) (lf 1204243) (lf 1204243)) (node (lf 516147) (lf 9372081002112122585152) (lf 516147) (lf 516147)) (node (lf 6376104027) (lf 9529802766) (lf 6376104027) (lf 6376104027)) (node (lf 2056315) (lf 120958090969136) (lf 2056315) (lf 2056315))) (node (node (lf 8043618171440365453450) (lf 963877533915988008) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1423205656265465908) (lf 882803943590625306) (lf 1423205656265465908) (lf 1423205656265465908)) (node (lf 7181475939) (lf 9445525680646158417940) (lf 7181475939) (lf 7181475939)) (node (lf 9445881521099733975230) (lf 999920069864292432) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15369314469) (lf 136354475827320) (lf 15369314469) (lf 15369314469)) (node (lf 1613893) (lf 1112518863486812228) (lf 1613893) (lf 1613893)) (node (lf 68726792478821) (lf 8781532969282489057306) (lf 68726792478821) (lf 68726792478821)) (lf 3391763))) (node (node (node (lf 122887) (lf 3211601) (lf 122887) (lf 122887)) (node (lf 62126769446953) (lf 139653010391166) (lf 62126769446953) (lf 62126769446953)) (node (lf 14295802005) (lf 8117414146134136815628) (lf 14295802005) (lf 14295802005)) (node (lf 2023651) (lf 107757508788266) (lf 2023651) (lf 2023651))) (node (node (lf 10182981059645083369476) (lf 3391869) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 2023575) (lf 1144052858850623612) (lf 2023575) (lf 2023575)) (node (lf 14698569883) (lf 8781541969884674048014) (lf 14698569883) (lf 14698569883)) (node (lf 16846250171) (lf 8707755018878469062716) (lf 16846250171) (lf 16846250171))) (node (node (lf 990895282651824268) (lf 1080971125033140276) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1564735) (lf 1062939679261089828) (lf 1564735) (lf 1564735)) (node (lf 59930162274341) (lf 8707754996888236507156) (lf 59930162274341) (lf 59930162274341)) (node (lf 141304359002353) (lf 130856648556636) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 8486285992611741450374) (lf 1135043458626453624) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7896134315035445444742) (lf 974928) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16980484325) (lf 129752707727386) (lf 16980484325) (lf 16980484325)) (lf 3244321))) (node (node (node (lf 145138219417606) (lf 3178845) (lf 145138219417606) (lf 145138219417606)) (node (lf 16174817457) (lf 8855401018067335692328) (lf 16174817457) (lf 16174817457)) (node (lf 14967038151) (lf 990868890010124300) (lf 14967038151) (lf 14967038151)) (node (lf 8389566517) (lf 140746078945322) (lf 8389566517) (lf 8389566517))) (node (node (lf 5838675991) (lf 1135014318682636312) (lf 5838675991) (lf 5838675991)) (node (lf 16711622837) (lf 9395658764) (lf 16711622837) (lf 16711622837)) (node (lf 123709890928797) (lf 7231817312605183361044) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224768221) (lf 8707755023276515573828) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 105014032031887) (lf 123158390112320) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819325087) (lf 129750358917162) (lf 12819325087) (lf 12819325087)) (node (lf 1099008066820014244) (lf 9445795896623801139220) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 9482770506747171700960)) (node (node (lf 10994520702000933650442) (lf 8855301930079440338968) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1794187) (lf 15839158380) (lf 1794187) (lf 1794187)) (node (lf 140203907735783) (lf 8781442902787499622436) (lf 140203907735783) (lf 140203907735783)) (lf 3309867))))) (node (node (node (node (node (lf 286725) (lf 3211569) (lf 286725) (lf 286725)) (node (lf 12685025445) (lf 864778000343236638) (lf 12685025445) (lf 12685025445)) (node (lf 16040845519) (lf 7231763265011608305676) (lf 16040845519) (lf 16040845519)) (node (lf 9372026984762366017742) (lf 103365099356196) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 352267) (lf 3342685) (lf 352267) (lf 352267)) (node (lf 16174817457) (lf 8855301942174068244526) (lf 16174817457) (lf 16174817457)) (node (lf 15101255893) (lf 8191345237617185357836) (lf 15101255893) (lf 15101255893)) (node (lf 16712114405) (lf 15838576682) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268893319) (lf 98966516621364) (lf 10268893319) (lf 10268893319)) (node (lf 16711622825) (lf 1062926485860220940) (lf 16711622825) (lf 16711622825)) (node (lf 1135030266232520860) (lf 8707556838504631844884) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224719085) (lf 1062957271447371844) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 855771350710796430) (lf 1116999922857476160) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1581121) (lf 1112511165563125808) (lf 1581121) (lf 1581121)) (node (lf 13208400238163494748198) (lf 90170288537626) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3162371))) (node (node (node (lf 1335431) (lf 3440955) (lf 1335431) (lf 1335431)) (node (lf 34637904994347) (lf 1135002774078980142) (lf 34637904994347) (lf 34637904994347)) (node (lf 14295916691) (lf 8191048000041778364428) (lf 14295916691) (lf 14295916691)) (node (lf 70926083956785) (lf 999889283538616356) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 10671480967) (lf 3178861) (lf 10671480967) (lf 10671480967)) (node (lf 103916265447573) (lf 8855401031261475225664) (lf 103916265447573) (lf 103916265447573)) (node (lf 16711950537) (lf 6936669404126758780942) (lf 16711950537) (lf 16711950537)) (node (lf 2023655) (lf 8781532981377116962864) (lf 2023655) (lf 2023655))) (node (node (lf 50031738707987) (lf 139651064234110) (lf 50031738707987) (lf 50031738707987)) (node (lf 9224227824150620029082) (lf 1112496870032703508) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8265145767599913156766) (lf 9932455956) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023726687) (lf 1062958370958999622) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 15235080355) (lf 1080980466318344203) (lf 15235080355) (lf 15235080355)) (node (lf 1153027620231151792) (lf 1062952873400696883) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7181459499) (lf 96767358402586) (lf 7181459499) (lf 7181459499)) (lf 3178765))) (node (node (node (lf 2483200005) (lf 3342661) (lf 2483200005) (lf 2483200005)) (node (lf 131404458762415) (lf 116561655595092) (lf 131404458762415) (lf 131404458762415)) (node (lf 12544308438262509764628) (lf 9395585036) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1007699) (lf 96762392346666) (lf 1007699) (lf 1007699))) (node (node (lf 10403094675) (lf 3539315) (lf 10403094675) (lf 10403094675)) (node (lf 1515687) (lf 1144039663100477540) (lf 1515687) (lf 1515687)) (node (lf 8255168603) (lf 7231970431693979353102) (lf 8255168603) (lf 8255168603)) (node (lf 8523833451) (lf 129754184122416) (lf 8523833451) (lf 8523833451))) (node (node (lf 103914386186381) (lf 1080971124227833896) (lf 103914386186381) (lf 103914386186381)) (node (lf 16980091067) (lf 1062947928685772826) (lf 16980091067) (lf 16980091067)) (node (lf 15772459235) (lf 8781496937186935144468) (lf 15772459235) (lf 15772459235)) (node (lf 70927023841393) (lf 14898937936) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 3154452519) (lf 139653010710654) (lf 3154452519) (lf 3154452519)) (node (lf 1026937276696404162) (lf 1112510067527876678) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1639378441399517284) (lf 8781541976481743814682) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3227925))) (node (node (node (lf 2617368583) (lf 3375445) (lf 2617368583) (lf 2617368583)) (node (lf 12953460911) (lf 8855301933377975222302) (lf 12953460911) (lf 12953460911)) (node (lf 134704470204565) (lf 882782498147827724) (lf 134704470204565) (lf 134704470204565)) (node (lf 1859795) (lf 1153029265336860714) (lf 1859795) (lf 1859795))) (node (node (lf 99516339658901) (lf 3473791) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825639449) (lf 792710503654096908) (lf 3825639449) (lf 3825639449)) (node (lf 1567320846287716436) (lf 120955809267726) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 68727732019293) (lf 8707854098070271393852) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 6375596059) (lf 109964250529850) (lf 6375596059) (lf 6375596059)) (node (lf 4228341807) (lf 135802302988330) (lf 4228341807) (lf 4228341807)) (node (lf 13134604257418382180388) (lf 1062930883168305172) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 141304358904001) (lf 8781713150650979549278) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 3825541157) (lf 783712107270357016) (lf 3825541157) (lf 3825541157)) (node (lf 13490503876) (lf 130853897093200) (lf 13490503876) (lf 13490503876)) (node (lf 62129856929839) (lf 846766893926006820) (lf 62129856929839) (lf 62129856929839)) (lf 3195173)))) (node (node (node (node (lf 548871) (lf 3391797) (lf 548871) (lf 548871)) (node (lf 15906349233) (lf 1080950782457413662) (lf 15906349233) (lf 15906349233)) (node (lf 2752593) (lf 7305577262904345001996) (lf 2752593) (lf 2752593)) (node (lf 9372026984762097385646) (lf 8191237164420267802660) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1155085) (lf 3342687) (lf 1155085) (lf 1155085)) (node (lf 417811) (lf 8855301945472603127860) (lf 417811) (lf 417811)) (node (lf 15101255881) (lf 122055186694156) (lf 15101255881) (lf 15101255881)) (node (lf 16980549845) (lf 1153051255569743914) (lf 16980549845) (lf 16980549845))) (node (node (lf 14429708439) (lf 105563586388032) (lf 14429708439) (lf 14429708439)) (node (lf 34638710399019) (lf 1112492471583473678) (lf 34638710399019) (lf 34638710399019)) (node (lf 69825364418591) (lf 7231862348601457147924) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224522429) (lf 8707854102468317904964) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 999903581552427150) (lf 117661167542358) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4362575921) (lf 16577331248) (lf 4362575921) (lf 4362575921)) (node (lf 1108016365720846534) (lf 891797393312661530) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3293443))) (node (node (node (lf 1335443) (lf 3277117) (lf 1335443) (lf 1335443)) (node (lf 61026184060943) (lf 123157383184436) (lf 61026184060943) (lf 61026184060943)) (node (lf 8043744303020015894674) (lf 7305649320498383061004) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192107185) (lf 1153011673150914596) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7600842271574514024582) (lf 3309933) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 134702859460757) (lf 1135030264285593664) (lf 134702859460757) (lf 134702859460757)) (node (lf 1117015867253227720) (lf 6493992582353198022670) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 13872528070710259515448) (lf 8781541988576371720240) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10404369013426299748362) (lf 123158389833758) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 35738222026805) (lf 999897533499818004) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371950412022486253726) (lf 7231916391796985692180) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 115457138711704186634616894) (lf 122059079008326) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 55528894308389) (lf 1080981571400237142) (lf 55528894308389) (lf 55528894308389)) (node (lf 565315) (lf 1112497972765573188) (lf 565315) (lf 565315)) (node (lf 16846266603) (lf 103364428267546) (lf 16846266603) (lf 16846266603)) (lf 3293453))) (node (node (node (lf 11074117765) (lf 3162443) (lf 11074117765) (lf 11074117765)) (node (lf 1071961176731410598) (lf 138551888150652) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 121510330785989) (lf 7305703363693911605260) (lf 121510330785989) (lf 121510330785989)) (node (lf 111830139851395718072385586) (lf 882808885621522474) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1220629) (lf 3424633) (lf 1220629) (lf 1220629)) (node (lf 1466535) (lf 1080987070099226708) (lf 1466535) (lf 1466535)) (node (lf 14967087323) (lf 7305793436785970806798) (lf 14967087323) (lf 14967087323)) (node (lf 17114833147) (lf 8117450201319434911804) (lf 17114833147) (lf 17114833147))) (node (node (lf 121506572181645) (lf 123158389964846) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559197) (lf 846775147242684452) (lf 12953559197) (lf 12953559197)) (node (lf 8634112179769926238370) (lf 8191237155624174780436) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023743041) (lf 15972810832) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 11745435815) (lf 1080990367493259366) (lf 11745435815) (lf 11745435815)) (node (lf 1026937276495052932) (lf 120958292295760) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16175177963) (lf 1062934181703188506) (lf 16175177963) (lf 16175177963)) (lf 3195163))) (node (node (node (lf 13355835527) (lf 3539285) (lf 13355835527) (lf 13355835527)) (node (lf 12953460911) (lf 7084387486198430908456) (lf 12953460911) (lf 12953460911)) (node (lf 52232641372183) (lf 8781532961585907662860) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007157) (lf 13288128554) (lf 2007157) (lf 2007157))) (node (node (lf 6641530511650192507012) (lf 107212853936152) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8120705081) (lf 891789700019830796) (lf 8120705081) (lf 8120705081)) (node (lf 191323345494100) (lf 8781650056275731136526) (lf 191323345494100) (lf 191323345494100)) (node (lf 70926889361469) (lf 129754989428796) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 6375596047) (lf 1135014320964337722) (lf 6375596047) (lf 6375596047)) (node (lf 8523341871) (lf 120952453488682) (lf 8523341871) (lf 8523341871)) (node (lf 130307497435301) (lf 122055723565076) (lf 130307497435301) (lf 130307497435301)) (node (lf 141304224751809) (lf 9445804952201567518828) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 101716705222821) (lf 123155772538904) (lf 101716705222821) (lf 101716705222821)) (node (lf 1486246157188874250) (lf 14764703795) (lf 1486246157188874250) (lf 1486246157188874250)) (node (lf 69826438324327) (lf 999889283538305060) (lf 69826438324327) (lf 69826438324327)) (lf 3375401)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15906152589) (lf 864783497901375528) (lf 15906152589) (lf 15906152589)) (node (lf 5839167571) (lf 81373255860236) (lf 5839167571) (lf 5839167571)) (node (lf 62129856946257) (lf 9445615761434799013924) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10537246853) (lf 3457381) (lf 10537246853) (lf 10537246853)) (node (lf 1466515) (lf 8855301948771138011194) (lf 1466515) (lf 1466515)) (node (lf 14430052505) (lf 140746884644876) (lf 14430052505) (lf 14430052505)) (node (lf 16443416757) (lf 103365904662576) (lf 16443416757) (lf 16443416757))) (node (node (lf 204823) (lf 116561320050772) (lf 204823) (lf 204823)) (node (lf 34638576050203) (lf 16577052686) (lf 34638576050203) (lf 34638576050203)) (node (lf 1576329145188302878) (lf 90169885884436) (lf 1576329145188302878) (lf 1576329145188302878)) (node (lf 139104127525053) (lf 129755526299716) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 19327877150) (lf 131954818023435) (lf 19327877150) (lf 19327877150)) (node (lf 8657575985) (lf 882808885621522483) (lf 8657575985) (lf 8657575985)) (node (lf 1925227) (lf 1062934181702877210) (lf 1925227) (lf 1925227)) (lf 3547567))) (node (node (node (lf 1089541) (lf 3440961) (lf 1089541) (lf 1089541)) (node (lf 61027123585067) (lf 109963646304314) (lf 61027123585067) (lf 61027123585067)) (node (lf 64327672045637) (lf 90169349013516) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507124990128) (lf 8707863092075386617892) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 11812323468) (lf 3309935) (lf 11812323468) (lf 11812323468)) (node (lf 9002857885867424759956) (lf 9372026958916594040896) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1117015867253129368) (lf 882783596853936142) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16712114361) (lf 11811815472) (lf 16712114361) (lf 16712114361))) (node (node (lf 6862900449933387776138) (lf 878307491728326696) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1423172670715281460) (lf 135800021139482) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 17248821469) (lf 8191147083631627206676) (lf 17248821469) (lf 17248821469)) (node (lf 140203773386943) (lf 130855172161606) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12148056227) (lf 131956428636171) (lf 12148056227) (lf 12148056227)) (node (lf 1630403) (lf 13154312260) (lf 1630403) (lf 1630403)) (node (lf 1941613) (lf 8191237158922709663770) (lf 1941613) (lf 1941613)) (lf 3244303))) (node (node (node (lf 13221798021) (lf 3293515) (lf 13221798021) (lf 13221798021)) (node (lf 35737416622121) (lf 131956428996720) (lf 35737416622121) (lf 35737416622121)) (node (lf 16443482325) (lf 8781442889593360089100) (lf 16443482325) (lf 16443482325)) (node (lf 2007251) (lf 1062952873400696874) (lf 2007251) (lf 2007251))) (node (node (lf 10182836929063844724740) (lf 3187075) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 2023615) (lf 1144046261780856944) (lf 2023615) (lf 2023615)) (node (lf 14967070931) (lf 8707745986390446866446) (lf 14967070931) (lf 14967070931)) (node (lf 17114816747) (lf 9445615774628938547260) (lf 17114816747) (lf 17114816747))) (node (node (lf 990878240020267148) (lf 109964250480692) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 139100905971869) (lf 12013830180) (lf 139100905971869) (lf 139100905971869)) (node (lf 55531981545509) (lf 9445615752638705991700) (lf 55531981545509) (lf 55531981545509)) (node (lf 70926621089857) (lf 1153052355081388112) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 11745419399) (lf 1117024662070427760) (lf 11745419399) (lf 11745419399)) (node (lf 1468229558381068294) (lf 135804584968272) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 139104396091621) (lf 122056126218266) (lf 139104396091621) (lf 139104396091621)) (lf 3326235))) (node (node (node (lf 1188972293469028356) (lf 3473751) (lf 1188972293469028356) (lf 1188972293469028356)) (node (lf 1450153) (lf 1008911880922071080) (lf 1450153) (lf 1450153)) (node (lf 14967038163) (lf 108861046964236) (lf 14967038163) (lf 14967038163)) (node (lf 8121131061) (lf 655402) (lf 8121131061) (lf 8121131061))) (node (node (lf 7822230220957683957892) (lf 123158389784600) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526453) (lf 135799081926668) (lf 12953526453) (lf 12953526453)) (node (lf 121510733455517) (lf 693635709294297108) (lf 121510733455517) (lf 121510733455517)) (node (lf 114852675792889672658419772) (lf 8117459212916736180292) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 52231030431759) (lf 963877535526600768) (lf 52231030431759) (lf 52231030431759)) (node (lf 12953575583) (lf 1466410) (lf 12953575583) (lf 12953575583)) (node (lf 1062975421309026468) (lf 130851816718356) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 141303956250849)) (node (node (lf 101166882300070) (lf 7084360455804573614104) (lf 101166882300070) (lf 101166882300070)) (node (lf 1794243) (lf 16577708126) (lf 1794243) (lf 1794243)) (node (lf 13503521126143666995246) (lf 792723699739787300) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3162411)))) (node (node (node (node (lf 1335429) (lf 3506487) (lf 1335429) (lf 1335429)) (node (lf 129754989887628) (lf 1080956280015552552) (lf 129754989887628) (lf 129754989887628)) (node (lf 5839151123) (lf 7231817308207136849932) (lf 5839151123) (lf 5839151123)) (node (lf 62129856716849) (lf 108862657576996) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1171471) (lf 3408231) (lf 1171471) (lf 1171471)) (node (lf 64325524299797) (lf 1144024269400817728) (lf 64325524299797) (lf 64325524299797)) (node (lf 15101239449) (lf 81373390077966) (lf 15101239449) (lf 15101239449)) (node (lf 974951) (lf 882802289357127728) (lf 974951) (lf 974951))) (node (node (lf 12416393365) (lf 131951865233419) (lf 12416393365) (lf 12416393365)) (node (lf 105016045559963) (lf 792714906264010772) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202833862815) (lf 882786895388819476) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445872513899808129212) (lf 9445804930211334963268) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 2886000675) (lf 139651399532555) (lf 2886000675) (lf 2886000675)) (node (lf 141300197695665) (lf 990895278289027123) (lf 141300197695665) (lf 141300197695665)) (node (lf 7315742763) (lf 7305703371390492999706) (lf 7315742763) (lf 7315742763)) (lf 3227913))) (node (node (node (lf 565253) (lf 3195205) (lf 565253) (lf 565253)) (node (lf 91277957943850287122169894) (lf 123158188490816) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12544308438262509879364) (lf 846753699786473484) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 958547) (lf 9445795905419894161444) (lf 958547) (lf 958547))) (node (node (lf 1812111379) (lf 3359091) (lf 1812111379) (lf 1812111379)) (node (lf 417831) (lf 1144030867007455316) (lf 417831) (lf 417831)) (node (lf 6241869907) (lf 1062927584633110542) (lf 6241869907) (lf 6241869907)) (node (lf 8523849851) (lf 8781641067768174051376) (lf 8523849851) (lf 8523849851))) (node (node (lf 8043618172539877081226) (lf 123156577148968) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115557187765) (lf 84667764465690) (lf 106115557187765) (lf 106115557187765)) (node (lf 6778806307) (lf 7231970434992514236436) (lf 6778806307) (lf 6778806307)) (node (lf 9445881518900173848766) (lf 14764703824) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 15369412773) (lf 138553498501131) (lf 15369412773) (lf 15369412773)) (node (lf 1459212463387459588) (lf 1112519962998456388) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 68727060930661) (lf 891797393983979546) (lf 68727060930661) (lf 68727060930661)) (lf 3490067))) (node (node (node (lf 188423) (lf 3244369) (lf 188423) (lf 188423)) (node (lf 1369129474381430824) (lf 1080989265364385892) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 16443416725) (lf 103363488743436) (lf 16443416725) (lf 16443416725)) (node (lf 2023603) (lf 999906875724562474) (lf 2023603) (lf 2023603))) (node (node (lf 10182981059645284720644) (lf 3416479) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9076653869361316282518) (lf 9298276037806919712880) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16846119067) (lf 999877188910710798) (lf 16846119067) (lf 16846119067)) (node (lf 16846119099) (lf 8781541995173441486908) (lf 16846119099) (lf 16846119099))) (node (node (lf 1302559) (lf 1116999922052169780) (lf 1302559) (lf 1302559)) (node (lf 4362592315) (lf 1062939679999754276) (lf 4362592315) (lf 4362592315)) (node (lf 64328208785445) (lf 8781541973183208931348) (lf 64328208785445) (lf 64328208785445)) (node (lf 141304359002337) (lf 140752253354076) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1384489) (lf 1144050657881211000) (lf 1384489) (lf 1384489)) (node (lf 8486430125394151096454) (lf 2023504) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1135039063399416036) (lf 130852219371546) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3277089))) (node (node (node (lf 145138219417604) (lf 3195229) (lf 145138219417604) (lf 145138219417604)) (node (lf 1974449) (lf 1080987067146436648) (lf 1974449) (lf 1974449)) (node (lf 14967038103) (lf 999876089399083020) (lf 14967038103) (lf 14967038103)) (node (lf 7852564565) (lf 14764703786) (lf 7852564565) (lf 7852564565))) (node (node (lf 5838659603) (lf 86871888125982) (lf 5838659603) (lf 5838659603)) (node (lf 12953526441) (lf 12013633548) (lf 12953526441) (lf 12953526441)) (node (lf 139103322218653) (lf 7305604288900155785236) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224768189) (lf 8781541999571487998020) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 122606218076303) (lf 1026927930309902400) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325179) (lf 135805524607018) (lf 17114325179) (lf 17114325179)) (node (lf 1892455) (lf 9445804903823055896596) (lf 1892455) (lf 1892455)) (lf 9482770506747171700928)) (node (node (lf 10994736874783047434250) (lf 9371810764144247308312) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1053962173398139018) (lf 15838666860) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 132507192058031) (lf 9445525689442251440164) (lf 132507192058031) (lf 132507192058031)) (lf 3326251))))))
set_option maxRecDepth 524288 in
private def p31185 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fde86387f6a1cf1ccc125860ca19f0c048678120864f0a4c1be8326a1cb1ae408f84b2a1c719b485d83bb07fd438684981928f9b1f3406c88d70f85437e1c78262a1bb1bcc7ae4423884619b2822c53120892306460864ea1b7026c52150d9809a050406380f6a1af026c52050d5862239da869c8b50f414346847885c915322a446c885c8f8b1e7403fc8d90f8901f603f800100f9433e16a83a08f3f1e7c464880893f30ed44fc8502a19b118422790baa1970e1415a49f988c2113c85e47c791921f1a4fbc9f7066627e2864c7cd218f235c41e487591a221d2192c293064943160c990c38f9a235c3ec508d8e624232860c5370a0d42fe43287e1906a1f8285ec3ff217716cc2d8866ca17314c428350b7871e065a85ac1e300f542ce0e090b185520b7a857c03107fd42b608a80f0a1571cc430650a98daa0c92853c3ff214b0eec33650a386220ce2415c8d91055428618083a0a13f1fdc46b8828a13b0aa407a509b82323562456c8ad067220be45a882e8f6320d43d8509988aa141284bc397032d42560cb9093916a1f7a848c7f711ae2012847c8d910fd423629a852aa117133c39885330a55422604680c71fa9421e12a80baa10b031c26d8138a10700e4049508183ca41fe20a826520fb202c431507b8d521a9429750798d521a942924669859e19a42c8507788ae1adc259507585320702839c03900f51f4e45a87d2a0e318c4306470b88fa149237fc6ff0e1619b27c1cf83012541be22e80f0a0db17142968884a0d70a5c14a80349f073e0c2e2506983ca06c2457c88d115e1712833c6e30b89202e446880aa0870114821506580aa118c1e44091810201040484fed83923dc204ac041012a3e0c2e1452d911a22ba294c52d07e614a239ec3f507f6149a191c6a506fe3fb215ac6a50e7906de1498343056e0ad41918053036e031c01a50638d7e1a743a385ed0e59418614880e705f60ada82fc0790f671ecc46b879a90b321641f7505d907e217282dc04520b3024c82bc40f20ab1ec441a886491c323243cf48cf919e2382829c8d91151414634486baa09f0de43b383a8863b0a2c18e504d85920b140c348e391c62382825c4c902e604aa824d041012520fe46c883ea08f3e243d35043a0860242822c4590a09410e1df90418f6220d4423503f909a23243db503d9112235c42d503b81aa0a8a411c8e310451ace34d86b2a0730404438503783a2164a407c2d502411e563ca880f054540d606a8d50a067040420b84749fd71a8c7f5500b8cee402a818c47d0a4d40be1828120a05b09e431e502b889219b27fcc2ff1ff1402e34d82e9201540a6331871ca04f1a8c1838feaa04b0e0c305502386f20e9235dc6a3060e1aea7cbc6a30d7521c634d86751f021ac44678870902b07ac1608f970fdd0cae1bf832a8f2f1e5c40a42a385120a8a810c6a50d9e1ce280fc443203b2334434c8df10d1406e1a59019850e0e9a7f8c6a71fe1405e13f821c919f238c46547f5917a1fd2195c08d05261b6c1954837906e23444675015850e0ea2809c68d0e390aee14882baa02302347fbc2931fed403e367871aa01b1fd445e88d2a0171ac415090099fde2332803c2070c7940161c28186831b116407b418983120b540c6500384fe18f2800c1951fff1ea47fec8d90fb53fee348871c90731e5c41c4ff986f20ea27fbc37306453fd643b88a1917a22827f9c6a30d0e3fc416386ba917f1a8c34582fd0d751e663cc88bf0c9d3fc62a285929fdf237c4074fed8db61cf240bc799102e0b023f9c8d10fe52276471889c9fd71a1435d48bb917a22ea7f4c66505bd3f9e045808901653f963678719041e1c727f1c2930d4a1b6c3364fe185220ad215cc29105710c6e145831a9fbf227447187ee9fbb238c4384fdb8d9e1cea7ecc1a303b93f5e42187c9916a1f227eac4d502711c8e14983250cb60b7a159c29105651c7e39186530e3d3f4e14986d506513f4634687211f9f19842ba4fcd85260c8a2bec68f0e4115de35381d50a9616421d5c5770caa15f21d3c3ab058a0e9a570cab115ae1d5c56d4adf95662b7c3a48ae09f970c140fb439b873e0e6c16f4fc988fa0f72455c8ab1083232442043a385a60e8a7e3c05107950f7e12082c11006234440d41f9876e0f7a0fac1f5058e07e27e2c1d90a8a16420ffc08703fd3f0e46b87f68f1b024c3d5878d10820f027e0c2f707493efe3d68fbd916a220a7ddc3af0aba0f027dcc3af0aba012c1e047fd8b561ff4019801f0352164c2b78607079e177c36c868f084a19b23fec1d503a6182a3c8c7910ff93ede2d583fe9f6b012c1d783c1036a3ece42287eb911a1faa7d8c4d70cd91fe646c87f89f5f08bc0514fad81463e167c287f89f57136c1ff40938102024a7d4c04b1f4f0794031807a9f4b169411581fe8147020c0514fa388e6193c4398fa191be2302424c8d710913e7e3f388d90f393e7630c85c29f37167c2e14f99858220347cbc8e3102d3e5608c81949f271fdc46b87a69f2301a40514f7f870a1b3c7bf4f8f810e028a7c6c7a71f17235c3d94f8991ae1f327c3c7cf1f0b23643da4f83915e22343d747e991921fa27c0c41708e53dfe352851f0ebe1cf27bec37f0db60c9a7bdc40b015d3de60ec85949eef14ec2b14f75813605727b9c2770443026c1104f718a761612356c69b0d59) (ReplayFast.packedGroup 6 0x58c05051c7817e03628e2c16f0141470e23b842ea38301a40b18f8d81423e3404951bf8b3217ac2e151bd8e22119428451bb8b563eae0468faaa37320ec28451b78a1204f48dac37d107546ce8cb866ca363017403c51af823201e28a9c5090aa2454a7c7c2291f1d0c663c8878e862f0c5c18c8fa081a306740d880d10f1546b62d5911ca35705cc05251a981de1a5c07851a78b5e16b433651a581de03c434b8fe0a3471a5415d51a187ae088c2bf860a89cf1b8c273513b8b4a067489d47b18f62216207cc0f90361467e87b866d0b5e0ffa8cec5a51039466e40e888aa3330ed41ff506f80aa41ba8cbc0c9085d42162b7908481f30a64079c0f9003a03ca1e2c5690ada0f1487b85090ba317441ff519589ba19b28c9c5df21db1c4438090f721da19b28c8c37b1075463e8788092a31b05cc050511780ae15bc88b518b87960f241ff85690ada109426c866ca3131c342ef48dd8f5e1e9c3c88f8b11b9461e21c83bea30b1ea484151838f0e459a8c0cfc322cd45fe02b856f079d1e0e8b783c68e831e143c186cf0e8145f61bf86db0e8145ee2a28590a2f3158c44a884ea08708e4821517788ba0f3a8bac7d307dd45ce89083bea2e316bc2d6916f8896116c336516d898604ba8b5c4bd09d145a63d88092a2cf1e9c04951658d1e1c728b1c8490f35458602680f6a2bf0f947e3515d8e6214928adcf8b014145663e987b90141455e05f812aa2ab1ed405051538dc6171a8a8c051222d453e37586230b9145360ce81fe9f57101c7d5514b8d2615d28a4c6eb0c4617128a3c47d07b545163fc80830b3e08a440e801503fd450e89083c0a28303c434a81bf05f63f8289fc1ff0ffe21627d7c05d1f5d44f6446889ea27708e40ff4245848a0c9289cc40500de44de11180aea26b068c01a5133898604b2898c4530cd944be02a83cea25b1714895c3ed09d544a62b585710cd9449e34385450ae9443e7c484c3221e04aa892c7e311c9448e21884e8a23f3e24261812f221f004c40c510d898602fc09750e7818e04e2854c05508c60f3a845c05d0141412e20183dca08701740515033880a01bc0574fed818e03c27e4c52b1f4b1b6c1bf83249f0308bc7c84f7182e62314475c00b0141237e02e87a71f16028a46ec0a3001a07fa46cc03922191ff61f987fc91af0204821478d808a1e32468c3af221d232620590e6918f1a8481948c5810a412a461c69f1fd923062008fc883fb021c0fe4203810e080a45ec69f1ee1161e34f85868b0b1a7c2c243bf875e0efa102c087040908060438200912f021c7d243c3875e0f0a1e0c3af078111c6350847088e71a8423948918d423e02357c69b0d5d1ac634d86b088eb1a8423a472f8d3a1cba396c69d0e5904c6042813082530214094412f810a04ba096c08502590f4e1d883d287af0ec41eb412b810a04aa052c08301490a8614482a0854b0a2415240a1810602821eac3b107a920ee14990a8906b101c84547bd90761ef23f1c8d10fc51e4e41a8792906720d441947ff906a1ffa3f6c8350fd91f5e41a87d68f9720d43e547bb906a1eea40ec8d91039005e46c80168fcf23643f340c39122030a43cc89110f121b6448886c834322f40d04895917a225a446c8df11811efe46f87be8f13237c3c4488991be237242bc8df1129209646f882490ab22344754831911a20c23c5c8c90f152136464884c9033235c40c478791ae1e1a429c8d71111193e463864e90a32314327484f9186193a1f7c85507dd207e42983ee903b21441f7481b90ae0fba40cc84f07dd0b0640f82c08fcb207416047e390360b023e0c819058106863f281a08f7f1f8c0d040c38f7e030a3dec7c101851e263de80c2802f1e2400b47938f26005a3c7c78f002d1e2e3c580168f0f1e1c00b4f9181063e42831c36f20c540de35390369fb71a947ed4fd5811a3f527e2c6a71f8904ee046813a826f023409b413d811a04f209fc08d027d0f8e1db83e287b70edc1ed4f7b81163dea057c08b015d1ce6352873886530a4c19447418d4a1d0239dc6a50e7504e60468138885f0ee421743c9876a0f2239fc6a50e7d033614b80cc856f0a4415b45938d4e164a7bcc6a71ef1165635385948b1f1a9c2c745918d4e16421f0c3b707c10f761db83dc8a9f0eec2a743c7876a0f1a1e7c3b5079d0f361da83cc87970ed41e541a9852a06a2242c6a9090919a61da911e8cbf197c3345065876a41923b5c76b204d3f1e1da8fc6a24320fc3ce511f80ae11842b883cea23b100c1ff50f789a643da88dc3b707ca4192818c401206144661f985048487090c7ec48b7911a22da88bc3b508aa0f3a04ac0810b3e025288ac7270bf1444e20591118492182a887c0450aba1e32886d07300f2442e1788814a2131b8c25d85029fbf3f7c0f551079156170a3d2c8350f494416346871aa2070ed422a80570791440637984eaa1ff018c83950fd8a6a1e0a7d0c2c10c9e3e8440c50fb8d1a1c8287cc17905bd43de268866ca1eb003403b5077a0ee19b2869c7910fa92086160883b10411f3e46c87ce8fbf434c3ef4ffd833221fe7fe887ea1e702ac30650f18f3a1ea646c87a8a1df06f40fa50ed87720ffa842c3b500ae0f2a76bc3971de53b3e76786eb1dad3df60469084916b0a4c7be4883910622d442150eb8db20ad2874c6f30b89431e6ba84391e2d)) (q (ReplayFast.packedGroup 6 0x9ec1d3533d82c604a299dc05301ea00bc0e0533982e6422a99bc7110e123daa99ac15101e54cce28f83850e7d4cc66598cd50aba33c274ec6250c423a72997d129265b015c1e7532b80ba4a5403d418d85220a5c0c65143890a0f9c2574107807e450c9934103820e040c01a53298e1215d2993c03f00f1417e02e905f01454586148829722c14c9601f803d16a14c8e387850aa643216c2094f719f123e2c7b8531f8fa6218298ec7eb03614c6e0858034a63316241f153178fa61eb4049531587f60fcc35386a50c214c4e61b855d19254c4682e841094b728bc51c833314b548e633b923891b7208c46d530f808a412682483bea61b0fec1f9930b8d4e1a94303530980ba01ea983c07103f13e1e02980ee8f1b0ebc3c648c59f0e2312930c05301e603c41489260a60b166440c515b80ba456c3d350718e6241c228cc15f08d61462981c15f0a4d4c06261812a9f7f02447df84e8a5ff103c42e883f230d4bf637584eaa5f712f440e52f99be249160439244a5ef122c1ee52f580d20f5a979c7270a2d443603483d481bb443406e833309d9455e2619156a5e30efc441c88309d14bbe15380eea5db167c10152eb8f52217420a52e980c60f52973c04501251f0e08c80bf01b21f0c7c59212909f009426a8149027a3f54283837d068e20ea3fac7f5109d4b960498c36a5c707642c852e1839e07ca96fc4db02751b4e01a906b03a60b7a368c6d10da60ffa907c055241d4b761b7872ca5b708ac10052d98d9e1d7c38c52d78cee1ac21a5c34b07494b5635f872c85db19ec176833520751d763ae83830c023f6a193c133064d4b4e3128410a5a3104494d80a2a57712f42755265810605cc264926501413eee3d587a910823eec95d83c0a59f133c20383fea59b49fc20852cb8a6e4a0a964d13d0b094b1e1478016a58b212447084bea587206445385c4a5830fd495fc73d0a4a0e1439d52bd833e07340ff52bb80c61e74425807900f60f5c7efc2f11fbd4ae64709248a56f44f446144bf80c612f425f52b5807e0ebc08c8091231e1eac46b800b00c223843e38841087a035c03e83c125670b940d782a103d61fd44085223a446439a958c53b02364aa60f592a90ac54abe8db8138a55b133c93d52ab89aa1412954c8570fe14a9e1fd8504906f1abc41b8398a54b14cc8ae51af807646ba951c44908ae469a898c46722614a8626d929f8282439a8aec40722b94a568ad879aa4f3130c2745183810206748c152578f161eaa8aacee107ce49e4028929524ae11742a88edb1d2e39540588cc9253e45041048daf1c0e058c01e819d211645543da87e723e94a7e0a08daf253b058c94bd297081d4a6e3dd8864a533206442d529790b63e2c84552959dc23b6c6a1929380c64a4601d91af251f238442f840ea51b02fc8aa47ed8fda22c2945c7a510c94a2600b92878f121f02942c063231f00e48c752838e1a140a940c19d036549fe426885ea4fb4344277527b8812149a93ccee118be49de01c9058a4eb21742075197a32e42ea82ad055012549ce261881ca4e33e2c402526f801a4902921c3b724851fde02587f71f7549b626d818ea4d706fc0795269907e0efa933c5ab0c1949963dd8858a4c705fc7be40ad87e602b4873514180a24502923c695248d498606282dea4bf0f0442288470fd61e940d9925d801a01ea92dc15f032549668ba812ea3ef088c8fb5257809a45da92ac3250dba0ffa7d9cfb303650d9e1b383dea4a71514336525189b2135c90c524f809615741e1524d8b3e2062925c0690141492601f83bf249601e225fc4c1097e00fc1ea807901fa4922925c431215949261df83c107aa0f5c21b853b1f454116267814f20894506063914121b1491e0df8fe0a48b167c40e520f88ba483a921c403217949062cf81fea47f04f48da8138a47748ec1df523d8872461c91dc88322d548e617486aea46f08e47c85233899e11f491983ff246b15241f1523388fa16441f1523190a621f2917c843108e1f243d2922ba4560362916c5070a0a1a3c368866ca457002c03c5229899e11f429883e30c061492913c50508620efa912c0bf23e10dfe36d837f0e75448602e8049235e44848c3522386fa04f28c3c049230d488644486f6a43f057c0ca51cf82de473a90ec4df09ba486290dc5b30b6245ba90cc5690ada19b27ced0531f39485e8b591c50f76221a90ac03b00ba46bc3cd8f8b2391484e0b1908aa4231154907c3e50791455604283b100d2058c00b9154a41b07542a581a8a41714c42814f9d8b323e72853c701234e429a904c68d0ae9481e17d82b68f971f2c443520588a2469a901c183030a0b7a900c43122d547fe0a291fd818e04f28fdc3ff027a1b7419251f9a30a1e728fbc15f015d47d605e801101ee0a640da51f3841602ea8f8c167099204aa8f7c5370a05463e8c791aea13b047c84e51ed8b4a07fa8f5c06b00da0b7a87cc17d21f146e606391b921cd132e26584cd23d3110c8f3c86d10a146e609e817d2371479620b853b0886478e2b1889510d53f7e0e48fdf1185478620b84730886477e4348872a3bb3e9429751db80aa11741e451d9904221ec2398891097e13a28ebd0c303294756261816322b204aa8e9d0bb1f55474608f811d05bd46b61db91aca39f47140ca91cda1261ee27f6c1451fd9472e03982dea393) (ReplayFast.packedGroup 6 0x409430353eb818e4dec01a53e9875e020c147828d00ba00fc208879310c94f9e147828927cb046406b5089828a42229f1c28d051241a29efc28b05124f7a9f0c4d324314f7e1c78336a7bb018c993520b899e482a9edc4d5029614229ecc40f263f4c7c91253d788020ffa937c85b1f1621743fc822924de3e3a9eac7e90ff503860708034a7a713cc1ff50b1a26a42c29e8c05d238942961dc90a4a36f053c06384d5236e4a7a363c5170a7a105c36391e88e7b0edc20284cf0a6211f41ff873d0a4a140c91481851fb54f3e0a093cd818e49229e5c14124c54f2603191aea17b01dc0d9c00d036513c61da844f09e242f29e3c06f11814f161d8860ea787147c15a517780aa45da805c4e91f7a402a9e0c11913c93ece7d983c0a77f079402e803d232201ea9dec05108aa0f229bcc16f097a4de28c8c79b1f163e3a307c4bd10310d1e1a391908c13183c1fa8608a0134eac8049238a4b3021418885a524b1481e0638136a26b0edc039913481d71a5c0759206a77707342f588bca77319cc9dbc2f30d5d4ed617986b2a767116415b53b1917618a241bc2eb0cee1d5c41b478f8fd61e3a9d7c6710d5d4eb633e82a2a75719dc15053a985ee4e9e3488fe0a74b0e0c39f53a38e921cbe35f872e9fcb1a147f2515ba2b6420a9d0cfc31f1208040fe83ed002204ba9cfc70f0a0d4e76365872ea3f300e402e91f900f54e6e1bb83a4a7330bf415b539785fa1a2c7f0539586aa1422417c82f0f5922a645485c4a7271fbc0328816a72306c47cf8076a71f0dec7e65379a6f2144a9c6c34f074d4e2e13082eb04c54e260ce88968e2b1c54336422180be08829c3c06f00694e167d7822f24e209829c1c66d21760eec967538182fa031c8fd52db8b4a4b6a884c0bf00fe1f3c41580d9025e0ce42189108a6eb4a2c20a479580c64dd21cac2d903e1034604380d085670bec1594389807a079420a885d10c6217c3f3880b11c209949ae807b00fa0e541c4800d00be018408c81b103661f043408794a6d701bc431936b116e0fb42fa51478802451a9bfc47d1d31447e04283110b4a447a9bed0d109d54a6694c840c80cb01940b480a0a52b4a5403c537b804e15dc0fc48b98ffe22e29bcc88f0f7602829bbc05d26eb10449b9d28b00f54dbe1b083de87d70fa400983eb26de0c443ea93718f22080a9b7c311025d4db60a19262a6d71014431885b116e214c28b851102be11ac05783e3044615fc2fd53698e4a17ea82fc23920bd4d9e0e485878a76161a995c16f26554d960b6908aa6c7102c037858903f14d8630b8412a15f023426f8321215d4d7e018813ca34316642d191788fa701a47c588492342028a1f7c0850b3e0c441f7881b0fa61e44097801125d94d761c78264a6b712f488053598c4a167c9abc4131152170a9aac03f077d4d4e02283bea66f14ec2ce913d11794c0e4248f8b00d24434050846b26054ad695e88bca51f018c1eb51cb9f320bb28b4c4eb223b45a4443500d819610ba460c3b707ca2302771c3b7118118fe26792ca86cf0d9c101444784b6065a220c4470c7e1102769c1011121338e03891ca98c30104407d2eb01251f760a492aa812f025c40787110d1e1a3434287dd1e2e30641e3803b07ca324c0498f350f5623843d3884900c60f5403c846b022a12ca3eeced318c2025c99b8711072604640cc80490fb61f743d488e1012646bc02e8c830162338a769cc61012e4cdc1c98ccb82320664849900a98c3025c38887151dc6012412a8119150a332c05892b518c13a6626784010a49306602883ce950b01744f3d28f00f108860308816812f1c4438a8eef0d0a1c54384868d0d1e1c443489337101e3a6404b866f13ce0e4c54283a7151a2ab4173911d054a06ac1104a858d0a1c54346868f0e221a4499b880f1d321c2404b83930cde279c12a933f04ee09a45468aad155229dc54282e7038e06bc4fdc1eb201a1ac24f3d33f072627ea04bc11513ce025c0a4814518320e4c0cc87db0f524b9c6a983cf006e024a04bced3022a025c0aa90a918da279c1c9901f833246143ed4097812e053c1e78d529da704544f3839303321f6c84987a910c24b9c2078d67029e320a4f3cd452152053c0a28ed318c236c497387ab0f5a1ea4470909310ba06640ca89e702be059c0b18eed199610247709327082a016c30d80af04923bd274cc80f0d221c4434784e3203e3a6288ecfef22394d4699f8a3ca5af105c221501f8d221a3c342866f14b2294c51782e91496125c52a8417203d447646692d6a01721842074e9981e635d24f3c3971d31203e3478691101e4cdc388868d0e121c5434289e693e7189c20a49f1876e44724f3c4ff09e61b8c4f349e9823206624f3c0f326a204644f489f113e60a244f38ee1081e217c470807d035e402a4f3c9e905d20e4c14e89eb074e09bc140825513ce27940e392d7201a07aa9a8cd45072614c46b38d71081e2174432882b0fc2065c0af81671a0e04ec9a7c30d06711ece02e908b0f664c9a407c4a9101d4d2e29d8fa0901f1c543848711266e13fc27985312696203a9a6d28b00f94d26037840507b9203e51e880f26920ddc8738f611bba059c504501fa03e4b5a9a5c3931ddd4d2618083a4a15f42bc09e534787ca0f1a9a2c61f0821203e180880f07494d0e80482a4a683064c0af8f7aa67f))) (q (q (ReplayFast.packedGroup 6 0x414c31283af010e08ac9fe9241040247b440e85c52716098c95e800d0d8a0d7c34f8419264e223408b87c08e53317ca0d8c28845b00fc9a2885d107e0f041df867f10be238442d884910c622dc30f93dd251e4ba42c085830ac6046c08b84171126226c41091a11fba1e6411685f90e5211caa39c03f08221e5442e885b10be078c41f884911c20efc1e0928f25d246bc33f88bd25ae51c643688a2a8df3ddc45e889d112551b630c8f4e8fef1fdca26546b8e4a1842a34c3530381519e2619304a8cb15747d9546386ee0d3c1d05461866a4022a2fc04b0aba441aa2ec291052a0702a2dc55d1bf551660a490c99b4e3b0474b90c91c95515e2cb85c4a1fb1cc487e507d882241f41304225844a089c3e05455828604f2a29c59927bd5146392877ea89f059c85b513d883a44f495a544d8b3e4532a25d3111f7151262cc9106a88f185c764544589860fbaa21c6211d95510630f8f68a87f022c0bf80c7027e40cc89a943d86f6093a8f6c5a523d950962918780a72b098c89cc15f227106160c2824b206542c604581452112031c07b817982f205f48584b11880a2c4212cc52d0b3e09647cd52c3817e0c4409447eb8dda171212cc7910fd64a0412c914ca29f188c1cb9425229d20b601f8531208a133c6ac8119258636fc05f88ad1c32493c218942d0a063b84371838f053a0cf406b87c7105922b68228d591b7e133c298840904263b84734838f0b3e0c4445691091e561f6c459819302be14ac41a87251e52186411585f8a58714c4204817f0fba42f4218924f1c3122c62cc8619258522b631186ed115a1712419c833116142f626d853104263f249fc47d58f9e1f9c8fa91f08fa3046491287d50fa21fac47090bca36f43640a084d5272a46daa1dc459042646daa1cc3ef1dc13f560128149014e3f52a1bc141009e46a47c380f10552113487c866d09be4a7a9fbd3f70a6e1bf4384902b0fb950d612581851ef550ce9e2887d26b53f6687c80ab1fb150c604284c3082650be982885aa85b14c426781530a09443e209910f10b550ae0a4942989aa142298fcd5f1e66371c98f84128f9b046491280bf0f99509e0b384c90a255096a128264a0db4d6c379906ca84b414c4035423871e0c4413193a11009209618e88250f815086063814101e1504e21c916aa7f3052426a813aa7ef05245eac53717a94f7e0428640a703136ca0952ef8a6e1f728ffd22d07fd47b611585f6a2af050490350c989920fba823c39704c921fe9ad887f216d2f965ea870921ed2f56283850b08ae43da5d5c4d527012e8e26a91fe96df0e4c0cb4b6d9cf60c446e84b6382ba504c0ad4b3f9c4a3d0c4008e72967305fc7bd8025027d2c4635386a900de0f8a441c4391106461a417c04506224fe223fd1872192455a0c1ce310872345a08ec51f0a4612ca089c06b030611fc062811d022520060ce91ec8c93177c1fd85028c83132440c4447897a169440c42bf823246bc00580d6857b13240b3812c84830a5c149813c825f2c440978241008a2e8c0494241808a024c3d4885d051a1ebc4188791025e111c27192ef057e0af414585b7105e07f49fe82411002222420786490c820a2c1448ee106760cdc1c986f4825f111c147828b008a024c3d38f89105e4fdc1f68597025e2d0c02280930f5221743d588410e2e4f6c21883c30aa2177c309841317b120be022809320ae2db2223cb39167e508402283af01020a3414780930f4e1e1c02d87a910ba1eb484987af10621e4441793df05160a340fe8bab0826057c223482f905e2d8a59fcb39042a011404987af0fd64f8c5aa4b39a5de011404987af0f5221745ea8b39041e2dbc8238b3e97ab023c05d942325de011404987af16de0ebc040828d051e1e9c3c3805b0f5221744298b9f081e2f945ea8249081618bc2d58f7b0c1a12f40af87250a2d2e7e204817f04d202ba5b7c8310f22192415f82bd0c820a2c14682890b6e2e7c5b7833b066e4ff40fe839304821bd44448800a847083c5c44ba38f5e20c49ef8ba2a837031c0a18053055a03da8cac4df23292eae145828d112e07f4a0d8baaa8433b84417d2e7105e4f7aa0fc15f216d507698883bea837088c7bd4b399672411c5c153f785160a3402293f6a833023c05d5381811642240a29380a82f3ef495d54158ffe2192a09c0c7027d504634a8fe0a81f194c3308578967f103c59f540da7fa2db2a05c61b082546063c3879a97cb01145b6918117c950261e0905da0ba103a588d2ef162146068c093fc9f67012c7d951838086460a887c085221d20de12e8836a283450460c519d810e4672914c40124514f9e01d93e6a7c700f49f1500985d240229d7c751275d0fae00a83ea8f8700ec3e1434b85ee0d2a061c28f01851ef614787bc83430a340d047bf851a1efa3c4c28f0f114eae17493aaa7470d949d1539d86d64e7298cc4032631470e26b91c2a20f441c1e05407881206141c180aea7530d349d4540580a20f22a01c6870d7550062d28202a7ff4fd420853fd8b4a4fca9fdc4d513e14fe62d293f781263e4c10153f5a0ba0f029f9c28b051a080a9f8c2f707514fbe38b93daa7db12f4289503d8dba16d22f8c8530a2d179e25e85e70be2104c81e8516a5df0ebc041805d24ad45b608f92eea08f4b9c823828f051645b292bc28f051a011492b92e6a04b) (ReplayFast.packedGroup 6 0x7a60f28e3882f307ec3128179178610545e2885d211e414c109862503d12fbe312935c978b189420a8625007e167c88385530ab22174431885f101622dc470889b0c4a2174109905316f243747784bc383f6189420a817903f62e9e1098ba710ba20fc9aa843110ca1f8442f88e120a6216c31283af178a2f0c1098d2b208a50ec7428d99289e39625e2c625235e00247448599260a12ec2e286e3013614225e1c5991a4e053c2e286e32896142c25d8537260a18e448f4ba78c4a217401f883f0782154c9aa867f086221943f0885f11c2218c45b880b0ff20ebc5d382571a5218948298b790dc6167c043883f26aa10c41d7881d0976140c44d85371a8e1bb46bf4257823246bc03e800d2482088c12b925b20652e9e312885d20a62de4371859f010e00fc41f83c10aa64d5433f843110be238443188b71016138c1d78d29103a226c25d8ba90a0614242988149263d05e60fd8625082a2e9c312885d211e414c109817903d339548968e7e82e305c428b4179807e217441f83c10aa24d5421888650fc2218c4059053174e1784312804f075e022c043859f16f208941db806f20d607a45e1817925f61bcc7754179809e0edc045806f20d618947728f591ada437ca2782231baa40cc063817921b12f0e03786e3081611f40c283e3263216345e191490de63bcc6a1853522ba044c26b84d905be19b415486b90d312f0e7728d6d0dda044c7af82df0a6a4392112c62510ba414c5bc859f010e00fc41f83c10aa64d5433f83af044a207427286c308322ea45e18bc523d107a6312885d20a62de401f883f0782154c9aa867f10be23843fc92ff023246bc21a8bf317de01f4006805f03d10896312885d20a62de401f883f0782154c9aa867f10be23843fc92ff023246bc21a8ba9178601f4006805f178a07a60f4924125da0894362888c974f18945d384149a8b4fec2d893f6974f084c1d7885d10ca20fc3f0935508622acc5d38d451afa349ca1d8e81289e36526bec85d0c4a34a4109885d1a8a18948298b790dda21943f08d6f1af2513c29b87dd1a0935163128d431caa34a682980870b3e2de440e86e30976512a5d4c06328e52e9e42e883f26aa10c48298625099e14c482285030dc62de46934b7d80c64cda5bcc59f0b892ace42e88650fc2217c470886310161fe43128119235e01f4006805b13fa51f472a49fda482088c12b93408f27133c29885030dc651e40199457259d07ee0fd89fd156651043c9821310ba20fc9aa843110ca1f84431880b10b6013c5bc8b7d1a522e9c1c7938b071e3a0ca27941f1b2d2e9e1d78ee71dda395c223c087088d2df677a8f671af60e3ca27941f1bc52de63c98213007e217441f83c126aa19fc43287e110be238442d884910c6202c0278d7d035634a45d3838f27162df45bc822d216e4e547384ba783560ebc5d38ee71cae2ea404385a5045a207476e84bb098650fc6d84d299a5235126bec1ab1dea0e3c85b815f04c6190c11190331e7534a61c7938b1a5127f64fe8ab3a68a3da24fed441007e217441f83c10aa24d5433f843110ca1f8442f88e110c6202c3fc87cf00fe216c10984e3075e521c7478d7d0e860e5c31c83a715562a74253848f09522acc55389fd05ea1ac480e92d69afb084ca458d7d236e52041c7944f04c6378c1158d96a9033bd472b85a52901522e7b38eed1d0652261c7938a9d1f084c08c91af001a5224912948b0fba14dc31c83a71d1e0e5c4fe84a915393a3e7b788971d1d522e6f188971b2d52267b388971d05521e109804f011610242678531208a140c3ee922928f235ec6a28d071a5208aca11547982320afc03e829903be0702914c033034a0ffc36885b49afb35146b88d7d289e14dc3ee8d0683f707ec9149479081d5216218933aa90711dc8ae54798c4e00fc0d585e110b6212442f88e110ba20fc1e093550cfe190c21888650fc21e4c0278f6b04263bbc1c7889328f23d82449c7310a6a224a914d229082951fe9ca90b6a45348a43c9885d107e4d5421888650fc2013c1098f611dde0e3ca3cd44f1aea3774a0fc141018e42b40cc5229a4521d0c1cb8213074e1c7c7778f5b0c7a1bbc55a522990ba20fc9aa803f078219fc43287e110be238442d88490bc206ac10986431ed61cc429a8eef11273cd423e941f0a511e4e97f8f5a83f707ec207464d862228d2113c3b7245107ee109803f075e217442d885f10ca20fc47087e126aa0f0421881fb044e51e46ba91b7208a3d84a278ddc8c87018c947807b0ac7078ca374227823201f412e819883f700fc42e883f07824d5442d821303560ebca3f94791d0e0e3c218886510b6218c40584e3010e4d7413181e9044e35d48db90452906021c33f85a703f6158c449889910da110c321864d083608843c954839ec219046ee54798cfe10c442984e3174e351472b8ba9236e36c4a4085a70b524114a3c8eeca90346dc6d880870c824114776547f90ca1f8442f88e110c6202c08c91af00b63bbca3ec38f0326057c7bd822304c5519e0429466a8f701bc23e83e2a8f3509ca3bc41723cf479c96b54758b321712896c6f32259512e0a78508a71708ac1315229a4524b3a069c0d30f0d47f60a091fca66f00fc42e885b10be20fc42488e126aa0f0494792e900f619fc0e48417266d4af6312944a9137166441f93550ff2)) (q (ReplayFast.packedGroup 6 0x1024027803f075e022c42e885f00fe20fc4709355078210c42a885590aa61f74281922928f234ec68d8b1d163e33e4265919c871305e444983890b7300fca2d9408871305e4449875b07120ebc7608ebd1c96103c25e924510b90e260bc88930eb60e24588806f075e022c10983b7009e41ac8648e971a8a0524a218ecb074e18f41c98a40871317841c4840f10ba20fc7dc85b91be90e262f081ab0712103c1d7885d0b723aac7228ea9097a49122dcc03f10ba20fc1e0885f11c2216c4248063251e4f747ef807a871317842078213007e0ebc42e885b10be20fc4709355078210c41c486210b721fac7628eb127be018c6d591af287634f21c4c85d107e4d542188213075e0e243c987eb8a6e1f74864479390b6212442e905304261e4c9748e451d2a1fac7584793807e217441f83c10aa615649aa843110b6212427183af0d42105c3c98b2925ae219c436889d16ce391494788c30f292d9e829859f248a12ec2638257163a2142594c85d10be2384829821302324f747228e950fd7167c3f5479390ba20fc9aa843110be238482983af1d622e54726806316fa49148d784bb04ae34f21c4c3891d551d6e44981790eb61e4c01f840b08fa516c1e0884110be2ca439885350a5245741fd84150c2643ca594d45b0782210442f944308291e4e3c9840f0bc22174594883f1f7237923c9c5e10a1a2d9c04590450f2614342f08b730c2610441c48eac96e714c4267915d08ee1aa4398887717162dae37e870927052d9e310841510ba0e2441f8fb91be91e4e6ff8eb11a7a15740318119020d1d6e44981790eb61e4a5afd2ff1d791d6e045806f044e013c1db906b16220ebc75e8e4b25fe103c69c885d0eb620fc92282a926aa130c21890d91b4d1e4e44981790f2617842078e4b1653217c4708b2910ba14341d7924516be34c475484c32796367a5afc59f007e217441f83c126aa217c470885b10921fe4974928f27ba03f45aec8911fea4ad2594d2ff02324f747544793809e022c8228b290a1a00fc2f08621082a507442e885f071210c4829807f107e238469883c10aa21e4a594d0451a723ab4267853104260464594841127ba1e743cd87cf107e21249aa92e9086211ac3ee915d255a36ac7268e9d02be4b0a594c11910be23849ee8eac95671b7419449fd82ce132428b489b8b064ac2449c1791d8d21de281848b0ef91d6e037840b030a11f408982df08e316341f1422586220af20fdc0c7031507a606491c28343053c282417982f2300495e8b5b02f2300431281a1082a1894588803f10ba218c42f908f20a620fc40588b711c24d541e0867f0aa607a489681fb113608920fdcb1103d2217484790530c4a44b40fd822584262d9a0fdcb11044907a65e389fd16e506860bc8c010c4a10440d085e1174d06863128b110426104442e883f26aa10c427183af17522f345b58ab31a522ca20bcc17903d207ec31281a1082a4af401f885d107e4d541e0867f0aa61d6c84790530c4a44b46f8843320a618941d780870b3e2de497d91490dce38d41e8847d03062d645aa8e071c7a21440a6853510f211c452a475ba57a38c20d0c17903f6189420a817903d207ec0d0803f10ba20fc1e0855326aa19fc42f88e110c622dc4059053211e216c95e8877113637a42f092bd0c4a018c8d78ded225a342c02683af1bce1d6c0a693cc90ef217495e83af10ee387470d84bd248a37a243bc85d257a18941d783891752078e25e92f8834307ec01f885d107e0f042a993550cfe217c4708863116e202c95e8893113637a442e8863101622dc42f88e1007e20fc1e0855326aa19fc44d85e10a1a216c42492bd0c4a0ef41d780630f2a4f7497491af03c6045c20b91e1112250c443b887303421e243c583e70c6e265a449c50d257a189470f8389807e217441f83c126aa217c470885b10921e549ee92e9251e08b608b88911fea230a0fdc40f007e217442f88650fce20fc47087e126aa07ec71c81e500fa01ec08a8119001a002c11683891aea1f3c3f384311ec206c414c90d923e237721c4c1e526aa10c401f81b10532189c1e88d7528823dac0798893029a3bba116c7e727c62ffc1c441fb90be23840fd8fa91e6907a60f48625045a10523adcdef1be6514c6c04257a0ce512a116c17903d221743fc885f11c221943f0822d04ae4af46f8885d107e4d5421892bd075e18946948d1684af4af412b8df08e7b48946c34643899e101403783b7011611f4298873d24663a64956850305b20b1c3ad8121023908b60f492bd02f208b43218de9007e217441f83c126aa19fc218885f11c2216c42492bd0c4a138c1d78ba925d24f742cc811723c24f7c68591b71b01190e116885f11c24af408c93dd1bd108b642e883f26aa10c495e84e3075e08b432189fd807e217441f83c10aa64d5433f885f11c2218c45b880b0c4a226c5d446438c4a34a4688422d90ba21943f0885f11c21fe495e8119235e4f7403e800d00b627f444b8e2283d305e40f441fb807e217441f83c126aa19fc42f88e110b621245ae8b5f1c4208b432141e9881e00fc42e883f26aa10c40fd8d750436217c470885d0fce054c5e2862703d201f403d8115001a2f0a5e2c85f11c2218c405885d0fce07a403e807b04ca04540068397178703cc14c83550362142c29b8e3e83f7217c470811900fa) (ReplayFast.packedGroup 6 0x131629a915c888702040319305231e132a14dc0810c1e20645e184c5111a1e643f88867088604648c782bf00fa018414d81eaa17b3ffc0494dff8952142a154c2a9023e37fa85ac31125da004409450b1a30a2172856c6ed07260cf284ec621082941d626d85352061419e0828120a09313841ff4fd7888e459a4fdc2f313f522ae1e088ab1fad0da62ae8368a057157471e501da106505c3d64ffd917e07027ecc6151ea1120e671848307c53f5e2cc86150b813eee02e92949f671a943044fa3a85e4d8200fc02f003e03da7c3c61528e93d9e84190f123613b1676290829e7b217477ad0531dd93b1602e87a70f563e2c47080a101463b1403c4eed8b32185c2e24ee78b32185c2e148dd91ba024a76ec43124d11cce12387330c113b1607d836d0476236275dc0451f753ac618893a122cd3a761db89f10c1a4b3c26990ca9d37140c74ac45720553a3e03783dc9d07059c84b4e59808a140c21890489caf1a7434f85f49c9b13540a585069c7f051426a91b89c3b0514a144e1b8c2e51226ffc04507824d4c2a894849beb185c98840f9801a03e26f9c31127412ce626d8b389b6305442854dab828a498a6cdc1512645132e26184ca9afb358c9ef8d0083f74f7c6e640c5818a07ea061c0c310a134a66948d649a8b0c3c7d040d381a601e269ec053213934a69428f249a23131c3cc4d0ba1f240ca5f9d31723e12f3e1cb8198978f0eec0d28034978b15747144bc38b46131c40c4ba98d1a15ea467c8cf0e592e9e0bf8154972b0bdc16f4b7d892e0f8a5b6c31125b52d9e2cc85f696bf11ac0af93ec93db0aa4079475b810a130c3ad48b3903a22ca4f5c087249922c69228c46845b018c11648ad91c23ea2116c03f045a01ea2d0d2d728e2230a116d2e907ae08b49ee424f8b4246820bcc375049d03660bc80d901751fae01f8119053a27ac7da40d981b23ada1b4c3c11156171a0cdc19b20e908860af908882d70894861944e81b33d34458816b01b23d3401f82131dc20da43ce87a1211e20ac41f9093077e10c43f5822111590c5630c938a818347c415e8315018247a2456c38f1e7a1bcc19e83391cea0a6418890d91b951fae01f883f077e10c43e78ee1071e01340a7943b1e8e37340b389ed23e10da606c8f4d02d6084c770838f007e0da47a387eb115a04545af8e7326b61bcc91d8885086220c419e829921b236425afc7eb1dc20ebc043859f16be12f49ad881910f92d7e2cf8087009a00fc1d78bd3179e3724063814101e23e1c21882a9077e20f45b38f2100c601ec0ef8b5e96cf031c026808b076e01bc89a8035034a50da5afc849179e2f4c79083d7103215fc25d90e721f201b47ec48ad871e3cfc43fcffd26b51fae77081670fd621fc73947eb9dc20ebca228f3e86d33b84026803f08b2053ca1d8f471b9a0e3c0b384c916da045407880bd02563e243ec90b682d703647a68b671dc23d343f58b5f02d61e748478221a6b63cfa0b5cb5f071e3d34456803f16fa2cac5968d6126b61bcc4428887247620c43f08437067a0ce485b819906d205ac08d82a5101a088485a881696fb2d7c91e8f3e8fd73b843f587a1212635945b9c38f13d11fae7a387eb1ac92db60b380790326002c3ed87cf23e11fae770838f007e04643218dcd02921fac3ee8431077e3f5c9154b67915a084c7144b5f9e7a224c6b147df8fbe06624f6c193017a42b24f5c01101ad1fae29b83a726a212a44f5464382ce431491240d99e9a22b420480d90c8636140bf84db2796344c08c88931c4a14c40a487dd0a4e122424689ec8c87036432193cb1b99190e7a680d90c861faa423c3af109212fc40c47eb9e7e1e964498d648c8700fc8228b5f1086211c3e487a50fd6340408c91af0c8648aa3f5c4090fd52d7e298803f077e10c43ee8dcc81b33d3406c88b1915a38a206ccf4d01b2084c26183af287239da06ccf4d01b23cfa416c59910390366456904501b220b468948ad807e3ee42ae81e5108e3ecc3d2925c905b046441688470f4a01f40f28e28905b3ee4714412590a221e476940d99aca048c01f8119017e049442188470f921e9406c91af0c8710c40318b5f0c8622b2092c11904263b841c781230a62133c042803f075e0efc21885030dc62d9c321882d00c646bc3ce87a12212424c5b68193024a22c25b3c11904263b841c781230a622d7c8d7879d21aa44225afc08b00b6018c11388ac965310dc2198fa2912700fc08c9187087248ba3f5c17f21791e4e3bd83a68eb71bcc45845b986f21cfa226c07900f604540ef933a83d311340f4438980a642c20bcc0bb02f2224c2dc817911260e243ad804f075e022c207885d10b6217c3c9908f107e23849aa84310fd6185c2cc8b5f16522d9c10980c702824364924916105520024031930509764a7c09e817d064a196c87c91351d523aac8368e9496cf34d469b84471a352ca62cc82131652519c6d2935b1b352ca675d93df1b451fae75f8ec326b6084c74d4793912605e41c4875b075e217442d885f20a620fc470935508623b2430b8599163e1e4c3f54b1f8292135483385088fd7166430b90530fd6095c25d9305248a02146c547eb9a6e4f7c67c47938b32185c10991af0012171498286e309765164284475b8eb6103c42e90531d92185c2cc82131d2e43a475e475b881e411429884cf09c6)))) (q (q (q (ReplayFast.packedGroup 6 0x3cf630b86f31e7a1032934c06308224a2c8d7525d8abe155c265439f873e1e1292dd1e9282a103a57ac72b1c150c4e0588af506263202224c0cb0891091e1728246a49b05fc057431395ea0c4a1fac3f50a6211dc95f43c387861eaa91ec7a70f5646ce424881911c2210425f44c7898e11ca7d0c85d10b6217c40c883f2589396626d817f24f535f63198bd09a8b032c8e14d239bea324a5e8c5370e1a192495185de95eb018c93b9291182d2bc622a85370c661c34965864909a24f82517c167244a13248d94833853a1bb4419484d91c246ba417c29d145d1e2690591c30e091cae05880c39e0a4324061882f17a232020b8c41f0f1221cc3e084730e5612f40b847ff9dc231f406783b11886021c2d28d230f3620f442684c3062221643ff91e8909b2bd4578881f80960efc21983c10aae157c0ce85a5010e018c1d8807900f6046c08b81e1109a1fec40f91e909823512426c3bf086616940438063076221343c584bf0f1244fc11b87c09a47310c2d280871dc231f41d88fc3088e206488f91e918fe12ec611830d02fe2d8c93140ff81fe2ca25e8c0cf1afa2cfe097808100c6033c02583b1167e420c3d387ab0f1a235c424885311c221042af855708664a3c974807900f61a7c6914b3f825e08ce5e8808100c6012c1d885e11ce616940ce930f01261ebc3d387ab0f22212440c878711c2210459f91e9251e4ba420c80ff00f20f0411b82330d9a160408d855f1f4135f6040806300960ec45f08be31e82420c3c688d70f4e1eac2af85570866212442988e110824a3c974807900f6348e42384bf0bde045c0d685a316521e1c32787bd02ce145a417c0c31e0a4324060820f00c6012c641841b81020ec473c80930b4a06743d787a70f221e1c40c91e9024e0c345d18dce8183138c067841b1dc2138c0678c8100c6012c1d88081025e235c973878d0f4e1eac2af85571f122124470928f25d201e403d869f0181106e770806300960ec45f08be3190648ac04087a70f56235c3c68f89109223842af855725d201e403d80c1882e4b5c08b81ad10de47843c380c10f79030e78280c3062630444498c7c86274a146b240c39e0a4324031923d0186348c64085a50e2e012c1d89285261e024c21887a727b639646be40c39a463204770819d00c60ec40979183210620bc3c688d7250a106c3d787a70abe155c5968791109247a4974831301fe030a691cc43250a348a91ecc83231e359a91dc17f2701432678290c902c202c461851bf862247a2864cf0501623ee441e884921924a3a8dac4c325f943267dc88450a5a05842ae91bf236942b637690c8906742b441985c889df1bcc27747eb9f72210c3e4855d0fd54496223887d25750e361c69124a45f42fc0ca4bf3a23e216a320c5a518811796264816701022fcc04980130f4e1ea4429864110ba145c2f28412a457010c0494a3194be287c0d78a30a453011c06bc29d01ad47a60ce9400a3730a740da4b338fce1f6a598cb3316620b7a6facdf51f7146d63fb8c42a3671f3c4458516a34b19740d443c390820f0a8d0c105234940a632b9028a30b1aa42594e59899e1c5c2988e58a213214c9f6510790c622dc2fa50f388b24b2a7c9c7171c991c567c988008e0b1c1438a4fe98cb63fa2872c4471d0d4376094812d00220fb410150cb80ba46ba864c39306714316936813ca1870d4c07a4449889210ba0f7c4cf206107b60f781ed05bd23ae0b188eb2601366e22c8d9a8da73bc430d8ef283af1b4c0eb82de84a70b1c12950b3835a0712516c3351459094e16282528e0346f4284870123653d9e3f381b09d8b06744174ebb8dde4aea1becba321120df41078325107616bc2ef453f87f614220e2c1c50a7e4aa269ed21326ca4a1a694c16326012a0653f8a810e9e29da5cac16f24952d760a190e691a3057c92547f59f2217ac97a444380d24bd4886923700ca47145ae402780a65174013806b21650ac68448ba3236a3872154c0fd23c10a6e1488b94848f1fd40f54161a4ee09540228bdd17b2234404987ab0f5a23843e39093048e338473b829b0b3e3d3c154824902c234a46b290330232463c15f815f00fa064c02f806105ca4dba0b0c24719c20a6c7a78249008a234471480930f56238473b859f05521e9c7c487af0f224c3c2188bd917ba09541038ee102c2373415890331d763c92158c0c71e9e23447148bdf17b6095475d8d3d1e4a090c87c4161a16a0c441b6816125da00340cf88d88537011446880930f5623843e38e7717b22f7412a8599055208dc119829b1aca04648c782bf00fa017c172881485370114468878d1c52024c3d588e10f8e091c6708e770b320aa411188410f4e4c3c2a9855917b22f7412a8081075e081c77082b11b9a0a6c81990891e4a211c79f429b97b22f740bf829b1e8d0ac604987a71f121ebc3c88bd917ba42d4221815f20663c92154c0930f5623843d787911c522f645ee8255040207fc006819f00f2045c10388d9061e3b82123c04501261eac42088e10f4e3e2c3d78831261e10c43c6855111a238a45ec8bdf17ba2f6c12a808f00ba3b147b38ebb231e47148398f4f022a3c946b28f4703be4cec201847d03d20aa4103829905623b8485d90ad1ea218c439885350c0e18348ae8e9903b2091c26d815b24c1090e03781ed0b1a090a3f8c08f0165) (ReplayFast.packedGroup 6 0x160e01c80930b0614dc7ec41fb9e8e07ec1d7801323e236d2395c1450a161b8c7c145838f4e16642c18dcd1e8e3c141d793de8b07116403cc1452555018603080c100f2144e2658c76889b4bac841406180de0184460844c84e709cc819444d889a01e4030806f080a185c2db808b07ca3a3c0fc846b0afe132c60a841326d61c9c431885b183a22dc4298b67044640cc0af851327da12ec609919908aa440c29b8549078e4ca428144cba1624d82226c06100f20464037840507ca07e42bf843d8c2e4d8443188650fc222dc0ca913916cd01e603c8d6488371e64433844480f303047928c81083601bc03088c11e8e01e479f441b9902046403085e101221eb4849841a886b15242c8441b80de101422a83e5078e07e47e282bfa43e40ca123c6950cd901e604887a701021664307800f231d01860308d5100c2106c30b8c6118d5018620d86170b3216dc12a83af007e05846918411182e2c0442e885f023220fc470807926aa0f04004843d086a154c40e86170822217c470885d00fe414c03086c31dd901868d78061023201f415f93e7048d106e640831382c23c120b8c4790891030e40e9274818302c406192770182030c0318313019e11348bb856f083630dc01e8b011912103c42e885b10be212442988e1251e4ba403d80790b06079c08b8171188d106e1e891770ada15a42b7805500c60954045906508c630dc01e8aff160643dc8798c972816217c43288e10fc201e408a8fed185211bc20d8c8f22aa059c5b7446f8116429a226c0c101860c4c1d8844d081e216c6498c8928ce30a479e8c5f0286498c6478447188d11368548551089a312420fc599083d113664985a5083f185c9ab40c181860304100d27718d5030e73b831304aa0804640820f019e030c770441b876a054438b906508c642a41e2830f87e61422119c56f22ed080606083130402081c57a8c811e9a00e42d2808700c60ec404987af0f4e14b43c88819097608cc187844709863d1c9b68dcc861f12ec0438e25033a47a43c3830d017a049ca2a8dc8846705442319153215108061898ee11902095406780c3a1061ebc3c8940d21061eac47087a710921ebc3c88039010e018c1d880c325d20f5c87f8079033a20048f486a10b06079c08b8787046e0c4420f928681871694031803921061ebc3d387ab0f22212447093f3251e01e434f8583022e236411b830f04010306058803f018641640608c46838b4c4c1e040c3807e0ef403183b104aa0714061816111ae4b9c3c687a70f5619fc42488e1251e41cc03c85830b02046c95692a8838b030401f8063076209540d581c50b6e310c46b92e70f1a1e9c3d5867f109223849479073113601e20e2c0c11886058473c40c18162030418981c5041e081c119905b0b4a021c1d8841b081e217442d885f20a62074470883f0b4a021c57b441b986637d46454233840e00fc82c905d26aa00fc1e0867f09c6169404380cf0762386c61c8b05160e06748ba85571856132c8ce913f1096217494785eb0821071606085a5010e0ef418983b1089a030c20d8161038a08cc841812f167e1e9c3d58b532365106e18980c1089a083c20d40c3818630c220dc03f077a018c189846f02c2106c715446fa192320a226c0631902420c82082ad007e0f041df85510862113487892e684670ec46418be117c648f484140c1816203020e2c72b1c49030618982550182211c119905b0b4a021c0e28c5d15d22bac93d840e838b033c8f385b70b4a021c237840f038a217442d885f0ff220fc424911f11c24ff4947869f103d11be06783b118662bec57c87bd184a11bc643817f1a224e023dec5a5010e00fc8f1446f833a1694043803f00c60ec4a04840f0abe155c42e885b107e207400b884917864d5420c92e90c9e11bc3de42338b4a021c03183b10ffe420c92b87a70f56212440c88e110824a3c34f84bf046638923ffc7ff1861211e060831315e6416c0d585a5010e033c12a91e70b6e32240e2c03f00c60ec4207885d10b6217c41f884911c24d541e0928f27ba01ec21b869f0236211c0e292c6a3cf169404383b123ce103c42e885b10be414c41f881d11c22bde9aa84e51dda2bda8f3ce1b19152bde5828b07108d2bce0d585a5010e018c18980cf076232040b0925711ae4b9c3c687a70f5619fc42488e110824a3c974869f0b02211c57b40c186262bcc06051e3862247a43fd87911082206c9aa925d078145d65d18d11861a496a579c03f20b2317c57f8e3f01162bcc68890a78812133c2989079214d34462d28087076230a41889175191d2bce06784e31c36324a060c4e30b4a021c01f80630626033c1d88af30182495c46b92e70f1a1e9c3d5867f10922064470928f25d2106403c869f0b024b5c08b88671a224782060c3bd062630c486480c095e74a540d584e30626033c1d88af311ae4b9c3c687a70cfe212494792e90b022bde8f192d695e7479c77085a5010e0ec40458c8315ee2bcc611831122ea31fc20490a7899e11640f4920b0e22429a71fc4591c7d45d6264917505794ab61de872aa3cf11641584e1b8b4a021c01f83b10c2e386c9b085590aa62174431885b20a61fe441f882d116e212477693fd26aa395c97486c30832479a94ac161190105c61d88087033a467400b84c3051e05c293dc85d10b6217c41f88e1108d)) (q (ReplayFast.packedGroup 6 0x2c965928e31012630dc10c809b16a21c345a74b51899e42e25a7ce071c7a0e4c0448e2904224cfc6fd89110c4e0b3431d8a40964b4b9471482190422381c6fd838f01721f6c6658d168fb71f6c5924b4d871e37ea5a3c61f16433e2c99047db9c521f6c6599275045b2c8411647db82c642dc3ed87d911d71f3c7c588ea90ef14cc267915d0e6211dc5b58876968b230400c9210968305fc2954b3f87ca387a59ed0cd15e92cee2098e28966b14d41d34b318c4a104c42e908f20a644b2597ce2904aa38e43129359082615449378fc7196603647084b25a796361a590c4c3010a20fc8478b5516b201bc4608e11075e4d5401f83c1086610dc2758b1310392c6e05880d8962714f42de86c122f108b62868e2916aa2d6470f8b13081e021426183b1103a216c424928f0a824ba442f88e100c620fc84791af09d613a436084170cf61e644338445007e08b41e04b139c3e130c1d8919d1be1288e04d8a228a9707542a58592960f058c9254b05a256171a57fc75328c10a9617380d505492bee34f853b256d2be657c8aad0e9e2b6a57cc7570e962ac257bc4a125ed2bd61da92ce95d71b2c18d442b880e4232085c42b02160332574c537273d28460c68bb093ef4b34947490380de10140fc48ff9f0a200247dd3450c3e217440787f9000e225a079c45901e5226e1058578859f101c8554297a68a4a6c7d7429581160a5414b83b7270d0b362d592ce83e34244130418d831a421c0c6889b13ee095405c809b011202641208ae905860b3c0f882cd03ca284410c83a111fe240c59d838f11f523fe12a82cd05860e845b2838f11fd28460c6889b13ee095405c809b011202641208ae903ca4c94148829701b22eec575862522c203bc3ca848d175a128c9a44903831a226c4fb82550172026c044809904822ba40f2932505860b3c0f882cd052a0a5c1d08af5120600d403780a91422285c5cd825b0f292bd61498af386222852574c255059a0b0c1498b51166a036410c83a1169e2ba45a6424185260a5c09b8241014e0fdc8354aeb85a20b0c09082cf04aa07c45a88b2503ca4f024fbc89b0112063412a804f042627dc83580b9014e095416682c307420a4c14b8217013603645b4813717322cf4574c38f0c9927de0c682131136085c12a82cd05860e8404d80b901b22e641c789109137226c10989f694bf026c4f24a4384aa02e251ac6250f2927de46b805b16ae06344f1c1e5007a4dcc207489b974a06344f18255059a0b0c1d0805111ae02e40538a350436026c44d818d0c4a0e3c161829505a20a4c148812108262174431905310164d740ef81c10aa217249ac89f702322c6a51ac38f16f6026c1498297026e19345a34a05a4e2437a47fc8ff1699278e0c68255059a0b0c1d08ba5031a0e3c4f1821716ad278e0c6821711ff095416782c303e2079447dc09b142d226e22e91608997118c26547bd86664bb218cc31925d906365c587bd1136063458948d781120ed4028906a86271174a02418d8fe2211c7c588ff031a235c02e83132115235e0c68aff11fe235c42386650cb20b0c16889e30282051c090872100ba3e2c0418293052e02848e2815f027e12ec26d8b7517422fe4597859f0de6046447d881893c706345a248d791ae2d045a386650cb20a4c148820d04f61c8459d86f3147628cc1978a429307067402391b891ff2bfc0c681c5168906360c688ff17f916ee84780830986104c40e85bb09d523fe5f888d982c6422c7c5885b0f6a423c02e80830986475420984eb002616ec40e418d859a0b440918187059e0b0c57f88d9031a485459848d991b22dda0c6c04d03192366106859f11b20c4447f814f242a2c8247fc05d02c60b0c16888ff24ca2e848228b21024204644f148d982c60a4c04d8a0491af0b341688293052e04dc936824091371ef4059821117150c4e8e2815f05260a5c5a0831317d9212e7c5884790b6103a40fc051242106360a7818c8fff1b8c27547bd971602c493b8afe8e53092420585ab0c5e182a289c04101261eb48498f94838b05240e244cb829e4582189c4db027d09165218333146907ee0a581c589aa0902062c0f105f603da030c06103f603042894061899603140fd80610b6e17840e2824500de101423e83e30afe30a41898c888997132c0fd41c580de101430b859908fa14c41f18e99082215fc3929106818b07ec03085e1099603142cc936110b6323c3de87ff10ba20fc847812318d64d540e28c8908624d6c39447bd991e4d8442d885d20a6166422c87bd0fff1ffc31a8c1e8fff16641d793df185107162db803f03891ef677686e31c3910f65be81f88627185c2cc910f286210f40af8191206609cc1378982848b4db40bf9381062640cc330824483f703040fd8f24818b01540378405076e022c062472b8f4e4b9a31acf8927be004c8f84321818e0c84a2a41fb83f63202307c26920650c4e20283b70116136c0bf9381207a0ffa0fdc06f03f6230418941fb80de10141db80610bc2022c0fd8055018b11741f283cd03f24dec8bd8fc5006a0b4c06290328b0710141f2806f00aa0edc04593ea83f701840fd803901261e9c04085991e7e3d1c78283af0c1d07ee2c180390b32024c3d38f8903f6116458885990b6e17840a28ba30e560a4c8be853707123d1c31a83ab14c6297c3938bc51e15) (ReplayFast.packedGroup 6 0x38c61888225033a434c9764e299cc20c446dc433ba13e0cea70fc6531f9d199e333866109c12c16847905316090da602583688a9b00cc0d486670cc215348244e1b82de058c6eb462b8bd21cb431588bb11cd37867798de106223a2a708c1af0305381e7e68325018e137c5d247eda5021fb47cd4dfb89b64a7c8fe818104264952475c8eb081d212e425924a9be3136c9c08b5d1f9136d62d584072331361e41f92b89a4740049734d1788b246da1e2c3f30789344626d903093cf018c4f34ccba1762bd2659c4572415092e1258f7a91b71b1437b88db0639322e0d78afe990f0be49d34c499ed640ac78d4c3985fa4eca56fc74f15b921461c08adf10a22ada61bc0691857103c94d91c4984b0ed42b4919e96432c848e24c1f807a3e9a60ec1e50305304e7688bfd8aba060a5acc16716b10e063928380848302341204bf987624f7a5f8c62528d92fb6312944097c71894a234be1811a4fea3e6c03b0f992f160a0914097770ec48ce4bb1818e488a152c68305492bae1b58aea88931344224417189ba05c25d6c2f3275d2e9604691fa862f0a2c18b43c5876a0f125d0c40124652e6e043913e973300148fa4b8b87f648b25bec6d707fd2dee0aa850496ef3ffc9734b47968e3e025bacf8b160d10ae26d817f08552dae063814109b6057c09c4b5b81063e2c40c800f23892d66912811923ad2d5e1d8930496ab101c83848eb90ba23ac42d4b4f807a079403d4b3f88224a2c8d84a3583ca28d2126d02504992cbe2439348962743843dc4ae5823245cc8d84ae39e2e3a8c3118f1a870718041c1873a9573214456f891f90a22b8a1c0c38115be214448f43818e961d3c3a38ab884a30e041284ae38eaa2b92428c7570e9a214248fc74b0e8a2ad2428c75315c50f0e02283c301251cf623191b68e031e9c7c591c48307060c71446058c0a076421a432189be0c82363d0f70e0115d638690c083ff50442ef41e382de12f4274887d110e3ef47c587e110c202940cb825b0825060e0ff8e35081e21743e781831c72078c6c384c9244a345c2ba8e11241e387c1d892f883c7060c71c840f10be238442e883f211e1ea442d9083186e1b1c70883af007e0efc21881e31c6246dc68b91af00ba2c6c65941e383fe078c71a46c780a21b1c7188455242246dc70f93c91a2d1b1e71c81ff1c6a4d6c703820d1be237ec043859f165e4f1459f45a78aa230622bace39075e4be20c1c40f10ba1ea42ba840f10be238442d885d107e423c0ff8e3516aa2d642d38e11075e00fc1e083bf0cfe1b1c27184330306013495d8b1327be4bec6c38009279d1b1e207885d0f9e38c439e85a71c2200fc41f83bf08620f041d788650fc207fc71a8b5516b21b1c6c384d5236e4b2c2848d171c7a1c5c08c8e0707260662363c67f10b6214c42e87cf0992509c91293df02ce1b1a39ec1ff1c6a053c0a4873d1a2d169e20788650fc2216c7c581ff1c6a2d6c5ab8b6b1bf6169c718845504323064703856d0ad243dc3ff8149289e361a3ffcc190bba14222d3c40f10ba423c0ff8e35097a448c0ff8e35097a0ef4207885d211e50141f28e1f0432381c27481ff1c6a12f4207885d211e13ac33d885b10924ba4236928f00c60ec42d38b5516b23aec3748e3d2522111443387990b02150471d92fb0c5a026c48f45a7881e217c470885b1092217484781ff1c6a2d6c5aa8b5916ae184c5ba8dfb0c3e189c71e82191c0e1ffc708822d1c6212f45a7940507ca387c1d88063251e4ba423684eb09d219ec3748df1010e4bec2d3888d10a2227c4368585088a072c069c03b01a52d3e0ff92011c69139e60c85df0862139a3ffcb751bf6187c71d86271c7a16ac309840f10ba20fc84781ff1c6a00fc1e08b4f0aa238c42ef84bd0ffd2dd6207885b1f162dae0ff8e3501624f446594b698232473a5b2d2191f8d08b622a822d17a12d3e5ad8b5717a215441e08e1108aa08b62b6856921ee4b2a0ffce2920ae08b46fd81ff196602c42bad083186d07fe71485751c6207fc71c805d1676236494b840f1b0e057c42f84db253e23845a745758aea2cee04f80b28aeb411468b803b02322a1471445478a8e15d2116cb53186e09540ff8e39045a38c46f88b3b196603647148e1116ca189442e885f20a601fc3fc88e11f3615448548c191a2e10c408c803b238e46bc6c3800d00b605fc9208409226d2cee6f881ff1c7249bc59d4b678a8a45ba116c22d1c512d3e8d78d16845b07fc71c8625082621943f0885d0ff22cc47038b53186e095405c822d02be2d9c5a78d871c76051c6f892df061a4b6a116cf951a2e4db41168d86969f07fc12a80b901b238441da8e390c4a104c42e905302be2d9c6c38fab169e165c8a48e3c96cf07fc12a80b91c721894209822d10b92d960ff8e39167738a43128b3a96a70954a0c4b51876a0064011918a83ff38a482b81fe969f136c2154b2596c64b7a44bc0c11c3d1f6e26d808d076e4f5a0ffcb511c622c940028001000e420c61b809b042237c46fd87db196647541148f8f1b0e1ed426d87f9112e07f40ff8e3b061a165c9af8faa8fb72d447189083186e08446fd82191c0e2c943ed8b4e96a32c945a88b531c220ed40038089043208441668e291c0e37c46fd8e3b112e187c7e1880529112d4e0228049186e411468b4b51807230da5a7c03b1a2d))) (q (q (ReplayFast.packedGroup 6 0xf9c4b947ef86921fbc0f550718c3e3db206ec04901b9401634685729477102404584d920090916122832f066a28ea835c455268d413e3128c1d0f29402e04684d523593f768f78c96968315bc6358551007e50246404acd807e5022563cfb7188d10be0ec8ff10c0d0fce00c801d08f210bc1f983dc958b3a548e14ac1a162502a55fc40507cd2a7e6da83ca953303d48059396952715e410585728e031c040484a8981aa41aa500c2ff0506413a4d0c37504de42824a9c6d50e4125464a9875312a1267e26d840916811d8e33a86b08387070c3b18a4c8edf048c18e47638ef22b12360c76f14990b9e3aa825d0731070e3458a930d122afc3428acd0d6a1adc17386c1153e070c196833315320dcc1d246c18d162a4c1738a010d122afc06a82890d0e2b1c3428acd03220bb440688130f2e3f7443686c085cf12ac56241c38ec62a243458a9305121a1c5638acd0cf6280406a82e70546203440987971fba21b40e186c18d82124456246c1940219ec4cf89a115821a8420b80fd11224b5c36084bd1593466c28b41c39fba1a2c54982e7051219548388ac9158a124456086a1118e0d241e881c30b251d8e18187628b97167c2e54c878bba43ea1aac355190d4246267850699c7338c1f1508d8d122932839d1eb015d41ae17393ac8ecf0a1c3b3906b20e6086431e5073850e02ea838c69f039a0d22300c6010c7141ae3b3933e83b3181c0ec860ca0af152c2c983bb00691146228846521c52ae655c853ea0832b4c56a875315551e062fe8780941310c4504444f889e40f687b91fe87b71aa435383daa05743dc22790bb2331404616482c5031d04ce16282c90266062a805d0c301e136d69288db4a0131bec38390a48e27129c4b947038e061c4c852484387da17022e5c5cb04c11f2601f925e81bb02fc2618439230e20f44218f890f923ef406e4fe9842202e2159c1cd0be622f2073c0e705653f26084902a8c8f21a44448647087d1b0633c86c10a7a193a7dac4bd25313eb69228e549c73136c09c4e0d897a402a46ec5990472237400380011f5a4902529c1e514a523fe11c88ff0145381e0638141009a361a5d3c34f07492af687b91ee855b03240298151055a114407b4ab987f646f49024a6d80e616340fc4a559f0a134c268921922a113de20584f683e307c49c44a538c324e12280c59f21d113de27e84f70a0227e2278c46109e129463799168949b0c0c7cb4a498cea105c4464a478cfa0cd415048e989fa14e21cac39503564022397c3531ee90dc628783711c0e1cbc43c88e885fb1a2c9cc42b98d160bf415c411182224c6a152c67f054a1be62b288951021191e32386f8947310c42d3489b9136177a504c551078521662cc885886d306742ae859f1f720da47da884506663f22385c5350e15244e1c08ab91579233e5d380ae90ff14ec42bc89f10ae1592149c293052229b41998a6e8f2706345ed45cb900e1fe48a645238a460e1408782b50cc612121a4c36d01f6205a093c017024e4bb2074c34901d1151e2e585468ee71b84852476386ea09bc1d4427186ea09c41d4452985e61ac2257c3772029109e1bc876307510ff67878e391c190d7646988cd112a21a42b2864b087d09f61fe83f7006907de08580cd084e12ba074c2fb04f603a416983a083db244c48a803481d717b496e40e981d209ec05d40e983da07dc13d80eb074e09f4074876f14a909f63b987930a1503a60fb8fe904f60e9c3a180eb20220d7413e80e90a6e142c51c8a5d190e1b2c52e8a2514a6296452b8a1d0cea17b446793b6856f027c05c41f784f60e9c17d827b03ee4044075904120ae0ddc7f4827d04f60e1c15b887f0a52125c525487f85f603ac81e8a09022a21fa504d03d042e3f849cb8657017240cc8a142b78952124c3bc8a4714a2293450c8a09056e292243fc87f20c3036405c505781ce0562820c1ed01d240441bb82fb240e048243fced11e223c3443f8f16a07b491c60c501185f609ec1d04fe984f60bec1ba83a088e301cc20184709da70edc1da83e69d9f3cbc0608f6283db0bec0f64e078a1e3b4a52ac7790a151c8e35186a50ef90ade17981010a1e21c214dc29b1d9e3bba14dc6ef0dda3c3a13ec6a506f20a6a0eec1dd030d07b6073812083bb431409b40e985f60dcc074903d1fc103a61b982fb07420c947f480e900da082405941358c2e3d72074d04120220bec1b983251fd20e847038a551f9a04d432982b701d244d4148865b03da1b743308fa50e4603840ee827d07e218342c750498a6a1df2820c2fb06e6099c1d04e07a07a418252ad04106e629548738fcc94ab0fcc1fb8e06941b283452a850f14b9410617d8373056e40f63298324a05f40bc75386171d3d40be31286191e1140ae24b81f909091c8e0d1872281c303a40704251839e02ac1284395860a0e54817478f833a1e3c94050058b660ffa800c6eb25753ffe02e93789f7705bc7dd41a188c606827ecd26f25a516ee0b191d50142004c3da8f8b10b616ea643c1bb190d3f3e36b87389f93167c9b84fbf8c7e10c49874b51880223041f28b5100e610d48a34fb7875e111a7d5c4391f7d3e9e3778eca9f0b022c2058fb69e7b1c342854eeda4fa103a038c07120093a3e33b923924422332745c03d00ed38f60c18e3b83ca3af271cc55d1e1938d63e787f92169) (ReplayFast.packedGroup 6 0x6ec150835911310a860dd8267200d06ee4b182a112fe06ac1ad84e30536099c09e83b51232262433c8f170dda249c4c3897d09fa25d440881bb126e0d74294481192fe06ac1dd803300420edc4aa81c1275640dc4088981112a14ec2b2492792320a841ad83f70066008449385030d1230e435d81c0924f0ed409e8963123226241338f170dda0d6c14d8021006213f44ba88bf0956255447880f5148d22664b182a112fe262433c81ab06b6138c14d813d130a25c42df897d092213f44bb8975082e159c44c892190da10fa48cc35b0536258c172c4ff12f90a8613383bb076a0a84802896304ce04f44c483b51e2e1bb476842a183560a6c4b1826707760ed4196835906a606f44c48955126e19f417282a11fde23342b986871a1d0d6e1ad8267027a0ed478b86eb076a3c3238cc26720590d6e14d826706b61c64488c13d12c624361da83b72189180634a857a84d709ac3004909827a258c4b8826711bf026c80b471985361c6415288df06a64e5a46fc2a512c2237c35d88ef876a00840188689135623bc47e8a992069237e4b08267115e27344a481af11de237c250899c91bf23f41da8021006226ac54c88de915f0eec1da88ae854b099c1dd83b5054a24063438572854b06ac0198021117e07041dd83b70d7640dc34489d3054a23be256899c854b273429d89ab12c20a9447e48af8d0e15ea38cc29b04ce0d6e1ac871e85372404491829b117e242214dc91b1202248c49089631222099c09e83f9076a00841dc83f100620a64171891911de03bc14d89250e3e1a1419684690e324b6448b90af0daa249c34180d5207624343a78d531a9a33f440684c3104613ac57588850b3e22ba14dc2991202248c49089631222099c09e83bb076a0ee437187490536249c1ad8f171fc61bac3448d4d01aa245a48cc9010956248a480c92112c62444133813d05de1d4c3a689251236249c96c8f7f0d1e240448b85390a1a146c81c89189243258c488813d07ee0eec1da83b900520fc401889d913b6248c3a687571236249c49086a50eba3dfc3678793015e04e44808705214a22d4348890d12120cbc6d68163198d276e48d89631222276434286a307760ed401083b9006213ec25580f1122e23bc5088705214a0bf436a8909152624324ecc13d07ee141c49285090ea6127449149d793ae276c3a289d8869b0d347e050038a3e0c8a4b1c9632032099c09e83b52006404e78b86211e09400e1da83b707ce2662571c949139a38444b04963876a099c1a7827b15c6099c801892084cf099c4b182190175258e13383a712c53f6e4de89c70e8a270a749c9290a4625da687c529130d2e7e1dd83b70bfe3de25b1c9c30e92271a549c32f148f035469f49df93be1d244ee4a01870a3f6a4b6c393072e3a4a4b1c267076a3a8c09e83971da625ca1d1c2c70745254635286cf214924761718a4684e30fe41f88a0105fe09c430848df81aa343a38ac99b133a1d144d1433992a2252a13ac6870af1099e13f820f04ce23441dd83f9005a0fc444d83392326177c105821111be226c46883b51da23c64730818318d609d42f587152455237e1fc820f04ce234419c82110416226c01683f10776464c1db858f076a0eb40148f191cc2060c7868c6b00863f5c915891d1e221ebc3c8815b22762e7c66a48d1876a2ed219cc3390279226e1da8bb886730eec1da8a930bba1a1c13d897084cf083c09e83f9076a0fc41db862f2616226c5da88df04ce10bc809902312e1099e46f83b5176a0edc77d820f1da20fc41fc862f26160fdc1dd802d005200c48c9820b0bbe084478693a703061b8c635922b0f5e1e9c3d688311f163ef44b192bb053a3c446a882670b260b4c41d896d067238a45cf813f11a23352133c3f907e2182c303826716c5237e1da83f107f218bc1dd83b7058e164c3059111044633541058211030631ac46f922a91370fc41fc862f26160eec1da83b70586438416386b70b26429430386cf113543861fc8feb1f2e1a1c2ef42c3858619647cb501387f20eec01683f121da1b3c80950cd93a627443a98980a18b0f9c7fdc97313361d4c4ce4b6387ee008401886cf1f4a45944b680f716c625f213ac13d139209d44c290c513ae1d344ed86cf1f4a3fec4b6895ca18b4e5c342895d214a1b544b6427584ea4ea44a381af12b93f961fb84a50956140a4b8d0c513b2275c3a9898492db04f4197896b0e9e1d5c4b88fe512d9258e371813d067a25743a7875712c63f944af50c9a1921d3c3aa89e0a193276c3a489d896c73dfc5b150c5a18a26243a88986a18b1d5c3aa89dc827b04f464b92771ea1430e0b78f8ca1830c4486e50b9887235e2855cf8b10921fd20e8c1d10b29429e3f88c96827b04f47a8509f8f6a361c3db4f6f8d2e0aea70bc11900762a1209ece171d96084470b8ecb0412385c765820d02792416247852e827b04f47798e171d960fe41da83f104fe09a404d8fa50c1a248448289270bda3c7c7208f6f06d237d4748413d9de6385c76580b107ee00c499f809b027a24344888331065e249448493a7209a0bec480819111dd385e70b8255213e18f2780c03f27fd385e8538e17043242aa70bc25520c2429c85583b5076e3c04208885f11c2084c60f8e16a157095477983a7071e2612853c6251ed6427e12a83b5076e086477983a7071e)) (q (ReplayFast.packedGroup 6 0x6ec4c481f30d2e4fc41fc83f705ae0dcc3b941f38376262409e80f10e4a08744eb826b04f207ca135c2a513a603c44ee813d0e4a08744eb83b512920ae40e4826b035617641d5426b92c219dc4a489fb04aa09aa0f9c1bb131204f40788725043a275c17f828303e618f410a83a6854b03c40dd8989027a1c9410e89d707760edc2c9827985a60b1c80a426b837626249c68924843b1d2c3a389dc81e304f4078821d058604f43a380f1069208764e18747137503c6078821d094e270a10ec99d01e30a9407889b3054a09aa078c13d043a0c0c39283f7076a00841f8803101e212b425384a111ee125445f89a50a0626b4292895b01ea03546b78d6d0e4e143c37590c71aee24bc48d862f28c503c610e827901e242344d240f18f260874392849d01e2127415282e312760a0c9c6891685c72564019802103be0a8213cc6bf043a1a7413c899081e31a8c1fc83f7004200c4255868b214a1b841b9833f069603c417e427981ce10c433c813d076a008401884ab117e1244479895701ea263c14480d5082e09e4437864f25ae155c2a986ef218e060c10a8d4284f31e5c544832d2031087639281bb027a1c4c13c41bb827a0e1c10e87250e9209e416181ba843b087409e83871219087610e89c30587129c4ce42b992c22734019802112920a860e08e10843b04f415c82a105862d8c10e83830ca61aec1a942c385420ae424e82c305c6129c5cf89a309220e0c32986bd0db612ac35d8939131a264c479898f12ce265417581c90cf603f4350841705160d7c9a542e3827a1d541a442c3827a1d541dd83b9076e500c3438ff309560a9486489a9128e23e44e784911fc619ec175869f039226bc4b580fd05160d7c1988817101a40ec45f895c85430ae416182e3093a0bb415084a713450a8609e875507f20fc41db849120064ccc15086bd094e0d5c7f982a50c150d5e2f08999127226344c9898f12ce17f433d841705162bec4ca42ed894e268c15086530d750b8e09e83bb076e2d8c4a7852306c226b435082ed117e1aec81b895b0d1226d414482e3134a07344c884ad11ee03f48e542ed827a0d4c10e42c3857204f4161821d129e24bc176835386a60a944d943538aa225040198021117e0704708895a85db0d841dd83b7117e1aec81b895b0d1226d414482e3134a1a7c0e68991095a0bb447b42c385860d4a176c2ed01f63e621a9c2b9027a1d5449884ab032223e21a4c4a713310b0e15c84a7122a00a41f882c2854b176415242e587760edc4ca903712710ae609e87530572248a161c0af04fe026c05b42b9827a0e1c4b8827f013602ea150c38527850a6e34b846884f32d8c4be42678d0a0b0c4a8421d93861d544dd41bb93be1d4c3a689e081cf099c1da82a101ce0eec2b9868d1221039e10e82a10376039c1ad829b12c604f41da80330042070415c82e512e209e41cb8ea285cb1d5c1da84ff06b214a44dd42b985420d6c14d82b909fe26f215cc3bb076e06ec010821d0066070481b82a113a2272c29d895f0d0206ac07389dd0df2247210ec26705420a6c1ad80e7043a2442150c1bb04ce00cc01082a11ffa0a961dd83b512010a8645f813d0572039c0ef8349280606ec0d5835b09c60a6c152875505410ae615c80e7027a0ed429442b985720a6c0dd826707760ed40198021120251a215cc1bb040e099c31e940301ce04f414d82e5037622fc152875503560d6c27182a192ba26ec4e48681123a13f42488813135226bc4368417087d06ee1ad829b03760a849cb81510571087609e84ff06ae0872150c1bb01ce0d6c14d8267027a0d4c1ae84ff043b1a4480782a0837708740dd835d92120a6a0ddc13d01ce087414d835b09fe0a8435281bb07760ee43c9870506b914a613c896c86bb099c1da8f17027a0e4c60942a1938e1d344de421d86b60a6c10e84ff0d0a0a8435d894086930a6c1ad84ff204e2502172c6a306b60eec1dc82c30e090a8610e868505360d6c27f81bb01ce099c150866506b21c6a150c6850d460eec1da83b90e0a429436a895b035e38041978968843b06ec2a8821d12c22b8c34080e705c60d6c271829b027a0eec1dc82a109fa26ac38c90c9092226c420b843f10de1e5c4778fe51fc623f44b7832f20750a861fb90510a0508760dd80e706b60a6c09e821d0542099c46f829a854319e43aa84e312ba26ec24881af09fa26bc48e89a9082e2484409421d837619e4073813d0eaa0d6c271829b043a25744dd849109fa26bc4d48417087e21bc3cb82ed095623e210ec1bb0cf2039c09e835b09c60a6c13383b51e2e1b9438c893512820a2427e8491127624f43508417087e219c43787990f2e155448e41bb81ce0d6c14d8267027a06ec10e88af136609ae2538992843b0ed41d589cd0ea6272a0ddc3bb076a13fc5d489b281cf099c1da81bb07560d6c14d896312fe039c172898881cf099c1da82a11e2e06ec1ad829b12c604f41db86790dda1b9429489870d361d144c5897d09fa25d410e893704d60bcc4a581c706ba38045cb8555035e255407388f10d62232c466834914923a4a10ec1bb06b60a6c13382791022054c10e481183760a6c1338f728a53258c13383b505423c5c09e86ed03760d6c14d85290e3224da294c35d076a38049cb81af12a90d760a990168543258c09e898504ce0ed480941bb8536) (q (ReplayFast.packedGroup 6 0x1abc46588e320c625341ba83a1069e07b2087c99b1332268c3a5813d070e1dfc35988cb119a235444e882311c63fbc41c810f0266259c36a832d13460fe4019802100520fc401881ed09fe0d1c643860d129a264c0e882b3132904ce197835512ad043e1b2874b0732096c4a68355068e255c4b3867727560a8c365939d06360c74396938921a64892078c1bb13320944016899b00660084014803101e21d0c3af8769133a25cc33882ef0d5e232c4118277021e0b2416282f9060a255c4798335032224ac0f6851f0266062c4b381230d8a0d7c18e410f83762664128802d133603c43b4897307f20eec1f883b7021e40dc7e58995039e182c4a6825b0bd63b22087c02d133606ec4cc825101e21da44b982ef0ebe1d0c087898d133a19c44cc83bb076a1abc46588d3113a225412e89930d2606f42bc425d876e0eec81b89950b7e4eec7bb894d03564b82087c8f312e610c40c884b5021e24aa078c13d0eae25cc1408ff8805b00b44d1876101e2099c4ce402d84a20c1c016899d0eda3faa016c1bb07f2094439289990dc609d44c985df0b7e00b2128c1bb133224e4128899b04e2267407887430ef21d844b989a305d6097435f8365070626542f481c90c564b5420788e511ce21743f988bb107e07ac7dc862884e309444cd81bb13321db409e826713461d3c176897284a324e40dd899900660084128899304e22674142813d0eae1d2c4b989a306f20d341508956850b26643a1875f2772268c1c188cb06b62652138c993037626641fc86e301e22eb42df85df11aa20e4016876912e6322c173895712ce0d0c7d2402d9332268c1c1802d132a17a47b4425184a206ec4cc813d01e21d2c4ce89a30d1a1e4c4a842518376266449c825112e61dd43b4899d13462eb446588e320c625341378033004200a401880bb013607b2128c74312720bcc0dd899907760ee412e8793048e2674346875f13460d9435988d510720e6413890090cda1bf4128835712ad09c64cc83f907e21a9c9858c030bd22652128c32d0d1a0cbc4b385dd12a5091e1c386ab133200cc010802900621b8c5d6834b0efe235441c82e712ce1b6c1238957066a20dc1b181ed12560d1419341bb837624e4138899b05e609443a1877b0ee21d944b9899d13460d9433886af1196233444e88e311124e8c96a8285084e264a142c5e10d7e266c33887431272184c47683ad04fe0a144ca85f326ce17bc31b85b70dea1bdc9e28fb5100a437c75b42858bc20eec1db858e84e31ddc128c27f01e226742ed863c837706ec4cd87770ed603c44ce41bb87760edc81b82850f2606ec078899d050e264c128897305fe0e9c13883a90c720b5c38142518ce603c44ce813d03be0b9414282ef0e9a1ac44d188cb0eba22744a681cd117a17842ed86388377077c17287430ef61dc43b28973133a268c17786710d7e0d9435788cb11c64e8c39681bb0bc22534128892b0a1e263c249819111e5109e3098287133a03c433887430ef61d944b989a30d7e0d942ec835712ae4edc19a8e8f15fe232ca2f88e30b321cb2143c7930ee21a34213813d12a2268c3a68973050e02ec10983a685230a44348866c89071a8c8c2443f9b420c44723442787760ed42eb857a87eb0b2c16b83a087070eec1db802d0b1d0dce1b08eb717e23d321b0cbed06bb2f8c763435b913a17a44614357837e0d5a19cc677067100b61fc8021005a00a41f88031076e076482b860686af0eec1da8600848f0eec1dc8291048d0d4e1af88da8267147c099434b8d461a943bf43498c3e0cfe06c902f1d4907461dd83b703a10ce61749343247106ee2f992dc821f06ec1dc83b7021e121429a9424837706ec078898884eb06f413a42e785d60d7c19882e684eb0eec1da827484f3134413c42d187f64b02135c2d104d508763a7821c85ef0bd43b141ef8a6207ba136c04d28410946136825085db1a1436042e3880629b2078c6e301e10b0e1478d3c85834c343fe42b988063a72152c03b0fa103463f480d08537185ca184289844e2e82141c09f0fe109e633183f4804f01b4013426b8592120a10ec613123d07ce01d93e4838707149fb4101876220b2078ced301e2266c09e81010ea22662080c1010ece03c438a813c81e307cc253810101e2070c080830304f6109a0f9c101060603c44e38379174e246a080c1bb12fa04040dd8712820306ec4c3813d01e2262c0f989550cfa0ba44be8101064625941998ffb091e14e44bb84e30952126c478897501aa40ec96b886d102504060dd813d130e25f40f9895505d219f414480f11316143428d851f12ee24a4080826b12ca0ccc10e88f11ff60a0c4488278850706ec4c382e910e63fbc81d8279893625d2135c1010376261c34d813d12e203c44c583bb07721b6c7f1837f070617842fe8339219a0db40e687e50582228443c88bd112225fc3498974843b06ec078898b130e25f428d89770a3e24a4080850d03e62554174849f10e225d20f9c8bf121a04f2076c3b5077203b427e829a81e306ec09e872501e208744eb81f30e8a261c09e8745050e0e9c1a7892283e704f40788725043a275c0dd898903e6406c09e80f10e4a08744eb81bb131207cc17b8fdb04f209ac1fb83f10a1214e424784af0a5d09e609e80f10e4a1c52135c0f10376262409e8725043a275c14387250f26) (ReplayFast.packedGroup 6 0xd9c0318fa9235e34d2123c41110be23841b2836b019e104442f88e1283a10c49ee8247022a09b2123d3ff0aae104442f88e110b62124a0e867f0762018c7d4879525d24f745c28b831d7e368c0d680fd010a091c8f0436b8822218c4058e331bf238141c7938b1bd90d9e68a811927b90d966298fa918650d8e1a384e08043008451d435f804217421adc02120790d5e01093d283af00840eb4111804204421aac0211bf5040e010810281c30084070435180423e121a7c02123750b3601082cc869b00845d5434b8042467a1a3c0210da10d1601092ce868700845d2428980420a2219cc02123a50cd601083fe806b008401a43279c6a1ed218dc2231d610c1e462918c826308a409840cb8292032c957430597aa2f9437e8e950a090bfe91b82f9a5364d82098c311099205cc8d587b50f9e1fe4098801103f90bd68ac913285e710c470642efa63a2212175c02114a90ba636f832885cf0faca2242e5804219a4205808b07960f242b584f709e2113a159c57f22250a862a8915081ff0674043803d00c60ec442e885b107e2eec00b884907820efc26092e90aae03fa148c6210dda0a3e45484108143018c26788350a6645740af846b014240fc974428d8d4e3eca143c407099e14c49814285807a217442d885f107e23841e083bf00f606b406942819f8e126c60c427593ee07343ca8b3f05e21fba138c3b1082227dc9ff941d0f2a217442d885f0a76156446192451092238444f88a308324ba49ee888d10f203f4263426fa40641ca04bc0970e35099e9ff941d082227dc3ca853b0cfe217c0e488e125520bc49ee425d899e4a9212dc463029e49ac85442518a76215c95a424781a62f0ca3b423fa0ca118c0a790a9078a1ffa11bc19d0b3e0d9ca2642358ff2414c40091e91776140411b86cd104908c61d893610b323e820dac59f033a414c3f387f90b8e1ef40da41f180ba020c01e9377167e104496881e103ce217442d90530ff23e2c05080fb06da1f043f18803047e06742cf92ed0b8a170c36286790aaa22341d98017084249120f6c65709c103be25c80ef096d076e02e885b10be3e2c47080a301424c248d88235046203ec88541d5845607940f841d18042031c02a8034836f169411588b32229063e146828f0f0d05960b1816507bd04e60b98f8c821b28fc0c889ee820b023426f924281df1a4c21140df829e022426a8021018e01348fe81391762063c8088105021a46a40db80ee81b7037c00280da839f01a48ea80052381055e010814509aa031c91f8bb1211201345d28507015a147480891a1031d04f615887171c3904ce82a940a81eb00840ea81db006903c601090eb16fa0ad2076c18b20e503ae3c0878481cf307476040c3983a3a8a019c0f7094603ba010ced3004200cc13f80ba8067026c48a403182a62ba2016d08318d500a601c90c280432644014898d0062266c33a89990042074401680e70e861ab40e788cb214a238c35e80c312a21b544d1896701d60dac4a680330e59030e014898d0062266c33a8999005a039c3a186ad11a6225429b853511da0fe41da83ad133a03b42ef89930b7e15847838f131e1e14f425e80c281db008401683bb076a3c142b98579081e085c8588b40806300841dd83b5132200c42b98579042e47ca018c02d01ce1db44ce899907f20ed40994021805a039c35a899b0cde00b407387430d5a233443488d3112a266433781d1005226340168021006203b406784450c96105c4c780f1133a264424980f50d2a264c2df856081e3033c4cd86530cde196401680e70e860eec01083b900621a3480486ff01e2264c07b89570aca04f40d58f73127103b60e88157119a21a43378029131a00b41da83b701da35246a58445082e103c42d884925d1055e32c802d01ce0eec1dc87090dfe055a076c029005a039c1fb91ef01da0cb40abcf75122904ce2ef89930b7e3c5a076c02d01ce00a41fb91ef133a2334337898d0e86191c4c889150a6a1cbc4ce8029131a24544c888d31176232c411899b133200b407387430d32255c06a88f301da1b1435f86e712ce268c3b4917d12e617841238629127209541ca40ed9eea04cc04d834512e6055c4b3835f0edd00a601680e70e860fe41da8999005219bc34786b50d261a5c22f899d1336177c4c9895705d21abc2df88d3119a354c44a88890ace158414e86450ded00a60e781ed005a039c1da83b9214a09442718469019e264424e8535093e266c47980ed00523c42076c2f5005a039c3a183bb07721b3c3b48fe3133a25cc4b3867106621abc46689151fde03b49d689568053264424f88f3093a266c17a8487131e00b407381ed1332073c85286bd0e86268c014850f127224ac9da88cb11c603ac4a6803301561cb405c836504de25ca128c02d01ce0ed44c885371e1907b6016889a83a3266401683f9076a0fc435386a5261626544d185e9177d073e01688d0837b103c93f83d6837700fc59f413d835e0ce2099c34f1ee9043e27f83591ee904261a8933e805b3b4c01640f187760ee4148402d805a2642019c3bb076e17842f48f79132900b60dd899904a200b44cd80f113461d2c09e802905de0bd4174897311e6255c3ba849f01d226744c68109020a263c1b8892a8053266c4cc89a30e9604f40198021005200c4087897305021dd417f899d0ce2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x414c2cc83b108b246dc12b84bb020249140428ca48a3f34e428dc61708222174829859908b246dc12b84bb083e04042a8808521523672280c18319e602c476484fd807a28d227bc4c7051d13c602481191509139e12a9060898f060c260c04b0aba5022147c0ff051e07347b4818300d20dc647f8e8684cf01245a38069235e0dc413341cd898203fa0b4c0691856012c425840f037a05a442e885b107e3e2c42483bf07823e448868557039a22447fa858489830a3c25bc211056d12c669392151b2912be386872317a112b606080d8851f0a3c0c18cf101623da41b08e8703aa3b1a24ad3750551124e7518f111cc23b440b58db8890b187c0f2935c88e7091c76583931d2d113e04484cf08120cd2210c5d515710aa60318c1f235e34e2147c183051e1084031844f031a084438682a91d462e3c8a884550ad215b455e444f8422278c764442180960fc61de8537081e279c42e885b022a20fc424935525d210c423583e709610d7e27183f0851f08441af818d00c610841478ecb05532d3c30f9374851f018c154842128160e6442e885b10be1f3c42488e125d246bc235844f04320a3a227d15108aa34e45c785690ada053c363428f9d2e0a3c7508e4302ae08946ce44219d923db41ccc399169d0aa627183f1043200f44f3840f02322174431885b10be0aa441f885510922384a04935525d2307c2af92d71d2e3b2c43483930e4e186c466842087e300f403189e7037a103c08c885d10b6217c41f884911c250249aa92e900f6157c2d0436b8e2232ca1afc21106d60d7c7308ea31e320e5630f81d486bf133c044915108aa482c1af840901710a3e1478ecb1a5e3a9c8d7928b28150a3e5a788e110be10544f9828e86d714342718394851f00f47658ef30c3e07945a78e911afe1e740ce829d1ecd05b6031803f081e06f44f3885d10b6046441f884926aa0f041ea867f23c903fe07f847302da060a11ac6210dd60a3a0e4c3f1082103fe07f8235089e060c6058b010762018c207836b007a217442d885f18aa279c3fc884911c2030408d8117251e01ec0e48427188d11ce07f8235191111a60ce81278b3e02143fc81271039113e07f82351925108617b875888372c1c0b18326846b060c20d816d03060ec4031840f06d600f442e885b10be279c42488e10236045c947807b0d3e0784210844f0536185c21183b1010e063c11a444f8d3e1fe42118427810e063c11b44239c9602c465e442199e202c4763441b83063d6c20d8ce7083b0fc4207441b9eb6060c01e904f01623af21ffc85d0862169c58243f9841a02e20b6c40f10b63e2c7c88849251e073434f92e910be238442e908f252e05a40b680691856020c1d8803d2612063c0f391d8851b092414643d38d3e1a841e943f782820d0e0638bb106850fc60348c2b007a020c1d8885b10be3e2c424818f11c23e440329365251e4ba4984869f039a079c41088a510f611cc325841d16ae16121efc1191f750f167c0822f14090eee1c78198877308ac92043b780c600fc4f3928f00f63f7c1e0427580d24d8430b885b25a23e2c13a924a8767216c7c583b281ff03fc1dac21100c6103c42d8849251e15fc1da8c950b5618bc3948c0b18561f4c2038c8e876b103c42d8f8b0182302c1d9d237188d0eb6207804b27e90e866b692151ba90e5620782a9807e018c42e885b10be20fc42488e126aa0f0497493dd235e157c1544371a1561e6a123c38f1dad03fe07f824703060dc410c839487334a2c4f943958172060c1ca8051011216ac0c6840b06a212ec1cc83a10c5a4c2c207885d211e139c2b4842f05821b6490c842d006a02a60368ff10152182a1bcc36b1a7200f41bc43a1881e217442f908f11c213ac60f8fa71d2d0e660c18e3d1d7a3b9473f803d183e06743ce87e7250206c42a8829d22ee35b21cac36b1d450e1e8e68b6e8707101c9858fb106690de608c89e6848f03fc0c1824706e30dac62a424783060ec412383711d922e245c68ea3081e00f442e885b13ce423c424811502324a3c9748d390b0211741368da709860d9493c84eb0b4619ec20b841a86e3060c1b5c40f2516307a123c1831eba3af430f81d51cfd03fe07f80bb048e08642f0818306d63af474b8b89171a103c031885d10b6217c0de908f107e212447083c1077e12fc03d855f086613ac3748afa86d7060c20788ad10bd0d9e04d8a1885f709b486c82fb274d091e025818281ff00fc2db8247081e217442d885f107e212447083c1077e10dc1b3836b081e217441f83bf08620f0442f88e110b6212497f83b100c6279c9478fa900f6045408b80ff0bc60d9462a8d3904da369a07fc40f10be23847d4885b10924a3c97f8c5701fe34ea1b5c06313ce4a3c03d811b0a760724a37861f25510d9e1238183081e217441f83bf0782217c470885b10924bfc3ca89f713ce3ea434f8115022e0d9c07f8d3b163a12fc5dd8d1a86cf27dc34f840f10b6212442f88e110ba20fc62b8ae7097e2eec61e40ff881e216c424869f10be23847d48557086610dc218885d107e423c10c826d1d2e0d9c07f8fb71c9503fe42d884925d221743fc83b106d64ff407f436d9f6e362a1b5cb611b162ca42d1836486cf1a7c5c98afb097e1ba42754365810a49ca123c2471d7a187c7ae42478822217c47083650432104442f88e1048e) (ReplayFast.packedGroup 6 0x40620e806905fe16ec17b936110b63e2c925815f0c2e166443188b71cae020c42e81010976217c47080690b7608c494f8275235e3542118cdb9168608c217bc0691e320bdc6ef92ff109630ac6bb815f1efa3d8a17fcf5d05fe39fa20ec3b119e6339c66a8b1505364bfc2078c9f10ba216c42f908f107e2124470841c88db49a468f441d80c64d549938431022a084c1368b0d194e12fc88043b3803a000c20e8c9518160ecc207441d842e3da46788b4704123b1a17bcf1919e64bfc4758d770282377a116cb4122ed000e17b801d045a000c64a80c1191e12f462a934510ba2eec62342f7803a08b46448003883a13c425680b1077a16dc1d88063081e216c42f884911c24ba48d785610c2e16642aa846d1f6a000c4f38637132e26dc253849b13aa269c17b8675119a21a42224561881e2174847855526b6084c77845558162158476044ad8b6e0ec4207885d10b6423c2aa80c1095a15949ad84470426393a2b2cea10ac32cc41098eea8aab103c42f88e110b6212442e883f0b6e06ac1d884231e2a12f4280d2451cc9108e21180d889e310741d8840f10b613c410b90e51ec113c610b8f68892b036478e441d89e210740588f5d0c2e49a424a441d883a13c60d58f5d01823d6c75e861f00c605b420a8f0d10be15bc8bb88e1235e35b2116c01d076208b42788501192a185c030829b18aa30a45988c5f26da14a69348c168a0300741168c8889e313c400e822d00c6103c42f88e1235e324c1198c1689ef4db48ee44f1803a08b4635801d045a32241d892ff081e2174431880b192a305c0608c55188e187c2d2948906ca317c9b68c28883b16dc7ae84ad1e1908b611680b117c61044934885d10b6423c829884925d211ac20e849509e2154427e84f70426350a27bc213279613da27ec6f31086440227bc3b11de20a6c6d744f1a65a45dc14084311cb249e4682449597c63d746b6859922ee15449ab441d816216dc58d8f0d0b6e2c6c20e8d2f1662084c69f441d8b6e2c6c1d882132796107414d8dad1662367220ecea716623b52116c063081e217442f87f911c246bc10b80b11ed23b1c6ba821327963bbc6ee8b6d1d0d072610b8f5a81ff0b7416b818720f5007607f828f06f208b42db818300c613f462a801d181607246158621191e028464b401d8306107401e8c6b08aa2c0c1d8818d0816092400e8c8f081e279c42d8115023221244298c17251e01547f6857f185211a60b384c927be145c2cb946a803b102c0458455099e14c49058af5213216c490490a9079e007400c8789119d08b620e818d030611a46498b0318d6302c01e8495191e05bc5ca932b0f72079462a90930c5e083c1168c5f16de325a24acfe7059911a60458c93160631ac1668351191e134426984d5243230a4854845196b2305a211c255076d0e5617f8c4686f30a3c59d828f0306302c64a80c1188e0e5462a428f81fe033c147423f811208fa154c7cf0ff243720b4c45104ad049e2d59188819f063406785b7098e049c04f8069030605a4154814909aa080c0288455079e42641fc85090677387c21142a99c36212a101cc2b1e2105a603485b701120ec42678345080e411429890790b6216cc74a942d24161f749048c191aa2011c0b44127819e131c0c681830406049c27e82a900a24ef422a83cf067608341bc433b8aa213f419d9154884714dc882433b807a103c4f3885d023206d469342a999aa02c4751412788b2053c8db82a9277a42a42a883b100c613f401e833b22aa108c106819d1b4e049c93a433b809a0cec0588cab197a38c4675433b9b4e3b0420787d510b90aa622c82a886334b4c85f944e855346dc1d8806309fa00f4154820d1b3a390c207846910b90aa62db821b0162334c65b8cc71c6232a2101c5b70112133c1a28407208a14c483c85970b6216cc74a942d24161f743719209183235447308ed11c52067414e833b040505a66a88db91cc23b447148085017e067418c40cf831a0aa40678169092a35d40c1804709e2115490a81191bba3eec3ee85311ec113c603484f11e262e5442687b689e32ef40238089068a14c42d885b31cc63a540ce87dd251a36ea24ac089059a063461b8f111ade2fdc0288455079e15a490a856d21ee375c0a487fe82d3178424a816900d230ac71b84cf080e14c49818846892b02241668069185613c46b740cf8552027c8228459236e06240a780cf0bc2138c05c825504f6084413f820d1dde12546ee8163141e282c503844107264ec44354495813e02e4108806906be30ac71b42a98a52018c0c1841d0a020aa47638d75169e1e6c42492e908d63c5c0288455079e387c24a8f6116b20e646ee92ef1ed512562678531285a482c8ae91048553063405c82a90f362124947857f01120b342d5840b06a213dc26a84950c264c2c30382eb0e4a36e45178d508a0314a403185008a5302c41088cf08a0300f422c91b7208a053c026818d0172140478b8ec71ec237748548b4f0aa214963ea879c8a0346dc026821906a2124c17583cf0bb24c3227bcbf705d63c4220ec18306bf17841af4275968e166430b936110c622dc72b8df5007e4fa413a428f851e03fc27b841d0a01148e22c8524883b10740c145018a02148c0c145258b32185c209885d20a6040425d82568a47185c27e841124d2217428f80c1193e)) (q (ReplayFast.packedGroup 6 0x223426683ee8337125404783d1003a066c0ef80b1222e0b9490a8cf083bf0f44047801d009e085c763419b892a066c0ef83d1011e007405881ab09c605b466a41dfa42a0f44047801d0356138c000816d1aa1066e1e8808f003a06ac027849509c605b4751404f87aa189493480011a0a013c1ea86250822218c405885d10561fe482983d10002023c00e82131a860f44047801d00a218941c78bef03be066c1aa404f87aa1894208885b1f16218c405885d10561fe4829828f24d2013c1ea862524d2095400082fe809f084c02786250b6e09540008b07062a0e3c5f781df033612fc68f42ff85fe33f218ac5b70846036418a419b9f360c442a892ed03360cda1eac28f0426085c777838f00c60b9408c87df235d0f1608c91af0f42424c1dd435b81120b346558c371bad0d560008d2686332d3c0c14307816232aa17fc5b70002036467c8c991fb233da172c0011ae90a2e60e8da684af01a418341bd800234e20b4cc9f0003125468b808f07a205a40008495051606f48228da4837b0a2c0008257037a0a3c05c818d092a084c74b804d0762146c8228ec31d422e1c72482e504b60bfc1f7428b892a000412b81bd051e0ec4207885d10ca1f3c3f0828b1b3a362c832825b248a0bfe25484bb03410a2e1098e9702ce08940ca8e43022a096a12bc08f07a205a40de818d0002131424a8b911d4a4194854828f0cd2096c2b590f7095206820dec4c5011e0f4483081698412007207bc2a90f69000624a8d17092a053c04780f70c4a4b4c42e905302d2000483284632152096c2a885c90dc637fa000c49501ee1894969885d20a60ec40de8495011e131407b81690426095400380011b1a0f1418c90451cbd03de0008255098a12540a7804d0112063414782131dde0e3c12b906508c642a4334825b0ad606fc07b84a90192142c88c835b1fa62dfc5a483f50c99095e7778dbb1cc605ac8228f12837b167c92284bb08b2095a0b4c3d10039001e04f8a428003131424a8b1b029e022414782130002135406f80c721120d5491f851d0a0d000624a828f042613141d8816905fe13bc312859f0822217442d90530ff249144248f9b16f212ec36185530ab2095c218941d000e00041dc92ed037a0f54145869f227913be24a8b1b1dde32b40b5904519d90bfe24a84c500d230ac7ec90451ec105a624a828f0426131458d83bd04aa05a41e28cbf194a0c648228cba82d312540c684c5011201a45a38c2b05fe1894208885d10b6414c7c58b07166e36646c98345080e0bdc267859702d10bfe17f8d9689b339840c193bf19a9131610b828f811e0f441474495811e000e1e8800288db27b493042f7880e0bda221c4d906690d26204924c867f018c01d8119020304048d74315a4d232720e4d2d301b2084c7318eef092a0724115806306922024a1188e11b7646bca1d8d7484a3218c405825101b23b1c19f8ec924d2147a128c0d9042607243128443071e0944236831524d23552128c2132876094404280871b19110e7278ed50846021c29141c99dde0e3c0e44423a4d234fa128d0450a463b5478a83191b79072606c8e63092a0d249c54125a6da48ec26d817f23b9000e00e8003024a0724116c069081e4a5c94e8c2b10b6217c0af8c29191e2124470840709b64ba48d7846b182e14bc1d993808393110c00e8003024a17840d583b11816102c031840f10ba216c42f884911c24ba48d7846b182e0724635822d1926094462a8249188e021c2cf924525f60d9425d8c8f185205fc27b8b3884a3103c2f081ab04a2311a0e4c40f10be238442d884910ba20fc0e485b70845110e00e8003024a32221d9cb5d1f4904961d98125098a13c4207859f00d216ec04f83b110ba216c42f908f0ff249147c5884911c212ec925815f0a821bcc2778443160915062a0929f07f246bc6a14541842636ba278c3b3024a131403485bb1b2a103c94b8c2b10be057c74088e109b646bc94f8d26898b08241d98125081e217c470885d0bc20ec426280870b3e0d9497d84f11986369c7608063235e4f2c69c44f183560942262ce4b1662084c72a42518c4a0ec442e92450b3e414c7cd8b790de2139442d884910ba20fc3fc928f26aa094225fc0d919350f1672780d919690ece09283b304123af47ec8e7e84e300fc13843b3824a0ecc04483b1031a339c5fa840b016239fc75e86250822217482992451f3612ec2a88335243630621d9c1250b6e339c58d8f0c824b04941d988eb042e37740348089081e30ac42f8f6111c2101c1aa91af1ae90ede26d84c487673d6c0348c2b1eb20d3c6ea82ff82c6212a17bc4d90b660cd2092c125042e33c20e4c40f10be238442d884910ba20fc03183b7007e4d5494783c100f610dc2b1412583920bdc05882171d0e3b1c5ff8bfb0762018c207885d10b6217c432884911c21f8494792e9235e35d41098eef216e0e3c0cc8125022a11741368ddc85ef02c410b80d91e2d0496415908f06ca49e40b390a30a8216a420b867b024904063e291c68007007400183b30202302c1ca8c948203040417b82ff078a185c9b0885d10b6423c8298f8b246e084c13a8e54895b49a4682441da4d234e21e2c2131de22cc41048ec885ff040417b8f5d0c2e084c77283c504123af217bccf319ce185c209885d0426423c8298cc904eb13f4118ca3909dd) (ReplayFast.packedGroup 6 0x8cc03480010052010c8618f46805300a471342938526014a156d1770b56101c985842f0e6a07a490c4293813e00047f48c80849b014c034824d00020ec41a6829304160ab46b281831b9a02fc8c18e76855b0934029834d0526082c1a7806900020ab43808f46855b344c6b180432185073e1a682c1055a014c00081cf1e090d6e6e681391e8d073e022862f00d200040e792e71b9a3e343d3815f02de3e2c7a38f91080e136c9c082230766499a1a6c2ad0002084464042c180020d6a156c24d0527000475b40d382c60bd2029c24d0b5616dc00083b107a2014c04082930f263adc670862f04160d4414f8183097645dc2ef80431cee018c6b286e3012606743d387ab0f5a23847de80d309d90a7e317840b049216ac9858729011636d407080ed853e3fc416c82c701d90a4e2db8053049a000475b8ce11e0a1ca42bf92e70f4e2124947424d800e0932131c39704c647dc0cb424d8b6e2d4c02941c1a81e07020f6c4e10a9a10b401a41c18cce138432b85788193032406384e0834b0234063803481cb093430540e38bbe0d1c0f6871c80a7014c15640e1811a487419a405380a600047a6405386f20d3402940a9983a3a5a029c2b104320d4402680530b56102c00083d103ea0c54071917701c218b4985842f0e6202a40a0836081530f4420585ab085e0d4436c8569009a138433580c9058202a413e40e19dc216ac20583a708e617642ee829f14f20a4c07040e38002014c158831503ea0f441f3836681c30d442d5840b01164c2c1af842f1b6a43aa029c2170561009e0d280530116009c5e381c101c2038c072846c86f30d341588219042e000477081831d6e39dc6b281e5007a018c0ce829d02324e421b0c24124390d7e60c85df0d1e0d1c38e404780020ec40c18eb71cee35946e681e5008e018c043819d023202fc8c08e8a86b71e9478243558a9a00d421680cc869b00040588c80862b307475b4307983a3152158c00119010ab60008ce0853f0b4c7f8902484e33da430d8f6a800349dc00042679d7a189c7af419b88c60ac20b6cea301b2330a07ac0f50b29000e22583c88003000c0cd816d00020e52116cac50cd9066e0cd8001076a324a0cdc16d0006027c13340038002302c00180010336030464a419b800202ea0b6c003033500762329204800700041168001003a000c183816d1926302c2058271191e103c42d885f11c2311c2cf8063235e11545fc8c171852506c1a64271831a00740018001160605b4045866919960d5418a8c97055a1884294416d800231ac0b682710c42000c00083d1053e325a138c27102db0c1c00184e3003a06ac000816d18d909c6208885b10920f4c2f0800115fa31ac1388c4686af118c87b919723310d5633484cf01162cf466581e90a6211dc2248b7a862b101c267825d0a661c3c35489f8860f00740008307013e082c05b43078b56000c00e80011682082c09383070c26177c18a8c050c4e303218acb410416049c2d58215074e11cc045840b06a20d5c27c8a3e860f007400180011682082c093821508e60c1c6058c8f062a059c0cb833fa126218420a431586a213546144307899e0d4460542ff8b5618b430342e58a6a120c25986b924050a86842849b22fd0a7e01f83f08523022c1668c8e824f18b4093428f83b6311a133c26700022d1c605426780023152128c5af088507c6429846883bf48641e341cd8a6e3cf200ec3d124ee00720e5c62103e1072667a861b19e506f639292668337000464a40cfa2c64ba204bc755033100060008209051d013e22a90990a6e025c28440018002085c2db804f03790006027819b00020d8420e404f83360adc24a804f09aa033c0e4821706a232bc1af8cc08393033c0cd90611d45033e24a804f033602e406784d50112102c19a85b30426071426a845501962e3c997419b8396066c24a828f042e02e412881c8839712540e582170426066c000836122a215440e68eef1ed23a1c6ba948900c61e7c8d741cd882221748298f9b1dce3a220e5c19b07a2023c1bc419b892a013c14782170426066c26a80890172102c06c83350b2e16c40e5828f042e084c0e68eef00c60f120e6c62524d1072e24a804f00022c9c69f8d530522070c6ab419b892a013c0a4819b092a013c26a80890172102c19a85b3019e072c26a808908160cd42cb86250822217482982a10b85072e10981c509aa11540658c01265d033e24a83d1019d06f604783d10399066e26a84550ffd05a62cb8b1e814312f49be8412809f00040b480a1009e02c49498c988143066c0b480010142377c30b84ac814301a40cd828f092a30ac10981690002385c6818cfb19ee02842cf82911a11066e0b4804f060e0a3c0d58169092a066c01d8119037a37746ef911704ce417c6c641bd892a05a404f835b1bb9066e00082171a0d013e0278da702d31254044819b031a06f414781ab042602c40ef816927b249a40e586130c2e18847758ccd161e0a7a0b4c0b102d1077e24a819b051e084c031818d00020224583921518563e2c42d909d08224d8430982e50836077a172ceeb1a8e2c8c14fc8771de5077e6958d25014234b20dec19b009e0a3c0d582131d2e06f40e5c063010a0ec405f9269235e0cfc01d86170f3a1e6c0c7801700fe21240f992e9251e0a7c35084170396150c2c2889f0f7e))) (q (q (ReplayFast.packedGroup 6 0x3b2c725839301361932071c3a701c615443e4809b074e285450b896d1bc1038e2ef871d0d0a026c50f8a15142e28843ab8de0818700ac04484030b561cc417f8589039e1c1c2ef8687209102ae0378089235a100c2d581c101da038a017c07b017200ac0178403031a16ac58880e122bd00be017862d005602248d6807b015607d426d80c309b6048c0fa8613007a176c07e8e3b01c903f601e80fd03ca288c9bb8cc90dde33d2055c07b005e07d4316802b011246b426d80ab01850326588806f080603248ca93632632125c244826c818714e41d380c308e629da055c02b011246b426d802f0c5a14e403d8403023a01bc0fa84bb013602ac064c4df09b6032402691a904fa483421e411d805602248d684db005e18b429c8b1100de01ec0fa84bb031a46549b19319092e026c244826d015702ac71d8a1c81d701ec05c402f831a03ac01740e5a6ee339a017c02b011246b426d807b005e03942a88123023a1364751411d8f92307407e8e3c81cb00bc01584030b564c2c04491ad09b601ec0c685df01ca4654383868f0d220bec09181f5013628c4133811d1e36189c751411d81fa079431390b9143503f65c68b89198605d476040e5880616242a781a701c900be0158089235a136c03d84bb031a16ac04d811d0bba00bc383868f0d2214e417d81f51462099c07e80ab9106287460e8d38805f100c98584df0e3a465446485890a9e20ec305802f015604da08ec02b011246b404d84030b564c2c03d818d0bbe43bc2a883ad023a465434a86931da23a8c86c81e51aa20a74509411d80de4d8c98c848f01fb030c50e407b842200ae0c1802b000a3c9405d802b00f63202075c3e501f901ee015807b01d503f620185ab2616023407091990bbe0f2c1e380190d1e07e42c4919481ef06f48cc40eb9e0a010c04987ad212603ac670805d080616ac317930b0f2603dc6e6813900463d1a07bc0930f4e3e2c1a793d11e8d03ae124903302be3e549078d6480f700ac640807b01761e4c116407b8056320403d80ba816b0aac35b869880f700ac059862f08060924933806f1ef61ca42c4858d0b564c2c79f90830f5a3ef484987a710a62f74392815f0f2604bc00287a50f1a4c3c2af8557086210cc03d8f470e6a0474901407b897a4aec28a819501fa11d4439820f111a1ba4770402b8056060a023c16f16dd00ae02380eb016a03ac015807b053e083c8058c291816317c623817326720c4407b40eb80f60a7c0758b1106a2134c268818d057231aa075c02b053e03ac1588c0a81d70a7c03d818d01d60c1c62a803d0f9215440938c970c4e1034a0e839910ba218c42f8431001a1f9c40588e10362099403e829901aa0e4408a8c17266a317a015c291053e01ec05a862f031a323c134802a85230a7c148807a85734864835422d81d61fc2015c2cd0056100c2d5930b24ce182c39a858906d608b2075c4030b5618bc985808b0e5209241a88589206613441a590ed23260ae4343827b0a6e03aa03dc07b03050ac602e8c2a80f70a7c03d8c88837b038426f878280f70ac425e804700f6103c42d8853017618bc12481bd20650ac6023807b007a02ec588808b080606342d5862f04921ca430690330b1a1624647873502be1484901817f233230a463584c308fe4bc460b8431023b07a408f811d0d6e19b20c7c46b0a2101ee05a82b118d6063c605805d007a323c94e92ff081e4a5c5428c29182e217442f815f0322136c415883f11c24e045ae83c100f60c3462f81af066d063e1588c6b081e216c60583af007a020c02e8177031e2c040ba42b1808e18bc15884030b564c2c0c68023191d0ac60238c0b00ba483c5b48c16804723041f2801900462a7a156c6ef0141011e023829f80864162142c7f118ed05de0b9929682eb0ebc01e805d0106103c94b885d10be0a140ba8177107e23849aa83c1261210cc0f381e1035a4a2212bc0051e4907b682582e309020d520aad011273503c614e8a2a81db18b42d589f1080607042ef86fb01a707b4270842908e1011e0028c76805313541a84005808e0844023820b008e083c01480011902001404685ab09aa0d441a2800119c2034c3d3908281a701a40008f8b238a3d1a002c001000a3732029c06901a50016014800500a60ac42d583450116011c317879307a20ab400080ed0f4e2dd467040eda5ce024c0218e0a80a716ac0028345099e101c0008ee1008e18bc0aa8329120e09a413d9267121e0cac197890a800b0ac41e880470f260004770862f0b560014029824908161ca41a880f12616499c45a825709f203b42ef40539962337c65c8043262e0892002c001000a014c71340f18c5e0924205926706a2022c2d5829f024e177c07884f5070a0f3c00c8f7a84af3b841f390d5146d001612b8f71000a459a023c047042e506415840478052011c26a835101710ca615d86970e221422023c0011d6e060ca0c82b104320004a0c82b101720d442698ee106520794023814f03ea37345798e7685830f9c53842938bbe2824281424d8e2e4fbc50485de81a307947c7919101a21eda0e7c2f7070503460688076837b102c0af80ab037a145a014c00100523cfa029c043238100a600083d100a601a40e78793049a0a4c1198029058218bc156834d00860d6a1a6cd851c4e00e409c42c184660c548fc4029869e) (ReplayFast.packedGroup 6 0xcac198832d06661c9c56b82990e7e45f42dc8739204203b2199c21918ad0cc61d3847315550cae3a1832b05e50bfe3a182ff189a3a9c3938299043211ca17fc74305fe0cae393831d95ae0a6439f917d0b721ce4810839301db0e2c1c28a9b0d7a03b418e8a6885ff02c463742fb8e860bfc17d431d82ce064418e80011406209c24c84a510ea2b444638ace85f70bec662805d16410bee108841310ba423c10782fa85ff1c9c16042ef8e8614e493b80050c360bbc04582ff1d7e315c10c8e97074e11cc3778aaf20420264342871d068e10140008eae860f4bfc69d42ff8c360bca17dcc8d1d76318a179c0b119290bbe30d82ef05623312177c61b041e103c42e885b211e3e2c9e88ce91d763332175c413031f1014037872710b6063c9b58853044615fc819851907c50b36022813285932ddc02342c195ae16e4810829f84d603b2148d021058a06a492385de82f30954115829f274a2adc1d18178836f020430e8727045606dc14884c9042a361215cc22b052105e612a822b02f22a2a0dbc61d036d063e202806f0c361c9c431885b26d622dc429857f222a0f8c1f6818e855b3edc62042ab8afe032214fca8b0b722a1a148c5a505224e2214ccad70b722aaa148c8b90bf10a2e377916884fb09f475b861d1e9d09f6313861b1d9105ce0b98fcd011a0cd2135c73f0e720b143298f96832b065484242698a6a520a133cb111a15095e29b84ae81971344065424b8d024aca122c33106a503ae3aa80ea8483100438541258812049211fc40104d5032620280c8845b18c439941d1811a074210ec4591b6107b635094768047008c5a841d9810e1e3a0e7cb11071107060418858837b1954330871c83530e4409c41a78d4a1b643368429084a12d20cac4a122fd05de0bb8cd302c636da0bbc16f02ce32a2055cad715aa1d2455540058156085c0024139952e2a3c1998ab4826301148b44127821600d2076d04101da2b643ab8aae81db1d543a88aac81d71d1c55840e5949e28b451e40d1848a28a45198331145503360be824a818701bc0bb8902815702ec1058004815342543d6409d85c6474204ccaf915c22b4c3a68aaa805729643a58a5c80530e044898851043a1d4455d40058052001412b402980560864014407b899608fa014c02b042202e40028bdb00f600ac01485ab17c2026c0028211062a07d404c8005005600a4108831503ea0394588806f0e1a2f540e6848926310266037808905c64d8c9a48a190352042c04e803480f700a4015814f000a084418a81f508b207340724029827200a2017c09b142900a60c180eb005e01ec014920f00de00ac46b8005062a07d404c80c302b2039204cc06f005601440448098805302a4002807b17b600bc770831503ea056401480c301c902a6015800500f62f6c588831503ea02248d6840301520bdc0c280c309ae51ec23983a70b1a162453a866d07b20332054c02f0056013403d8089235a0ba403780ed015100be03d80b9005602248d684dd09be0014770807b00de2c4401788d707ca2d92017c4db062a00a402680ab02820902014c03d1e8e00a474f8e5d1a960e3c0ce829d0232066459981b0805300f479f8e771aca504c0ce829d05dd00160c1802b04320014015802f024e084404482cd0052034476d8f2f1b86336475681311cdd03460028127005600bc01482110292135401e81f51db63364756805d03ca055c7378d5b06520a7449980d0805300ac1a8802f00520ba40028127042207d40c68bc91db639bc6e18ead05d60c440f282c0824f060c0158219024d05de24483e2824f00ac017881f024e00ac04491ad0b5600bc5f082e9042207d4166817703ca0e9c2398a6f20fe189c6f041779d2e369c7608e4b02eb103c42e87cf0449049e015802f011216ac5f08211059a124c0938551075905ce36f8324805f00bc0c14139843200aa08ec119022701748e74111823235b207ecec11a724f646d3402f8056086401740e78aa22b32017c02f01d5038e0bb8174805f03f4071802b06a2039c1a782e9000a00bc05881f51d5a0794015834f031a02240028bc91b8639bc6da8311050229ca07ec02f000a3b6a073c02b005e00140738edb01623ab46e18e6f02d63cba073c0e3000a00bc01580b1081616ac07e81e502223cb41c7840b031a16ac83f86132616039c79741118056102c0c680050b563b647758b9d01cd03f60c68b811d523aac073c0e105e63062071c02f0056001405881f507ce3ab40f28366818718b406140cd88be044c16f86b70556047c2598b35061503260378903091e0f8a055c141019102668d683e5080607b2017c0eb01324f1c0158099019a00bc2ec915e805f00ac04491ad005e01bc02880ab08061b642d581d90a9a0d5408880d387ca4d22066d20f013102ae20180d2813300ac04491ad005e01bc5888403031a02ac07380e3030a135ca3d858d0bfe483413782c9019a026413e40e7815618b403d802b011246b40fa8b11080606341d380e3030a008426b947b0b1a16242ff826f0cda0aac08f86b7061502a61d381f50136039460e828b01523b2c72583930c9903961d38473142d038e055862d00f600ac30981f50a72026c50e8c1d1c7a039c05482ad1d9502ae03d802b005e06342d580e3013202aa071c18500423f3406183a703ea038c60e828b0152)) (q (ReplayFast.packedGroup 6 0x2dc7a58eb50c3a0e5c17f8219074e07fc0028f4b1b963bac73a822b0622011205bc04100561d0c05b8219074e11cc076861b03fe1d0c020802b016e03b430d821908e60e9c0238eeb01e24d14431886510161f84a4483bb1482053c08c8d2481e3010405b8743005603b430d82fb043211cc1d380471dd600146d28e490622290454b84ff06fe00a42538a9c81db00ac3a18041043211cc1d38047000a3b0c31390d6816f010401580470e86001429c80b70c361d0c17d40b78e863b0c31382fa808b2a5c9c78a86808302ec015c211008e3d1c0238005005601141078eeb00820e4c7b182cd281621943f08199032e057c84480ec80830e4c6348f15281604cc43280410fc2353c1108196808b011c002820f1dd60e4c05b80451dd60b34613840f10ba082c3fc8c35237e3112076c119182901166488ddb008a4b9c00087ad1e66424c0cb815f02c633bc819831b1d0902de6348ac11e2900ae108802a81534bfc6b9402b808e3d1c3a18539008e00147b1861b00563bac1c9827b155500ae0238c8f008e1d0c29c802b000a3d8c30d82cd18d231846a7814314ad00ae3a18539008e00141078eeb02b60e4c52b8a3f0b7200ac52e8303074a0dd451285ed1ec5011e3a18005016e011c05480ed04323b841d38473021a13540a4821702ae0ca40878727035237dc0788d32821f38b40788d68821b1d0c2398ee1000a043439381a91b4210fc723816713fa0aa4445410d9d7237440b58e7a81db03b40548047016e1d0c002810f0e4e04340988ee1074e11cc0d4817918a106a63a1861d156e1cfc8be8fcf052105e6770874308e60e9c26a800502f206a439f917d1f9e408416285df248e09f409c41a98e860e9c522814509fe23a46998029154612ac17e831d13fd05e6002829282631c5c9f78f93093a08540bc813103f609320bcc74305960b5c35283a90051043605b8047015203b408787270e86001408683a708e605e46288c230c3a059c14c8333156d05e605b8047015203b4087810d0e8611cc3938005008a024c3d3885313fa368430e81791b2104363938215021a04c66288c431862187415c410d8e4e04342d28e4702623642086c727075e02040868da1036e3642087c743000a3ae45f38beb190a0e5c1648dd109aa0bbc973824d0f5a3b841d39093032e06640af90891ad20a4c087873f22fa3f3c81082c50bbe491c13e81a8821f1d0c522810f11d200a455182fd063b0354548429395623f3c810829285df001475c82c91ba20e5c5f58be70e861c9497387af0f5a20c4849824d1dc20e9c0cb819902be143c8448d6905de09f45208aa7021e12441c042ef8e860e9c19880eb15f22a9419e848b01aa2a82126d3ef25460932164cb771d0504c674184c902ce17c43ec40a9842202dc02380ed041e3b841c9800502620b2406080a91902011404987ad2126065c0cc815f2112183c84d42eb88b2073a054c005041e3b8409880c10726082c17580a9184630c4621822521a646fa054c0450152024a175c15f02ce183c6df42c9816e03b41078c811dc20b2467041318726321497387ad2126065c0cc815f02ce04646e890891ad104362648167159103b605b8f04808f02dc3a180050a720434770839301da0cc41d3897902621bbc75d8aaf10fa221c81088490fc22ac457c87270d0a1c741a3804719ca101479492e90a1e2dba098cf430c3a3aca076c21101da02dc0868ee11e7e04c41d786ef224a39da098c0051e86321425e86ef026103b605b810d1dc20e4c3a18539000a3c241758727053203b409b80b119a104de0b7838727a1043610c80b70e8614e4107800505d6043439382ef05320e5c09b42ef8e8614e4086861d026f3acc62880450126391c7db87a6821b00147a18eb9097a08646428fab25ce35a43d690931d06425c5e78dd102be04540a180c7021a0d0409b42eb8e863a7c784861d072e1c9c14c42639f6e1caa076c0051e061d0c29c8e5d18ce020425e8f090e4e1d0c2d28039210645a43d38755103227142dc897a816f1d0c00280b704aa189c07683970002098c39382ef0a72290c10c83a702f22adc8be93a5266640cc53393f902ce363a131c0b700020e5c076862704aa1d0c00282eb063a08641d3841310c6219440587e104c63b7ca2781ff1b8d098e202806f0c4e098a195cb1117990c7605b80ed0c4e09543a182ff8a720bee10c833085d7290c05b41ff829229020aacfcf0e721b6419a40eda10e02de3a1800524ee0bec07680b703fe1c9c10c815483ff001476441559d2e0e9c2398ab70e7e45f47e79021058a177c9238138816f001462b80b70002104c0c78c4e81db0bfc05882ff02aa0bec07692770e860014107832b0e4e0304175839304160c7439f917d1f9e16e481082c503fe04e218ed33f156d0bae1758c5a85ff08440594139872604e2177c7430639055617d80ed24ee1d0c00282ef0e4e055462680b905fe08641d38473156e45f49998a6727f2059c6ce4155800a49dc17782fb02aa030405882eb18c90556002927705de0bec10887270e86301c0b7820f18b20e4c14c81550b720cce9998a6682ab29ac0aa8ab685f749dc00282fb04f90cae002840f159a083c432855118c61f841c98c4b02ea30b41be89e918350bee10880050c363252177cc6f04223a9a076d2770e86001429c82ef05f6) (ReplayFast.packedGroup 6 0x4104859f05023b6c1068eeb07ca5014218826a8503000476d85b707ca1f6c8a38fc7280a15248a5426b897a13a443e82291991093626185a5010e46fc3c883eb103508d6709805d11fe398a101ccd31c1e091c72f42018402080c058823519aa3984123c05d11fd08d61048182845312f45ad420384523c6410080b119aa08d402e8202846b23646dc823500023bec5d98bb708fa0edc0e58f1a846b08a410080b10002093478c82471df639842cf823504423c6a126c24d045308a478c424d816209347888cd500ba3ffc59086a10c422ecc0328ed0849b084c0c142479b72236466a4229800a3c5a110c47d076d085626d8b2483ff27ac8b341fb80023bda0f1c0011e5906de31e80050c7506a60008efc82db000479b41278c3e3cda089c3dd26f6049a078c3fb04d242ea076c61f1e3102966448c2908fe305a050c00100a248447564067817202ec033802d1d9602840008ead07ca044c084406781e200b475b82b102d9019625e935b00ca21f42cc8b5a80cb05bc25e935b10fa221c7c5885316b61f848e28065014a145c2ce819700ce4b741b7838c8187000475640a19d6e00b607690611e2e418405080ed01e200b40d480c3042606dc7338c4926b106de31281b7082621743878153006214dc02384bb1372142c92284311b1a1f3468f40c381da41840618492839314dc18240c3835218940169061014203b40a480c3074e091c52040c3817200040de8625082621943f08e3f01863b345b98d48818713540448405066a14dc0e187dd0a92030a0decb11175d00b60d4906101da1894209885d0f5200b20dbc4d5006106a607690611e09069e01f937682b7000466c40ef80023102050c0ed0142418478b40a181da4184786906101de03b405d80a11662084c76840a181e203bc0768625082621740fa83ab183a250c4a28a8325f616f40504045875e01147d740ef81da3c1479f80d901e2338425e816f1cee451411487b5014903b60ad80ed01de06860008f3482b702ec028921102b506669358c1882b702ec028808901da03c407783e51f8e501434984311eb63dac05581e319e103b605d80ef01da056c8a8855126b206560008e6e82b703bc05d80ed02b607d40008625183a065453f415b8c4a104c42e90530136056a0cac2810aa205e69ac8e6e82b70004312821302b60a042a893590b9239ac3798e5082b7189452b40ed817202ec08680b901de02ec3128113241e0f94a02934901da04646bc4139800231da098d34916be40ca089c08b07ca015c1e583c90ae202aa077c0ef1e9902ae5888295015503be05d808901e204c41f2920f1f8e501422d8f5117b62f7c6b280ab0232044c67040ab880a01bc9a4890315ee121c2468545015603ba098c0bb01e23c940ad8f2500c62f7c5ed8f5100a2454422a85370aa204c433482130ad63b8487b838f034204e2098c7dd1b9a0c540c18131007a2d3c0a7852482b7018c1d88f3f097a056c73b80870b3e50cc1098ee082b7060c5a7879d248a39da09ccf5117be35940e181190c863732098cd6503060a946e6410f8c0a0f8a07cc11501f103c67608f611e8e03c478880d919d63f64740410d87ca04267e39405120615148a540f181763d1c31280011e5e0f9490794051ade04640769349017103b6243848d140503ae8358fc5120502de0a080c71b0d02ae1a384870efa1b5c0d38334808f14dc6cd40458f760702020c7210afa15c41e740378e4e03b200dc0450056006c02085dd0501006e3a1803700360bec0204045800a00dc022872701da006c0158743008e02ec04483a70a721154055802902aa026c1874045806e006c0158743000a00040238045074e14e41508455017602e402880ab18320cac90880290ada01ec76f917d057604e2055c49d094e5012022c743074e0112023c2190083006c05d40378036001413e401b841e1d0c002801b006e1c9c07685390082408427f8a62808300ac3a182a1000a010439f917d1f9e16e416982c50bbe08448bd941101660324060813918b6380c021813280831d0c00280eb008100de00d820f00561d0c00280372042011c29c84f309fe13ec15087ff00021774055906b18f5011e02380b709c60ef43a188bf1fd60bb454a82e106122aac22a8a03159e1a0c06a844110de1e5c1c982a2808f06343a18047016f09ec04c4047837a40a437186a3117e1a14176866d152a2aac36a8a9b065e02847744037800a00ac000801b0e86011c29c82a1006e1cfc7e782d30bbe08448bd80ab0166032463d40378e86011c01b804184f600a201bc455016e1244253856d280a0f247cb8019006e0b1c000917b101e0f8463d401b841e00ac3a180050da60e4c00d8041204203c43a18195117e409c176818315022a340d785dd155103c604c87430211006e30d8005180606343a1853908aa000479b906b07ca48441f985690ada006c1a58405026e0722020c743008216e414f40418c361d0c02080f11eba04340878add0ea22b6a087c7470e962b62086d08d149a15b432440f180821d0c25e86ef09d626fc56e89c110fa1d2c40c8ad90b2e29342b685de81db1d0c16040eb84d6129c56540b7893a129c1e340458e860112055c001082621743d480930122010c68c920f1c45011e3a1827b008b0a7c055404181d62b7c557402b8e860014023802b0082)))) (q (q (q (ReplayFast.packedGroup 6 0x50b40f9812903260cbc766404f83c645442a8800102ee33648a8804f0002062479d8bcd1b8e01ec90a8d5a831301740c4404f841a115410884d50292142402782090cc248220c4c209042207da0bbc00102ee107c66e41778002115402e8c2b083e3ccc82285311abe1f7490a8dc680e702cc011879300e607e40398f0d19aa05dc5df820521161ed47c5885b213a3c7c29b818909aa052411a81c30062082406f86551daa38546aa82bb105d06266de80ff03123c54264892d0a0105de02e861702ee08241018235829213540b8840108fa14c43ed884f20f248d45c5417781fe05dc17c908a84072c8410140ff8112100423e84cf01fe07bc0888335209a0e14671818705b210d2039c0512422339c1f28051242208d47e3807304d704747ac423580a248449078d6c83f308441048f1d046a335a0fbc371030505be29881e923a241da059d277004602cc635816f191204e45a2911b24220f94835805726c600149048455000a07dc9ed821e82df05bc09c41bd9f123f0c85a416f991200142018b45223648441f2906b08aa006402b81f90b1248246498c0b00ba323c0fb8b2109aa18847ee413398160ac464740b380461e4c059816f18d600047868efb1e3200040de826b046e101400081bd0072022c13884d5066a16b42d78e95259604cc78d427180723c442f28db8846f101411b426b80c23c5a11bc08b099e094419a85ad0a6211f474a863f05a105be059802318d633540008f0d1df6456c0af816f03de3c42102c15f02de07bc78a41118a624dfa059c023016604440f181390002081479b800100721e4c0998bc915e23ce2102c0011e6e00040308f34822302cc04580230f2610145888111040a09ac11b8039223648441f2906b08aa03ac02b8903224e40cc8bd82c720ce12e429b8271101d09ae3c98b11080a022c6498237a4220f94835845507e615b46124205a4ee06560308c9481d70f9407541118f2608149e38b1119123d6c202808b07ca4d2423c81df233212ec0ca80ef078e121c2468f5d23b6020473f81110b4a420c47a87b0832b022c20283e516224d2423c81df233212044818667032a183a102c0611eb9079e0f382368403046482f401b8c26323c00d8c9683ef30a42288c8e80f3118c03c4105988e32548218c0a81873f1c2518c188047008c08280c283af10140bf84db206614bc111936883a701348ab81d30349041608280231d450416011879303ae022c588806f080a080400283e52692120423c8205017601447e39405021244a42b88af7090e04140fb8253837200d2102c3e5062602ea100c201080a01bc04583e501760144189811284034f1c271820106ba18dc03387430a720f945614201817601442028b110f260f9400182751f8d077e2d7917103bd074e0e9943c83af008c05c4173a25215c408240f784a6075a00ac015040903be1ed827480470804135802301620804135802301de1e4c07b806124ee083c64940f780c217840b9860f02be03dc64985131ae903de1f293490902240c9e384050116138c07b818b05a6164421a8667233103de1f29085080a4d2423c890300de2c440458275078e116c57b848d22e20aec07b858b21f209dc13d830a84eb15b4151417387ca4d242408903278e178402a845d079a15140b98583032b062c169859082e70f9448185e100aa11741e6854525c640ca06dc3250dba05ca011c0b3041a03bc059802301b60f947e38551083d036e06d83e5210a33c206dc3e5280a10c47e3920f0bc201cc675916b1102060c6648c9f0f8e0a7408c80da804702cc1fc802280e70f9403988c080471e4c07780b30046185c1f28fc70aa2104c42e885b211e414c7c584fd20863952011c023041209d2011c3e5280a10c402e8023210a485c0ca8e80853323ac6ee42759d0e065602e88ff0305000e1f2800280470f9401140ef81de0304058927718ed03be14c81950002336430b841310b63e2c42e9053211e000482180ef04ea0fe472840ef8c2e104c42d8f8b208603ba0cac2990002336446e8194853300040d08cd900020a64119840f10b6217c7c588e12086432c69042998532060a152d2151b850a6602e800105310a8e8d380e0853323fc737426b84d60a6493b82f285330804135829924ee0a8c05893c7191d0a8e124903302be02c41f28131111e1f847ca920f182d0a661359277000202c463b42959fa23062135c26b0401008e20083db004509ae13580b28527377c7b190751ed908866148c970442323a135c79304d60a4c15188eb00020a5414c920f19450a8e90a82a316b24a4c0028ced19b62c64150429384d623641494073a28e01cc8bd4293852633ca151c00119ba00ec08c83e5280a10c493c87cb238d0a4e149800119b2483c64f429385264a4c66c42a187ca50147e38089228e0bdc5b342938f262d640448b1719d60f948a382f71f8e2d9ca02426b8f2609ac1498ddf053f00146ee429385260834000829f052a01741508fe91e750a860028bcb1aba2f14218846708a6485c19c8f30853f0a7c7f48f68853f00149078d74853300149078ca0852b33740028cda8527385c679800519e109ae1358293032a483c693429384d6046401d8a85197909ae13580010526370c9078d048527046401d8a8519550a4626d83f684d709ac140c6f31dda0ffc207426b841a) (ReplayFast.packedGroup 6 0x1c402c80a50f2605840308075081e32544328c1704921f8408c82be80eb058401f83af00ea2b342078bfd10ba216c41f8c47077e167c21893df039e30a203ac161191d0166011800100b2017e79a800102c231da02cd277192601c400b802302c2018402c8c95049240cc0af81110e62305c64b8119245e427202cc07100c2008c0b0879300b22c44204801728f632541248243030a16240414059800201c4011807b00b2017c6ae8c791c42463c048811900161eac3c688e10f8e01d202cc02300b2029682d8c9280eb02940f940598046005c038807b00de0ef402c8409013e022c01f816100c201d4124903328f64c4c0bf920d078200d4420810b10be097484e8c96814b06bc03e407b800201c4011807b1e6a017e000809f007e0ebc0b08061185e2bbc576805f188101ee00b80710812008c3c98b1100de01ec0a880e301e602947b440f38bc214c408881ef008e280410e40e3802e1e4c011807100f605440378b110812027c0b0806100ea0296124943528f6163413782a723a203ca03ac03f075e312c5858c3b1612017e0ce8fb900be5194422883d022e046c03a81e10f22109a03dc06f162236ac204807b1dde324c97387af0f4e1e4407180a51f123a346f18df322724302071ce8703063b146ee407b80de2c44204816100c201ec052c249286a51ec2c4858d010709bc088847d0e6a05ba03dcc4b18c60da461d407181060844038808300460ef41049331159901c6041821100ba01c40418023185602947b0407180f61e4c00b8083099e02240718531000203ec83c8105038601c40ad410580e6337207dc40708023372071c5e100e6056a03dc083042200043c98023002e020c267808900f60834298904501f6101c83c81c300e204140718d5c820b000402e81f71a4233fc0948d4080e314c42679031044e01c408840fb800201cc79d84c10412388a03dc0010f2600fc2f0807b00e641146ae82011ce1038e90a8dc481071fc409987f1010502de0028c948107020c605405f8aba3ee43fb8107108a1f240e3805f0f22079a041c001002e0a1407181ee80f7166430b936110c622dc72b885b1f1637d402e81a703764fa4968908b01f60bc411e823b1029005e00b80b1010601ec00b8209004600fc1de800526625022041c10500f6001400b80230226020c97f8d7481070174002804d010623ac2078c2b1bb2217405b885e8107020c475829e8227008c0528016820b01ec00b8023000a3d6c052c209098d020e01f92a102be1ecc84581150f6a3b74136407b802e008c03d8cf304220ef404182092661020e01f93ff0c2e33c203dc07b002e008c052808300ba4bfc475840f1856376c42e885f1c0e35ca041c0231fd2020c02e88eb081e30ac6ec885d10be20fc47080ff25fe35c207fc04d279d0296011801700f6029407f8fe925fe23ac94b8d7b16d6378a07fc0170412008c00b807b014a060c12380ff2242349a07fcfe905324a84071c15f252d029604192ff11b24a5c6bb8b6b1bbd020e041803f075e185c9b08fa3283a21742728ef480f7008c00b807b04223d6a03dc13519ce3d747808bfd00ba06ac30b936125a2069c0dd93e910b608f411d823905e23e2c5b8939303d5005e93b8023002e1e4c03d8005014a322464983af191e12f420788b110b902960028c93000231dc644840b04922c440c2903328f61634137847d02fe057c01f80a51852047c26192f108620b9464b909d21a24bf203dc02300f6005c0028c8919261434000802318160a142f0803f16022bf462388d9081e076c0e5822080f7322401f8c0b16022bf4647840f01c60a3a00bd277002e008c6448c95000231dc07f807b081d03fe1d7847d25fe103c42e8c470b4a0d9460b81251851028e1568c7480f7216c5638c8e802f1fc464a80170fe204e200bc7f1181604cc011807b1912005c30d90a711d64a5c29a8c2902be344200bc05d007e0ebc20893ff283a069c0dd885d10b610dc21c843305e23e2c84580a301f608ec02e8083160242cc161801680f7008c03d806102c2325203dc02302c23254011816126c2216c7c58104809f10140378089089e11f4088828907c61b5c2c585b48047008c0278ea2804701ec0278022816703bc08940a18b6e043203dc04f0175008e0508023009e3af2039c23501fd013e01187930166013c0028073031206a40d081fb000201ec0588cce80f7352402e8baf023201ec6d981c3239e3be20e1c089068a0bdc29885b11d2a1f7203dcb5900f63be20d0c1fb041a02c41048001199e396c0ab8ecd00ba04a46d94189800a06840c48001038506260c4800503c608349de845522aa45440fc84d502921f7428482090675080e3468e1f0e3507e602e800103ee34840948cfe83ef00041524189800206240e1c0b119b10626000820d00ba078c832873d22aa30ac8228dc1025239b2039c04f000a02cc01180731e2e008c059804f00e602c43c98f0d19aa01745dc818917c208d42d88f1103862c843108f1a831308347308ed1025236e2039c79300a202c4908807282e7014420183e500063f1c1ed817282ef0174094c163064e4722039cce717ea483c150826b1ad9013e05980b10166008c039804f02520004667412980023bfc02e82091c1223fc72d407ba08a352408c816324261f0c05f87b50f7210c403f87cf2126)) (q (ReplayFast.packedGroup 6 0xf241e5806702124d244818af708b6121c0558fc522f6055481982c704264e6c04c40858012008c00186251e2a383c0ea8e5e80f73e6c5bc8679077247b40cf807a81070a04001407b90fe161a02fc625031e4b4a001c00100063cd40008003000a3cdc03d821700bd01ee002800100063cdc00480230002000c63b861f0899017e0048023000600b60c1861f00020754737400380e2017c03a8051010601bc045818d0012008c03d8085000600a61f2817306263f1c9a4810b04a5000e028806f080a2c44045818d04aa18dc016874302aa0f940018fc712065014894917b15ee084c1a383a300510216041805f021a01d2041c05f031a001403a805107ca4d2423c920f00de101404580b3079501ee9e3805f80be002478b405f80be085c0048f170012001478c807b0012008c47d8c6a80f70024730405f80123c5c0048023000a060c0768f1903aa398202dc009093612a42478a7b13ea29f408b8119082e11d48ef8444802f05a45f040098012139c00b4059842e055a004c0590432016c02c8009002e00040028edf00be0004002841110c6202c9ae81e5042e388a02fc0050002049a02dc0590012005c10c805e80b3002400b927700b6000401f8005075e31ec30f9345283a218c42d84311016016462d871727de308462085a527be482c63a405b8012005c02d821900be00140b6405f842e16dc9a28863116e202c42e803f0c3e50747808001075e02f472884851bd1016e0049277002e000401f8005075e31ec639861f268a0a5ca0e885d10c6216c60484391016303c02c8c5b01464db4610864106c90166002800118f6187ca448c40801301c4004821900bd002602f821700b20014778801700121044431880b0105002602f8217002e002402c8627000a016c72081e50f92154403d405b8012017c309805a80bf49dc05b805980e2005c02c8219210d016600b8009010a085c2db861f1e022c449a2885f11c2218c45b880b10ba1f9c01f941d075e02f402c805f0106379a02fc1e5169e01f400681b101aa4d7468e4059875e16dc9a28863116e187c780803f283a217405e885f11c21f9c218885b09c606348db814f00be113c0528d81169601646f740a583ca2d3c07c807c810b005c30f8f01268a218c45b885d007e507493b85b7075e02f46234009801201c65218016801300240389277043202da038c00900e200147ae4071802e01c40048005082a218c432880b0fc202147784071801249dc00b80050c26189c64a8005159a1544038840f10ba218c42d8865211e20fc40587e1230e3bc40378255000a0e3c85b815f2066088c12f81e5014a513c95d86e30bbe0fec10b809b1a32439c6c440a584463a140548df303a6376a038ce89081e216c43287e11de2143485b815f2066088c6f982928013005c30f934510ba218c1d785b71e0200fca0e88b7017a002410c9277188d00261d785b7002e187c780803f283a4d1442e8863116e02f493b80a500e2394c0628eeb0012085c6f34009a68a217c470861f075e07945a7908100fa41f400481910bce3ed205ec7f9271202f2062d34510c622dc30f806f080a11f41f1857f23da3952038c7f90cfe0ebc62e8c3f08664e2403840a5802e4d1443287e110c6202c05240bd8cfe021c2d2807108322072052c61f010b0e3ca3f40718ff2021c11593fd00e1020e60e935c80f7063458880050c26189c5e8907080eb421c00b407180e2093c40e85f90bee1b2429d917880e31a7434f85fa8037136c20383f6802f005c011801b20c100d631b80668037005c05c80350046005c002801b077a3b2c31d802a806b01c401a8023007e1c3402d8613283a10c4a158017003601d407e405b80b610c482e935480b7026c386803f0a7e016a03ac071002e006c01a8023007e1e4c0a782191c7e3a5c03d80750c26507421881cc80f700047558d9f02ea391203ac03f1622017c02dd1890aa2502200dc017017200d4038844f0b5e16b400b84cf000a00043c9805b170214c400d8e952505017e0a7842080b700d4002879300bd00d600b8023006a418202cc67f10a602149ef8bc30a7a029201ac0171d7a01c400b8023006a02e4002840f10ba20fc8c3885b00b234dc1838fb71a35016601f8005081e217441f83bf0862217c470885b0002013410c8e9700ea09b40a080c721b203fc10b80c500b602b47f081a50cae48347e483e300b101d6002840f10ba216c03d80751b4901ee3e78005075e0d9472585a506220af4761403580e2005c0118035017202f403d817f01061f6a05ec00125fe34c2041c40900de11f4087903280f701ec97f8cf880f701ec10c8e9680f7001406e807b042e343201ac071002e008c05c80352796369a01ac2191d2e001403d8035042e37f201ac00504323a5c261807b00020ebc01a8e4517e6103a01ac0890812086474b804d00de11f41f18577006a02f492c82171bc901ee764824d1c9501d61b68da880e3005c93b8c5480b33abc7558fb71c89005e03880b1002d006e267844f081201ea00bc071002e008c3c980590036103c42e87a925ce04e200dd27700ea0014041801b192902969ec81ed284d006e207801b191e063c64b40839622039c6be4075800a022c2678409066a01d47df807b8a620dac13c9079234d01d609c800500bf2c4411b40598046000402f8023002e) (ReplayFast.packedGroup 6 0x41e40148089049e50b460c82f70b624414346802d0cd902ce0bc8005007e027c112802880cb0a0c01f809f01be019422e8029241e044c04f83f903a600140bc8135016606740848069038504d60e98005026a014e0d38053021d04d69ad887d1f164f42089c3f91789019606f8173000a027c1fc81d302f203ec08e8137031e05ac09a806481bf001404f81130052037c05c820d0412074c094c177035e045407d8e310189044e01f8005013e05cc11280b9041a386c002908b0f6e238408981ef03a6017409484b08227432c089417382aa04740b9422588aa45441fc87dd28561a3429b80b90e36082470f403f850600fa0dac005035d00fe0b68005007e418204bc47304d100fe01f8029035e025c82281b502f208340e2c1c503a506d604b92a102f606040af80c7028201343c981b5014a11f4238801b018e45b407682de836b017484f924a80a7014c0d0418782160b9c03a403f800a00a415b8097041a074c0c380fb27a21ed43e781b527a21ed4847803f26b605e20c3c09f01be03ec9e887b5035e061c0bc41c3825203520dac10f044a068201fd3d10f6a013401f8459029e08240bb855d036a1f540884187897a423c1d7935b1f59025e0b681c7050609ac890809702f2027c01484070a62133c83c847d049e070c0c34097880e017404b8f8b02f2133c298828720f2028c8e481c301fd025e3cd90ca812b167c04a80970b8d09ae0e380fb007e0f7a134c1d30e3e0e9c12690da84bf02fc99e425d95660ba419a42538afa0a52127c0890689019e309862300cd093637686f302e9091e5fe816c8403167c7c14187899e101c83c8e990a4e1cdc3018201030d090e04684d5066904f61b18334803b13540468335003a04f2118d08f0de608c458240cb89aa0cd42d881f9019642ea11fc12903a508f67de91b484770d1c02040538622014a11bc5b30b6244c41e7423584f62aba113c219052108862f08372843b468c15d8697183108161b287b5239107c60f88182838b031417381148083015c02041c3838a070a06bc65901ad016610c805884030b5411f41fb89ba40320fcc4612055009e32e802681af194432b865308ce4cba021c04301ad07de1c7825e83e34e240624177821606a40bb807483df063c90a810e83db0b642c893068003000418a41eb80022fa20f3c0011ea5078e0008f4e83b700045ee41d780022f4a0e9c0011dc1073e0008c84839b000464141cb8002308a0e4c0011885071e0008d64837700045f541b180022f5a0d7c0011e9906a60008e2a834f000479341a1800239e20cec0011e9106460008f54831f00046b3418d80023aca0c4c00118f906160008f4082f3000479f417580023d120b9c00118fd05be0008f0a82db0004782416b80022cb20b4c0011ac5056e0008d6882af00046b041558002304209cc0011ad504d60008b2a826700047a5412780023d0a08fc0011ead04560008dcc82270004680411180023642087c0011b9d04360008dd0821700046c241098002372a083c0011b9104160008dd281ff00046df40fd80023ada07dc0011e8d03e60008f5081e700045ec40ed80022f7a073c0011ce5038e0008e6881bb000472e40d5800239d2062c0011ced02f60008e7c816f000473d40b380023c8a055c0011ab102a60008e18814b000479240a3800231c2050c0011e4102660008bc0810f000479540858002382a041c0011c4d01ee0008e2e80eb00046f540718002389202fc0011a25016e0008c30809f0004716404580023142014c0011901008e0008ce0802f00fc7d787b5107e011425d9226801313540a48506800744ec9ea8982800301d40048001002e3bec00b80090046000401491510aa205e40014029802e00047968017000200a40418eda8053084c014402d89ae09a2014c0170012008c00080030c4a30740c1803d005215443f68e6e8053005c00480230002000c312917700b6356a00bc071001200a40278f0d176a2c44037802d0112008c001862500be3b4473082271e22104c0b5885d1b72414c5f08171002e115c85d405f801200a40278f0d176a2c44037802d0806022401180030c4a0954109815303ea30741138f110826218c42d880b04c2099411183971e3614dc0e4870f1c9a24fc2c481f11b71013e01480030012008c0278b311da1016e08c934d0829013e10981830012008c60e80290006189473085cb044640cc0af804f1aa20cfc7ca404f800600240118183183a18940148e610b96088c819815f0b3e021c12a81f500de01340278db902fe0694788920d1f6a032449f404f8012008c0018625221d00a6027806f11ae014401680890051013e0508002805b013c00480011df600b402d91510aa2107c001402d809e00b400480230002000c7968b3104263b6a016c05b0012008c027802c80b705b4027c0090046095405c805b000616dc004802304aa18dc03d804f00ce021402f8f1080f70024011800304aa16dc04c405b80e2000c2db80090046095404c805b010a002400180230c4a06ac209885d10c6414c3fc88b7000600240118625000201ec730408580123c6202dc0030b6e00240118255013201bc31b80010c4a07d460e83ab128a250c54183fd14fe03242bf8f190b320a6c2098fb510c6021445b847d1dc6075c02d855b1b050266202806f0c6e022402893c707ca))) (q (q (ReplayFast.packedGroup 6 0x34c481848108f2077c13a9199078e183c26f916f02fa162c06a411383c6043600180c101490286001812701820282085c003003614d49e380ff041e021207fc0f700050386001801b0c6218cc07093c701ef039406e40e18c6618c400d80e101e3000c072c06103c503860e681850006067406e908301a609cc3d3846b02be4422008c0030022030414681ba81bb044c00140d585be0e6c35c8740819f1bbc3758eee817f1bbc0b592ba815b000c0c7806102b5028e31a9166811b12f4145408b8c46411a044c5b10b2502160bf899f1f4a085203dcb110ad23f140f685910cbe40cc16980e10315016625e83b1007207fa026c119203d00be00880c10375005e0f180a501f60ec42234009801a0024062400d800602c407e400980120454051838f04aa0c4410b80ab00060024051832d011207d4000802f04ba3fdc55f8a748013003400480ab000605b42048017044e11ac23e808b02ae028408c808c801b006c00480050146085c006812700e2063404280e6801b006c07e800503c6000c055816d075e01640a0821701460cb405683430976031c026807b00ea020c11585a51f6e2e6c3cd883d001a492203dc0a3010a031202cc0ab0012027a00dc0b100050026108805901460cb40a4821709aa0ca4055801b0012176c386802b08e60e9c09c80f700f50026051832d00b2052410b84d5065250ac05f80088037000c7ea84d5029210240bf834902760dec00d40bf89aa0cb42ba849b074e0392055c003016203f405591770aa208cc002818300a61fec0f881e28157026c00180b101460cb410b821d03ea00040e3811913ca284c867829d169a285a051c21903a5027e0458178811b033c9ee4045811a011204cc6b9073d025688e916a80970e5c07c404583f216c4121404385b64692008cb110131002e08c87eb002248ac8c787ab00161f1c021401182320a7402580a3039a4f74002879d039e01fc3f380c12452011400890688117071c449816c810b4e241158fc3100a0352033c5b700cd004e00983e9025501de03183b10072024c3d690930f561f1c47087af0a5a020408c80bf012a01dc3c581f3033e092a039c155028a072a034ceb123ee4302011c27d000a06bc31180fc8007000c0114049821a030407f4037831e02ac00280c102b500c603081328037086406d401789b605fc204800501163964297853506fe04fc012940704a21cea007c39d0c622d5487e86b501e1001e2f0850d006d000e0078b3b0036005c09b8007099e14c4001817303a6054c109909914a6021200dc003026e08bc0348172802f000c09b8173000e14c482280170292054c0184007800601241178173000e006c77580698c3228147d74049800e04d200dc007003604cc1098003000e05cc52980828007000c00380fa800703f459d8209000500c601881d2800705cc001812900d2012459d800f0aba14c4267816f013e04dc03988a71f0d01ce09b8fc322760372024c0030252003c2988b3b208a017c042804915ca485421887dd021501a60018129001e133c2988b3b208a04dc0b9806900be01ec0428049013e22aa034c003025201cc034800f0a622cec09b811d03a6054ca16909108621b8c47f80dd02e616649278845107a14b47c588490fea170208ec0031676003c822813702e6071c08e80f88253003c59d81730b6e014422a83cf041a080c9054003967608240014031838e04a408a40038306058c00784cf167600c48228003038d058e59d800f02e615448a882468007074c09b8003018904a605f8119242604a43da807f0f9e07cc197825e8253058c5899212813f1b8c376850702a6074a039c0a5001e2cec00d809f0f2601ca08ec6151065001e00382830052003c07e811d08b246dc10681d3041214340b985b70251047608e81c681ef0a7404d8a2a81eb0fec2d685af0b9a3a6a06fc2dd05960484241400f801e05e206ac1e503ed017623d81fa801f2cec00781c700ba031409b8177107e461c0b6405d81be074c09b8173018a08c40bb400f856e003c10681d2801f0adc09b8173001e017406a811111fe08240c340d5831205cc02680c700ba04dc2cc81a70de60adc07a80d511fe082404140f5865a1e4c04481370036027c71c84db02be06040bd81dd247e422c1928fa50f72196c3308a65212603dc5b78a27047217cc05e8a61048203d20c4c4b7028206240d9810f02c60c4402e82f483670b9c0a081148313050408884b7026e0684007c1b3001e06240d9c4c30b3208140e0800b0fae34a20d3d35b045221f20cac5a50341062600991d482ef1ed48214173835e0adc1088b3a82d748c425e92f282b3166c2ce92c882a3112c6a241378036078a09ac01b1ec5044e0f380c1034d04260ca81cc8173073c06080a2816718640ea406580c63a2a029c1e5007a23843f481b3169d00fe1f280a48037027c05c8283007e019420380050166138c00d802901120bdc06f81d30212483c0e981c500a504260448159041209ec10e825d04a6034206fc09f07f1006e0598065013e00a41fc801b03a600140d7803f038e08c43ce90ca8167001401f879300ca027c05980df021206240c281d7020e0fe4150816303a60284925832701cd04260028065007e411429884cf039a072c02e81c92132054411f40df874200140328407007e14c426784552416) (ReplayFast.packedGroup 6 0x6bc3c9824905ce46d40e9800f01f100c600281af000601242d980110f2616c4020916f278e00c499781e9009900c602180490b6600443c985b1008245bc3988005004e002c9049083241600c43d64043800601242d9801104aa1e4c2d8804122de4f1c3988249004e44bc1e780191ef6057c0da908301f21ebc3d387911f12010c06281c7014a42d403b4041800a01040d74049801604540018249059e00140d78fe7004e01048418af50f5a3ef407c91b502f1010e0058114806f009c01c800b01261eb40d7803181f2045411e8178804f000c0588028803f000c44b804e803b000c00580488037074c1c986ed214606f441440158a62133c2828359241500367f388768017006c014800b000a009c039400b80060074013801b003e074c0b6800d0106058401b92850016082c054400d8036016400680f90062005402140318086000c7f3803109aa101419a802702fe173c0154031801a03e200ec00300361e4c017805700ba016c018840500390176035815f0072007c0e990bd16dd015e036806b002b000c00f81d302fe057c02b8015017e05e200ac00302fe009c0b6801b00ba0052036c003004e01ac0b683af02fe00e40068175023e021c7b2406b801a03e40019089003e006c036812508fa0284841806b0f5d01b6001860f0006007c01c81d3014202347674057824e01e40994027803e009c0cd8057009b006c0264057804e006c00f800d2236015c07c81c70052000c0e981190726001484187ad2126064c0af80eb2065015e013801b003e484402b821e804f000c7f3808502fa00343c9801f003601b4002802f00e214e40e98027080a483c1f280d301b60574842847901de077c1e383351ede116c26f871d14b50216001860f004f000c3c9800d003e006c0368005005e01c40e980a101f2009c76780798dde4072038cfe7000610240bf84db02a2085419a837f010a24140ef406d801a03e4006801f003601b438f8029003e074c006801b0726093401c80930f5e1eb44189093215a065c186815f042a14e411a406d803e074c00d800d039a06440c2803900e2024c25e87af033a01ae4188078803f000c058801f0051010e3078002804f02e4001401f804e007c0528063231e071a00fc003012209243c9801f003201b403580a70286031c5ae9207262a0c7c8b682de803f000c190936d004e02441248005001a1e4c06682b500e6000c0a1840b03a2015422e854b2836007c308860900860abc2a38236804f000c0488249000a003403790330692057c04a80990072050c04987ad21263ef40138f95027205a480081568133025404c809f00060244124806f0692003404a853907ca292a04cc003012201bc0668b11000a1e4c063807307ca0274837409580060244124806f069240cc002840b001a1e4c0a5809508b22e8c175911b06460eac04c80c9254e184204cc003064211640b88b110b121634382866d016a43e204ac0030122052c0b884d516221e4c04a80c90b121c14284800309362cba04ac0030122052c26a82492066057c84c816d038e04646914091841e02260478058810f3f5c05e405b8006003402d811e8063000c0068031023d01e6001817f03a608541c986ef269d00be017800280e300e4528828b0321016e0608086806301840c84015800600c40ce400d8036005429b807102da115403c80df0052000c038816d002a016c38486fd0f2600341f2817120d6494c481400d8006003407b80031fce00e400a84d500e205b402d87090f26102c8cc90bb089211ac04987a710924ba4052407180e200a2041c16101b901c6006807080b30164001405b8052003400a84d500b601ce0b6807182c206ba02dc45523dd003600180150a6e135412a879302463e4c00686332596095c2ba81d3041610c422a85510ba605b41e1824300e6016c202800a80b303940d740158006005402c816d00e210240bf85350856344405088931be200da038c01b005200540b68059035e01761d7800502f2420c3d380fb03c6111c0624059802a010600d8029002f05840b640158006006c00a842b00820164001801b002e038400a842b049200443c980d305c640cc235848104ce0e6c0af86b9005205e401c80930f4e214c07d84bd203a1454371945080b305e401480fb014a01640624041836a0052013cf95031d005e00180e1002a10ac002801b07ca005c0d7802900061784040802721061e9c3d688491f7a0104041807101524f1403183d70b2e0aca020c849007202040f0817901e6076c07d80a5012a4aec9e2806307ae4ba4378841702b1009e84187ab11c243fc05240178006038400a80110f26015c1f280170492102c00d8027058e01b40d19073034a057c0e385130051009e00180e1002a00443c98277040e0f9400b80050036009c88985b30b6201048b7932f00ba07ec16f848f0131009e0018ff10b26009c026c1c700524a14052401780060b4c464808904590056001810b0036005c07f840500de0f949bd81d10006006c056810900721d0c09180910f5e1e9c3d6879110a63ef4078818503ce067404a92bb0342013421d81310b4a111c12282230029005e00180e10022042c00d879301aa044c050802921061e9c00b80b70182038a089c003080a0f940698479090e09d41e340d59fce000c070801102161e4c089840507ca)) (q (ReplayFast.packedGroup 5 0xd400e80070762074c0bc81af022a1d6c0f1400d80b2006c22e800d0033053410980c5002f018c00b879d0631005e000805922ee154402a806307621f9c0c1803d17320762008c1a900660682006c05900360054003917703a6026c22e8bc500920c4c0558055001a06fc0dc8041033203440158019004226841bb8016800f00dc014805920ca02ac01285e1008e096c8228039002212a401a800701f500960f19045029e016423191610e7a41948548055008e096c0dc80250056125c25482d70d4a06c40c58a0c808f060c02c80ab2152154403181ab007a07945a780530f3a20243f39281034200340458047017901660b6801f00af002400d4037811e006a019c03d25023e7c5a74025802a4194854856b04b6035c24b803680330c040748025003200cc0904005800a019a01ac00500690136002809680933f9c12e40439fce032a020cfe7047500e60028220804700140114001800a000201bcfe706ad00c600284728043001485040038042000a017d3c7000500ae7f38102804f10ac001401f8006001406c401da796000a00dc0050175005e0578002802b102c0014013800a06da008c0050c6d003e00280fc801b001410d400b83ea00160058115001a001400881e2801b06bc00780270072024c3d38f89001a059c00984c9004e00e40ff80c4801b003407d40118006009c047800b0bc201840868011002e0054087401780063f9c1f289030016034c23c93c7080a00bc3c981df00f641ac09e827f0bbd00560018027021a00449e3808f00c200e400b819c8023000c013808f00c21e4c01c800b002200540ce810f002f065405140158f26004400b801501f5005e8418026802b05b42f0802f0f260044086800b0f5e1e9c45b801502223f9c0018027075e10143c98081001616941318819020e12ec19a85ad0b5e3a54965810500561c9c30980f5055617d200ac0270072028c2d280c48023009c0b6801102c206bc001806f004e102401c800b01261ebc3d387911f1204540628069041e074a008c003004e05b40068039003a004404187ab11c2210405280c1250a43fc9ee83bf02b61e3408d811708de19fc05084c30866082c05b81eb003a00443d38f890f5e1e440138083025e095400f81e1035a155c18b81fd02ca04b2008d2e7004d003e0448026801b000c7f3800f0a6210242679079001a184c3c98005004e06bc00886e313f2005a008c027000a06bc01c82010189003e0068631000a00da006c003006201242d885b307f600443c980050812009c01c800b035e031408a80930f5a3ef400781790a62003474a852b01f200540af801a801f000c0058115000a) (q (ReplayFast.packedGroup 4 0x5b40078005183a002c00481d30006051c006801f02da279424f84a9280900360078c1d00162872001c00f183a001401d807d0f3a414c03f8f9b0aa23064218800c8003007c0b680130002001c2cf801d00a2000c002879301da03ec00883cf0ae2084c00781d3071e41b43218179002a0452008c4310f9a0454109801103a641b40bc400da38e0452004c38f002e0992001c01f02da000c013803b0f2603b408a802f005a0294997806308620402000c01d018a00040f1801f02da001c0078619001200648d787a31016003200cc063007d00260078619003e05b402883cb0aa20024403800da912084c0e940099f3a003a000c00100fa002405b879d0ff20032004c0010012003c05981e28013003c03a804f00121864115803b04c2201c40487f911c243d41dc4013801e03e4009801d183a003c04580179012238403e401381f2005c0098018803b046400340198426003c311933f21ad005e025800e802b00540214011802a0112006c1f1001d0016002800e800f001c0e3400980be001e00d8009003e05b490780a5001e018c02c8007003602ac8bb8551001a00640a6821300021174008801701ce453c05e4019801a016400d80ab000e00c499f804d0e3e004c0c28191019e008c55a400d80b2006c22e801900361d0c02c80ab001a) (ReplayFast.packedGroup 1 0x2b801b035e031400e80070002000c005800f183a00ec00f816d14be030c0178551001e30740c18259014a1e8c0324003803e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31185 : (runProg 6 (evenMask 217) (s31185,get4 s31185 0) p31185).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6427 := (m.poolC false [20, 45] [58] 0 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6437 := (m.poolC false [20, 53] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h4 h8 h14 h16 h36 h38 h39 h48 h52 h68 h72 h80 h85 h86 h102 h104 h108 h116
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31185 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3538,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1066 u22 22),(R Z5020 u36 36),(R Z1066 u22 22),(R Z1066 u22 22)⟩,⟨(R u101 Z1995 101),(R (R Z6692 u52 52) u116 116),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2841,Z7512,Z2841,Z2841⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3745,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u72 Z1244 72),(R Z5402 u48 48),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u108 Z2205 108),(R (R (R Z7012 u52 52) u104 104) u116 116),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2955 57),(R (R (R Z7623 u52 52) u85 85) u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4124 u14 14),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1426 91),(R (R Z6087 u52 52) u116 116),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2374,(R Z7180 u104 104),Z2374,Z2374⟩,⟨Z3192,Z7740,Z3192,Z3192⟩⟩,⟨⟨Z766,Z4536,Z766,Z766⟩,⟨(R u91 Z1596 91),Z6460,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2606,(R Z7307 u85 85),Z2606,Z2606⟩,Z3313⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3579,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1147 86),(R Z5085 u14 14),(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨(R u57 Z2083 57),Z6923,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨Z2873,Z7536,Z2873,Z2873⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3789,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1329,(R Z5718 u48 48),Z1329,Z1329⟩,⟨(R u108 Z2263 108),Z7050,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7647,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R Z4176 u14 14),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨Z1483,Z6190,Z1483,Z1483⟩,⟨Z2424,(R Z7218 u85 85),Z2424,Z2424⟩,⟨Z3209,(R Z7770 u104 104),Z3209,Z3209⟩⟩,⟨⟨Z852,(R Z4587 u36 36),Z852,Z852⟩,⟨(R Z1653 u80 80),Z6514,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u37 Z2712 37),(R Z7335 u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1173,(R Z5144 u14 14),Z1173,Z1173⟩,⟨(R Z2139 u44 44),(R Z6962 u85 85),(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u57 Z2918 57),Z7566,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z424 1),Z3835,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u27 Z1377 27),(R Z5767 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2284 37),Z7108,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z3110 57),(R (R Z7678 u52 52) u116 116),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z702,(R Z4288 u48 48),Z702,Z702⟩,⟨(R u86 Z1528 86),Z6270,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u57 Z2499 57),Z7239,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3263,(R Z7805 u104 104),Z3263,Z3263⟩⟩,⟨⟨Z933,(R Z4667 u48 48),Z933,Z933⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6572 u104 104),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2774 u38 38),Z7365,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3410⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3692,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R Z1224 u8 8) u22 22),(R Z5185 u14 14),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨Z2160,Z6989,Z2160,Z2160⟩,⟨(R u121 Z2939 121),(R (R (R Z7593 u52 52) u85 85) u116 116),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z488,Z3880,Z488,Z488⟩,⟨Z1394,Z5870,Z1394,Z1394⟩,⟨Z2325,(R (R (R Z7148 u52 52) u104 104) u116 116),Z2325,Z2325⟩,⟨Z3155,(R (R (R Z7708 u52 52) u104 104) u116 116),Z3155,Z3155⟩⟩,⟨⟨(R u16 Z725 16),Z4464,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R u27 Z1558 27),(R Z6401 u85 85),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2562 u52 52),(R Z7266 u104 104),(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3296,(R (R Z7843 u52 52) u116 116),Z3296,Z3296⟩⟩,⟨⟨(R u4 Z992 4),Z4732,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨Z1815,(R Z6617 u104 104),Z1815,Z1815⟩,⟨Z2806,(R (R Z7394 u52 52) u116 116),Z2806,Z2806⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3547,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u86 Z1133 86),(R (R Z5063 u14 14) u36 36),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨(R u101 Z1999 101),Z6892,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2854,Z7522,Z2854,Z2854⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3750,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5550 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2251 108),(R (R Z7023 u52 52) u116 116),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2975 121),(R (R (R Z7628 u52 52) u85 85) u116 116),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4140 u14 14),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1430 91),Z6093,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2380 u102 102),Z7187,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3196,(R Z7746 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R Z772 u80 80),Z4548,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u16 Z1614 16),(R (R Z6477 u52 52) u116 116),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2632,Z7318,Z2632,Z2632⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3598,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1151,(R Z5115 u14 14),Z1151,Z1151⟩,⟨(R u121 Z2102 121),(R (R Z6928 u52 52) u116 116),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2881 u52 52),(R (R (R Z7542 u52 52) u104 104) u116 116),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R u72 Z332 72),Z3811,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1347,(R Z5732 u48 48),Z1347,Z1347⟩,⟨(R u108 Z2267 108),Z7058,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7654,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z639 u14 14),Z4212,(R Z639 u14 14),(R Z639 u14 14)⟩,⟨(R Z1498 u85 85),Z6200,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2431,(R Z7224 u85 85),Z2431,Z2431⟩,⟨Z3225,(R Z7774 u104 104),Z3225,Z3225⟩⟩,⟨⟨(R Z878 u85 85),Z4608,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1657 u80 80),Z6523,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u37 Z2720 37),Z7341,(R u37 Z2720 37),(R u37 Z2720 37)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3642,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1184,(R (R Z5149 u14 14) u36 36),Z1184,Z1184⟩,⟨(R u108 Z2144 108),(R Z6968 u85 85),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2925 57),(R Z7573 u85 85),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u65 Z441 65),Z3854,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1381 91),(R Z5782 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2291 37),(R (R Z7124 u52 52) u116 116),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3117 57),(R (R Z7683 u52 52) u116 116),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z706,Z4308,Z706,Z706⟩,⟨(R u86 Z1537 86),Z6284,(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨(R u121 Z2525 121),Z7248,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3268,(R Z7809 u104 104),Z3268,Z3268⟩⟩,⟨⟨(R u27 Z945 27),Z4680,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1760 u102 102),(R (R Z6588 u52 52) u116 116),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7371 u104 104),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3708,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u86 (R u72 Z1230 72) 86),(R Z5294 u48 48),(R u86 (R u72 Z1230 72) 86),(R u86 (R u72 Z1230 72) 86)⟩,⟨Z2168,Z6996,Z2168,Z2168⟩,⟨(R u121 Z2943 121),(R (R Z7597 u85 85) u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z499,Z3885,Z499,Z499⟩,⟨(R u27 Z1398 27),Z6057,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R (R Z2351 u14 14) u38 38) u48 48),Z7161,(R (R (R Z2351 u14 14) u38 38) u48 48),(R (R (R Z2351 u14 14) u38 38) u48 48)⟩,⟨Z3168,Z7721,Z3168,Z3168⟩⟩,⟨⟨(R u16 Z729 16),(R Z4488 u48 48),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u27 Z1565 27),(R Z6410 u85 85),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2573,(R Z7270 u104 104),Z2573,Z2573⟩,⟨Z3300,(R (R Z7849 u52 52) u116 116),Z3300,Z3300⟩⟩,⟨⟨(R u4 Z1006 4),(R Z4908 u14 14),(R u4 Z1006 4),(R u4 Z1006 4)⟩,⟨(R u37 Z1882 37),(R Z6623 u104 104),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2811,(R Z7492 u85 85),Z2811,Z2811⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3568,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u86 Z1137 86),(R Z5074 u14 14),(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),(R Z6909 u104 104),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39)⟩,⟨Z2858,(R (R Z7527 u52 52) u116 116),Z2858,Z2858⟩⟩,⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z3763,(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5607,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2255 108),Z7029,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2979 121),(R Z7632 u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4148 u14 14),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1455,(R (R Z6153 u52 52) u116 116),Z1455,Z1455⟩,⟨(R (R Z2403 u39 39) u48 48),Z7206,(R (R Z2403 u39 39) u48 48),(R (R Z2403 u39 39) u48 48)⟩,⟨Z3201,(R (R Z7759 u52 52) u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4564 u36 36) u48 48),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1621,Z6484,Z1621,Z1621⟩,⟨(R Z2642 u116 116),(R (R Z7324 u85 85) u104 104),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3603,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1160,(R Z5123 u14 14),Z1160,Z1160⟩,⟨Z2117,(R Z6951 u104 104),Z2117,Z2117⟩,⟨Z2894,(R (R Z7553 u52 52) u116 116),Z2894,Z2894⟩⟩,⟨⟨(R u72 Z382 72),Z3817,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1353,(R Z5737 u48 48),Z1353,Z1353⟩,⟨(R u108 Z2271 108),(R Z7087 u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7659,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z644,Z4240,Z644,Z644⟩,⟨Z1504,Z6222,Z1504,Z1504⟩,⟨(R u108 Z2462 108),Z7229,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3245,Z7788,Z3245,Z3245⟩⟩,⟨⟨(R Z904 u22 22),Z4644,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6538 u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 Z2738 101),Z7350,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3663,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1199,(R (R Z5156 u14 14) u36 36),Z1199,Z1199⟩,⟨Z2150,(R Z6974 u104 104),Z2150,Z2150⟩,⟨(R u121 Z2930 121),(R Z7579 u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z462,Z3861,Z462,Z462⟩,⟨(R u91 Z1385 91),(R Z5819 u48 48),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2307 101),(R Z7129 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3136 121),(R (R Z7693 u52 52) u116 116),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z716,Z4412,Z716,Z716⟩,⟨(R u86 Z1541 86),Z6362,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2541,(R (R Z7253 u52 52) u116 116),Z2541,Z2541⟩,⟨Z3275,(R (R (R Z7814 u52 52) u104 104) u116 116),Z3275,Z3275⟩⟩,⟨⟨(R u91 Z971 91),Z4700,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1765,(R Z6607 u104 104),Z1765,Z1765⟩,⟨Z2784,(R Z7375 u104 104),Z2784,Z2784⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3716,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1236,(R Z5353 u36 36),Z1236,Z1236⟩,⟨(R Z2191 u44 44),(R Z7001 u104 104),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u57 Z2947 57),(R Z7602 u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z507,Z4080,Z507,Z507⟩,⟨(R u27 Z1402 27),(R Z6069 u104 104),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2356,(R (R Z7167 u52 52) u116 116),Z2356,Z2356⟩,⟨Z3175,(R (R Z7728 u52 52) u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u16 Z734 16),Z4512,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R u27 Z1572 27),(R Z6427 u85 85),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2587,Z7284,Z2587,Z2587⟩,Z3304⟩,⟨⟨(R Z1036 u68 68),(R Z4915 u14 14),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u101 Z1894 101),(R (R Z6658 u52 52) u116 116),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2821,(R (R (R Z7497 u52 52) u85 85) u116 116),Z2821,Z2821⟩,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3574,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u86 Z1141 86),(R (R Z5078 u14 14) u36 36),(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨(R u57 Z2070 57),Z6914,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2863,(R Z7531 u104 104),Z2863,Z2863⟩⟩,⟨⟨(R u86 (R u72 Z285 72) 86),Z3782,(R u86 (R u72 Z285 72) 86),(R u86 (R u72 Z285 72) 86)⟩,⟨Z1307,(R Z5671 u36 36),Z1307,Z1307⟩,⟨(R u108 Z2259 108),Z7037,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z2998,Z7640,Z2998,Z2998⟩⟩,⟨⟨(R u16 (R u4 Z576 4) 16),(R Z4160 u14 14),(R u16 (R u4 Z576 4) 16),(R u16 (R u4 Z576 4) 16)⟩,⟨Z1467,Z6160,Z1467,Z1467⟩,⟨(R (R Z2407 u39 39) u48 48),Z7213,(R (R Z2407 u39 39) u48 48),(R (R Z2407 u39 39) u48 48)⟩,⟨Z3205,(R (R Z7764 u52 52) u116 116),Z3205,Z3205⟩⟩,⟨⟨(R (R u16 (R (R Z803 u8 8) u14 14) 16) u48 48),(R Z4576 u36 36),(R (R u16 (R (R Z803 u8 8) u14 14) 16) u48 48),(R (R u16 (R (R Z803 u8 8) u14 14) 16) u48 48)⟩,⟨Z1628,Z6494,Z1628,Z1628⟩,⟨(R u37 Z2703 37),(R Z7330 u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3341⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3619,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1164,(R (R Z5131 u14 14) u48 48),Z1164,Z1164⟩,⟨Z2135,Z6956,Z2135,Z2135⟩,⟨(R Z2909 u104 104),(R (R Z7561 u52 52) u116 116),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104),Z3825,(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104)⟩,⟨Z1357,Z5750,Z1357,Z1357⟩,⟨(R u108 Z2275 108),(R (R Z7099 u85 85) u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u108 Z3097 108),(R Z7665 u104 104),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z666,(R Z4276 u36 36),Z666,Z666⟩,⟨(R (R Z1524 u14 14) u22 22),Z6245,(R (R Z1524 u14 14) u22 22),(R (R Z1524 u14 14) u22 22)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z7234 u52 52) u116 116),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3258,(R (R Z7793 u52 52) u116 116),Z3258,Z3258⟩⟩,⟨⟨(R u86 Z916 86),(R Z4659 u48 48),(R u86 Z916 86),(R u86 Z916 86)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6556 u52 52) u116 116),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2754,(R (R Z7358 u52 52) u116 116),Z2754,Z2754⟩,Z3386⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3670,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1208,(R (R Z5175 u14 14) u48 48),Z1208,Z1208⟩,⟨(R u108 Z2156 108),Z6982,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2934 121),(R Z7586 u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z481 u14 14),Z3868,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u91 Z1390 91),(R Z5850 u48 48),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2316 101),(R (R Z7141 u52 52) u116 116),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3143 121),Z7699,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z720 u80 80),Z4436,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u86 Z1546 86),(R (R Z6387 u52 52) u116 116),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2558,(R Z7257 u104 104),Z2558,Z2558⟩,⟨(R Z3289 u48 48),(R (R Z7833 u52 52) u116 116),(R Z3289 u48 48),(R Z3289 u48 48)⟩⟩,⟨⟨(R u91 Z980 91),Z4716,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1799,(R (R (R Z6613 u52 52) u104 104) u116 116),Z1799,Z1799⟩,⟨(R u86 Z2792 86),Z7389,(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3469⟩⟩,⟨⟨⟨(R (R (R u4 Z163 4) u8 8) u36 36),Z3722,(R (R (R u4 Z163 4) u8 8) u36 36),(R (R (R u4 Z163 4) u8 8) u36 36)⟩,⟨(R u86 Z1240 86),Z5371,(R u86 Z1240 86),(R u86 Z1240 86)⟩,⟨(R u108 Z2198 108),Z7006,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z2951 57),(R (R Z7609 u85 85) u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z511,Z4108,Z511,Z511⟩,⟨(R u91 Z1422 91),Z6077,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2365,Z7176,Z2365,Z2365⟩,⟨Z3181,Z7736,Z3181,Z3181⟩⟩,⟨⟨Z761,(R Z4526 u48 48),Z761,Z761⟩,⟨(R u91 Z1586 91),(R Z6437 u85 85),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2591 u116 116),(R (R Z7289 u52 52) u116 116),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3309⟩,⟨⟨(R (R Z1041 u68 68) u116 116),Z4991,(R (R Z1041 u68 68) u116 116),(R (R Z1041 u68 68) u116 116)⟩,⟨(R u101 Z1899 101),Z6678,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2830 u39 39),Z7506,(R Z2830 u39 39),(R Z2830 u39 39)⟩,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3539,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1067 u22 22),(R Z5038 u48 48),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u101 Z1996 101),(R (R Z6696 u52 52) u116 116),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2843,Z7513,Z2843,Z2843⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3746,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1245,Z5404,Z1245,Z1245⟩,⟨Z2214,(R Z7013 u104 104),Z2214,Z2214⟩,⟨(R u57 Z2956 57),(R Z7624 u85 85),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4128 u14 14),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1427 91),(R (R Z6088 u52 52) u116 116),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2376 u102 102),Z7183,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3193,(R Z7742 u104 104),Z3193,Z3193⟩⟩,⟨⟨Z768,Z4539,Z768,Z768⟩,⟨(R u91 Z1597 91),Z6469,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2613,Z7310,Z2613,Z2613⟩,Z3315⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3589,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1148,(R Z5086 u14 14),Z1148,Z1148⟩,⟨(R u121 Z2093 121),(R Z6924 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2874,Z7537,Z2874,Z2874⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3791,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1330,Z5724,Z1330,Z1330⟩,⟨(R u108 Z2264 108),Z7051,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7648 u52 52) u116 116),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z618,(R Z4180 u14 14),Z618,Z618⟩,⟨(R Z1494 u85 85),Z6192,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2427,(R (R Z7219 u85 85) u104 104),Z2427,Z2427⟩,⟨Z3210,(R Z7771 u104 104),Z3210,Z3210⟩⟩,⟨⟨(R u65 Z859 65),(R Z4588 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1654,(R (R Z6517 u52 52) u116 116),Z1654,Z1654⟩,⟨(R u37 Z2714 37),Z7337,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3637,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1180,(R Z5146 u14 14),Z1180,Z1180⟩,⟨(R Z2140 u44 44),(R (R Z6963 u85 85) u104 104),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2921 57),(R Z7568 u85 85),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z429,Z3839,Z429,Z429⟩,⟨(R u91 Z1378 91),(R (R Z5770 u36 36) u48 48),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2285 37),(R (R Z7114 u52 52) u116 116),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z3111 57),Z7680,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z703,Z4297,Z703,Z703⟩,⟨(R u86 Z1531 86),(R (R Z6277 u52 52) u116 116),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u57 Z2503 57),(R (R Z7244 u52 52) u116 116),(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3264,(R Z7806 u104 104),Z3264,Z3264⟩⟩,⟨⟨Z936,(R Z4668 u48 48),Z936,Z936⟩,⟨(R Z1737 u38 38),Z6577,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7366 u52 52) u116 116),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3412⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3694,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R Z1225 u8 8) u22 22),(R Z5189 u14 14),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨Z2161,Z6990,Z2161,Z2161⟩,⟨(R u121 Z2940 121),(R Z7594 u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z491,Z3881,Z491,Z491⟩,⟨(R u27 Z1395 27),Z5871,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2329,(R Z7149 u104 104),Z2329,Z2329⟩,⟨Z3158,(R Z7709 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u16 Z726 16),Z4468,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u27 Z1559 27),(R Z6405 u85 85),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2563 u52 52),(R Z7267 u104 104),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3297,(R (R Z7844 u52 52) u116 116),Z3297,Z3297⟩⟩,⟨⟨(R u4 Z995 4),(R Z4904 u14 14),(R u4 Z995 4),(R u4 Z995 4)⟩,⟨Z1817,(R Z6619 u104 104),Z1817,Z1817⟩,⟨Z2807,Z7395,Z2807,Z2807⟩,Z3479⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3550,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u86 Z1134 86),(R Z5064 u14 14),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨(R u101 Z2000 101),(R (R Z6897 u52 52) u116 116),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2855,(R Z7523 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3752,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5583,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2252 108),Z7024,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2976 121),(R (R (R Z7629 u52 52) u85 85) u116 116),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4142 u14 14),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1446,Z6095,Z1446,Z1446⟩,⟨(R Z2381 u102 102),(R Z7202 u85 85),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3197,(R Z7747 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R Z773 u80 80),Z4552,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u16 Z1616 16),(R (R Z6478 u52 52) u116 116),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨Z2636,(R Z7320 u85 85),Z2636,Z2636⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3599,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1152,(R Z5116 u14 14),Z1152,Z1152⟩,⟨(R u121 Z2106 121),Z6929,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2884 u52 52),(R Z7543 u104 104),(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R u72 Z334 72),Z3813,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1349,(R Z5734 u48 48),Z1349,Z1349⟩,⟨(R u108 Z2268 108),(R (R Z7064 u52 52) u116 116),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3052,Z7655,Z3052,Z3052⟩⟩,⟨⟨(R Z640 u14 14),(R Z4216 u36 36),(R Z640 u14 14),(R Z640 u14 14)⟩,⟨(R Z1499 u85 85),(R Z6201 u104 104),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2432,(R Z7225 u85 85),Z2432,Z2432⟩,⟨Z3231,(R Z7775 u104 104),Z3231,Z3231⟩⟩,⟨⟨Z883,Z4616,Z883,Z883⟩,⟨(R Z1658 u80 80),Z6525,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u101 Z2729 101),Z7342,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3644,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1194,(R (R (R Z5150 u14 14) u36 36) u48 48),Z1194,Z1194⟩,⟨(R u108 Z2145 108),(R Z6969 u85 85),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2926 57),(R (R (R Z7574 u52 52) u85 85) u116 116),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z450 65),Z3858,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1382 91),(R Z5785 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2294 37),Z7125,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z3118 57),(R (R Z7684 u52 52) u116 116),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z707,Z4380,Z707,Z707⟩,⟨Z1538,(R Z6349 u85 85),Z1538,Z1538⟩,⟨(R u121 Z2529 121),(R Z7249 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3269,(R Z7810 u104 104),Z3269,Z3269⟩⟩,⟨⟨(R u27 Z951 27),Z4684,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R Z1761 u102 102),Z6592,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2780,(R Z7372 u104 104),Z2780,Z2780⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3712,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u86 Z1231 86),Z5309,(R u86 Z1231 86),(R u86 Z1231 86)⟩,⟨Z2170,(R (R Z6997 u52 52) u116 116),Z2170,Z2170⟩,⟨(R u121 Z2944 121),(R Z7599 u85 85),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z501,Z3891,Z501,Z501⟩,⟨(R u27 Z1399 27),Z6059,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R (R Z2353 u14 14) u38 38) u48 48),(R (R Z7163 u52 52) u116 116),(R (R (R Z2353 u14 14) u38 38) u48 48),(R (R (R Z2353 u14 14) u38 38) u48 48)⟩,⟨Z3172,(R (R Z7723 u52 52) u116 116),Z3172,Z3172⟩⟩,⟨⟨(R u16 Z731 16),Z4500,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R u27 Z1566 27),(R Z6416 u85 85),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2577,(R Z7271 u104 104),Z2577,Z2577⟩,⟨Z3301,(R (R Z7850 u52 52) u116 116),Z3301,Z3301⟩⟩,⟨⟨(R Z1011 u52 52),(R Z4910 u14 14),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u37 Z1883 37),(R Z6624 u104 104),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2813,(R (R Z7493 u85 85) u104 104),Z2813,Z2813⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3569,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u86 Z1138 86),(R Z5075 u14 14),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u39 39) u48 48),Z6911,(R (R (R (R Z2035 u8 8) u38 38) u39 39) u48 48),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u48 48)⟩,⟨Z2859,Z7528,Z2859,Z2859⟩⟩,⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),Z3775,(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5616 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2256 108),(R (R Z7031 u52 52) u116 116),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2980 121),Z7633,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z560,(R (R Z4150 u14 14) u36 36),Z560,Z560⟩,⟨Z1456,(R (R Z6154 u52 52) u116 116),Z1456,Z1456⟩,⟨(R (R Z2404 u39 39) u48 48),(R Z7207 u104 104),(R (R Z2404 u39 39) u48 48),(R (R Z2404 u39 39) u48 48)⟩,⟨Z3202,Z7760,Z3202,Z3202⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),(R Z4568 u36 36),(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨(R u16 Z1622 16),Z6485,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R Z2644 u116 116),(R Z7327 u85 85),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3604,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1161,(R Z5125 u14 14),Z1161,Z1161⟩,⟨Z2122,Z6953,Z2122,Z2122⟩,⟨Z2900,Z7555,Z2900,Z2900⟩⟩,⟨⟨(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104),Z3820,(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104)⟩,⟨Z1354,Z5747,Z1354,Z1354⟩,⟨(R u108 Z2272 108),(R (R Z7091 u52 52) u116 116),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z7661 u104 104),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z647,Z4263,Z647,Z647⟩,⟨Z1507,Z6224,Z1507,Z1507⟩,⟨Z2464,(R Z7230 u104 104),Z2464,Z2464⟩,⟨Z3246,Z7789,Z3246,Z3246⟩⟩,⟨⟨(R Z906 u22 22),(R Z4652 u48 48),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6553 u52 52) u116 116),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u101 Z2740 101),Z7353,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3665,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1200 u85 85),(R (R Z5158 u14 14) u48 48),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2152,Z6976,Z2152,Z2152⟩,⟨(R u121 Z2931 121),(R Z7582 u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z463,Z3862,Z463,Z463⟩,⟨(R u91 Z1387 91),(R Z5847 u48 48),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2310 101),Z7132,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3137 121),Z7694,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z717,Z4416,Z717,Z717⟩,⟨(R u86 Z1543 86),(R Z6371 u104 104),(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨Z2547,Z7254,Z2547,Z2547⟩,⟨Z3277,(R Z7815 u104 104),Z3277,Z3277⟩⟩,⟨⟨(R u91 Z973 91),Z4704,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z1786 u36 36) u39 39),(R Z6608 u104 104),(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨(R u86 Z2786 86),(R Z7376 u104 104),(R u86 Z2786 86),(R u86 Z2786 86)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3718,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u72 Z1237 72),(R Z5356 u48 48),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R Z2193 u44 44),Z7003,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2948 57),(R (R Z7606 u85 85) u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z508,(R Z4084 u36 36),Z508,Z508⟩,⟨(R u27 Z1403 27),(R Z6070 u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2358,(R (R Z7168 u52 52) u116 116),Z2358,Z2358⟩,⟨Z3178,(R (R Z7729 u52 52) u116 116),Z3178,Z3178⟩⟩,⟨⟨Z739,(R Z4516 u36 36),Z739,Z739⟩,⟨(R u91 Z1580 91),(R Z6428 u85 85),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2588 u116 116),Z7285,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3305⟩,⟨⟨(R Z1037 u116 116),(R Z4918 u14 14),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1895 101),(R (R Z6659 u52 52) u116 116),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2824,(R Z7499 u85 85),Z2824,Z2824⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 (R Z1143 u85 85) 86),(R Z5079 u14 14),(R u86 (R Z1143 u85 85) 86),(R u86 (R Z1143 u85 85) 86)⟩,⟨(R u57 Z2074 57),Z6915,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2867,Z7533,Z2867,Z2867⟩⟩,⟨⟨(R u86 (R u72 Z287 72) 86),Z3783,(R u86 (R u72 Z287 72) 86),(R u86 (R u72 Z287 72) 86)⟩,⟨Z1319,(R Z5689 u48 48),Z1319,Z1319⟩,⟨(R u108 Z2260 108),(R Z7040 u85 85),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7641,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u16 (R u4 Z582 4) 16),(R (R Z4164 u14 14) u48 48),(R u16 (R u4 Z582 4) 16),(R u16 (R u4 Z582 4) 16)⟩,⟨Z1469,(R Z6182 u85 85),Z1469,Z1469⟩,⟨Z2414,(R Z7215 u85 85),Z2414,Z2414⟩,⟨Z3206,(R (R Z7765 u52 52) u116 116),Z3206,Z3206⟩⟩,⟨⟨Z830,(R Z4580 u36 36),Z830,Z830⟩,⟨Z1641,Z6498,Z1641,Z1641⟩,⟨(R u37 Z2706 37),Z7332,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3351⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3620,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1167,(R Z5136 u14 14),Z1167,Z1167⟩,⟨Z2136,Z6957,Z2136,Z2136⟩,⟨(R (R Z2910 u104 104) u116 116),(R (R Z7562 u52 52) u116 116),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104),Z3829,(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104),(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104)⟩,⟨Z1358,Z5751,Z1358,Z1358⟩,⟨Z2276,(R Z7102 u85 85),Z2276,Z2276⟩,⟨(R Z3100 u116 116),Z7673,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z668,Z4280,Z668,Z668⟩,⟨(R (R Z1525 u14 14) u22 22),Z6250,(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨(R u57 Z2490 57),Z7236,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3259,Z7794,Z3259,Z3259⟩⟩,⟨⟨(R u86 Z920 86),(R Z4660 u48 48),(R u86 Z920 86),(R u86 Z920 86)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6558,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2755,Z7359,Z2755,Z2755⟩,Z3390⟩⟩,⟨⟨⟨Z88,Z3689,Z88,Z88⟩,⟨Z1210,(R (R Z5176 u14 14) u48 48),Z1210,Z1210⟩,⟨(R u108 Z2157 108),Z6983,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2935 121),(R Z7588 u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z482 u14 14),Z3873,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R u91 Z1391 91),(R Z5851 u48 48),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2317 101),Z7142,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3144 121),(R (R Z7701 u52 52) u116 116),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4444 u48 48),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1549,(R (R Z6388 u52 52) u116 116),Z1549,Z1549⟩,⟨Z2559,(R (R Z7261 u52 52) u116 116),Z2559,Z2559⟩,⟨Z3291,(R (R Z7837 u52 52) u116 116),Z3291,Z3291⟩⟩,⟨⟨(R u91 Z982 91),Z4720,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1812,(R (R (R Z6614 u52 52) u104 104) u116 116),Z1812,Z1812⟩,⟨(R u86 Z2794 86),Z7390,(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3470⟩⟩,⟨⟨⟨(R (R (R u4 Z164 4) u8 8) u36 36),Z3724,(R (R (R u4 Z164 4) u8 8) u36 36),(R (R (R u4 Z164 4) u8 8) u36 36)⟩,⟨(R u86 (R u72 Z1241 72) 86),Z5386,(R u86 (R u72 Z1241 72) 86),(R u86 (R u72 Z1241 72) 86)⟩,⟨(R u108 Z2200 108),Z7007,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u57 Z2952 57),(R (R Z7610 u85 85) u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4115,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1423 91),Z6079,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2367,Z7177,Z2367,Z2367⟩,⟨Z3186,(R (R Z7737 u52 52) u116 116),Z3186,Z3186⟩⟩,⟨⟨Z763,(R Z4527 u48 48),Z763,Z763⟩,⟨(R u91 Z1590 91),(R Z6438 u85 85),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2592,Z7290,Z2592,Z2592⟩,Z3310⟩,⟨⟨Z1055,(R Z5005 u48 48),Z1055,Z1055⟩,⟨(R u101 Z1901 101),(R (R Z6689 u52 52) u116 116),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2831 u39 39),(R (R Z7508 u52 52) u116 116),(R Z2831 u39 39),(R Z2831 u39 39)⟩,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3545,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1068,(R Z5061 u14 14),Z1068,Z1068⟩,⟨(R u101 Z1997 101),Z6889,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2845,Z7516,Z2845,Z2845⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3747,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u72 Z1246 72),(R Z5535 u48 48),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2222,(R Z7014 u104 104),Z2222,Z2222⟩,⟨(R u121 Z2973 121),(R Z7625 u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4136 u14 14),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1428 91),Z6089,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2377 u102 102),(R (R Z7184 u52 52) u116 116),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3194,(R (R (R Z7744 u52 52) u104 104) u116 116),Z3194,Z3194⟩⟩,⟨⟨Z770,Z4540,Z770,Z770⟩,⟨(R u91 Z1598 91),Z6471,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2616 u52 52),(R Z7312 u104 104),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3316⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3591,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1149,(R (R Z5108 u14 14) u48 48),Z1149,Z1149⟩,⟨(R u121 Z2096 121),Z6926,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2875,(R Z7540 u104 104),Z2875,Z2875⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3792,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1331,(R Z5725 u48 48),Z1331,Z1331⟩,⟨(R u108 Z2265 108),(R Z7055 u85 85),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7649,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z634,(R Z4184 u14 14),Z634,Z634⟩,⟨(R Z1495 u85 85),Z6194,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2429,(R Z7222 u85 85),Z2429,Z2429⟩,⟨Z3211,(R (R (R Z7772 u52 52) u104 104) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z866 65),(R Z4596 u48 48),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1655 u80 80),(R (R Z6518 u52 52) u116 116),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u37 Z2716 37),Z7338,(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3639,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1182,(R Z5147 u14 14),Z1182,Z1182⟩,⟨(R Z2141 u44 44),(R Z6966 u85 85),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z2923 57),(R Z7569 u85 85),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u65 Z434 65),Z3840,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1379 91),(R (R Z5773 u36 36) u48 48),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2287 37),Z7116,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z3112 57),Z7681,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z704,Z4299,Z704,Z704⟩,⟨(R u86 Z1534 86),(R (R Z6278 u52 52) u116 116),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u121 Z2516 121),Z7245,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3265,(R Z7807 u104 104),Z3265,Z3265⟩⟩,⟨⟨(R u27 Z938 27),(R Z4671 u48 48),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1752,Z6579,Z1752,Z1752⟩,⟨(R (R Z2777 u22 22) u38 38),Z7367,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3696,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1227 u8 8) u22 22),(R Z5192 u14 14),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2162,Z6992,Z2162,Z2162⟩,⟨(R u121 Z2941 121),(R Z7595 u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z495,Z3883,Z495,Z495⟩,⟨(R u27 Z1396 27),Z5872,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2335,(R Z7150 u104 104),Z2335,Z2335⟩,⟨Z3160,(R (R Z7719 u52 52) u116 116),Z3160,Z3160⟩⟩,⟨⟨(R u16 Z727 16),Z4472,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u27 Z1560 27),(R Z6406 u85 85),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2565 u52 52),(R (R (R Z7268 u52 52) u104 104) u116 116),(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3298,(R (R Z7845 u52 52) u116 116),Z3298,Z3298⟩⟩,⟨⟨(R u4 Z1001 4),(R Z4905 u14 14),(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨(R u108 Z1846 108),(R Z6621 u104 104),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2808,(R Z7489 u85 85),Z2808,Z2808⟩,Z3483⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3563,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u86 Z1135 86),(R (R Z5066 u14 14) u48 48),(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u39 39) u48 48),Z6900,(R (R (R (R Z2032 u36 36) u38 38) u39 39) u48 48),(R (R (R (R Z2032 u36 36) u38 38) u39 39) u48 48)⟩,⟨Z2856,Z7525,Z2856,Z2856⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3756,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5601 u48 48),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2253 108),Z7025,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2977 121),(R Z7630 u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4144 u14 14),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1447,Z6105,Z1447,Z1447⟩,⟨Z2382,Z7203,Z2382,Z2382⟩,⟨Z3198,(R (R Z7755 u52 52) u116 116),Z3198,Z3198⟩⟩,⟨⟨(R Z774 u80 80),(R Z4556 u36 36),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u16 Z1618 16),(R (R Z6479 u52 52) u116 116),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2639,(R Z7322 u85 85),Z2639,Z2639⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3601,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1157,(R (R Z5117 u14 14) u36 36),Z1157,Z1157⟩,⟨(R u121 Z2109 121),Z6930,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2887,(R Z7544 u104 104),Z2887,Z2887⟩⟩,⟨⟨(R u72 Z335 72),Z3814,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1350,(R Z5735 u48 48),Z1350,Z1350⟩,⟨(R u108 Z2269 108),Z7065,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R (R Z3073 u44 44) u52 52),(R (R Z7656 u52 52) u116 116),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R Z642 u14 14),(R Z4227 u48 48),(R Z642 u14 14),(R Z642 u14 14)⟩,⟨Z1500,(R Z6203 u104 104),Z1500,Z1500⟩,⟨Z2433,(R Z7226 u85 85),Z2433,Z2433⟩,⟨Z3233,(R (R Z7783 u52 52) u116 116),Z3233,Z3233⟩⟩,⟨⟨Z887,(R Z4624 u48 48),Z887,Z887⟩,⟨Z1659,Z6534,Z1659,Z1659⟩,⟨(R u101 Z2732 101),Z7343,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3645,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1195 u85 85),(R (R Z5154 u14 14) u36 36),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2147 108),Z6972,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2928 57),(R Z7577 u85 85),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z455,Z3859,Z455,Z455⟩,⟨(R u91 Z1383 91),(R Z5788 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2296 37),Z7126,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z3124 57),Z7688,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z714,(R Z4384 u36 36),Z714,Z714⟩,⟨Z1539,(R Z6350 u85 85),Z1539,Z1539⟩,⟨(R u121 Z2532 121),Z7251,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3271,(R (R (R Z7812 u52 52) u104 104) u116 116),Z3271,Z3271⟩⟩,⟨⟨(R u27 Z954 27),Z4688,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1762,Z6596,Z1762,Z1762⟩,⟨Z2781,(R (R (R Z7373 u52 52) u104 104) u116 116),Z2781,Z2781⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3713,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u72 Z1233 72),Z5341,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2181,Z6998,Z2181,Z2181⟩,⟨(R u121 Z2945 121),(R Z7600 u85 85),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z504,(R Z3934 u36 36),Z504,Z504⟩,⟨(R u27 Z1400 27),Z6065,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R Z2354 u14 14) u38 38),Z7164,(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,⟨Z3173,Z7724,Z3173,Z3173⟩⟩,⟨⟨(R u16 Z732 16),Z4504,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u27 Z1570 27),(R (R Z6417 u85 85) u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2584,(R (R Z7279 u52 52) u116 116),Z2584,Z2584⟩,⟨Z3302,(R (R Z7851 u52 52) u116 116),Z3302,Z3302⟩⟩,⟨⟨Z1016,(R (R Z4911 u14 14) u36 36),Z1016,Z1016⟩,⟨(R u37 Z1885 37),Z6654,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2815,(R Z7495 u85 85),Z2815,Z2815⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3570,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u86 Z1139 86),(R Z5076 u14 14),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48),Z6912,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48)⟩,⟨Z2861,Z7529,Z2861,Z2861⟩⟩,⟨⟨(R (R (R Z272 u14 14) u22 22) u38 38),Z3776,(R (R (R Z272 u14 14) u22 22) u38 38),(R (R (R Z272 u14 14) u22 22) u38 38)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5634 u48 48),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2257 108),(R (R Z7032 u52 52) u116 116),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2981 121),Z7634,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z565,(R (R Z4152 u14 14) u36 36),Z565,Z565⟩,⟨Z1457,(R (R Z6155 u52 52) u116 116),Z1457,Z1457⟩,⟨(R Z2405 u48 48),Z7209,(R Z2405 u48 48),(R Z2405 u48 48)⟩,⟨Z3203,Z7761,Z3203,Z3203⟩⟩,⟨⟨(R (R u16 (R (R Z799 u8 8) u14 14) 16) u48 48),(R Z4572 u36 36),(R (R u16 (R (R Z799 u8 8) u14 14) 16) u48 48),(R (R u16 (R (R Z799 u8 8) u14 14) 16) u48 48)⟩,⟨(R u16 Z1623 16),Z6489,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2646,(R (R (R Z7328 u52 52) u85 85) u116 116),Z2646,Z2646⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1162,(R Z5127 u14 14),Z1162,Z1162⟩,⟨Z2126,Z6954,Z2126,Z2126⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z7557 u52 52) u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R (R u72 (R Z402 u68 68) 72) u104 104),Z3823,(R (R u72 (R Z402 u68 68) 72) u104 104),(R (R u72 (R Z402 u68 68) 72) u104 104)⟩,⟨Z1355,Z5748,Z1355,Z1355⟩,⟨(R u108 Z2273 108),(R Z7096 u85 85),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u108 Z3090 108),(R Z7662 u104 104),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z656,Z4264,Z656,Z656⟩,⟨Z1513,Z6238,Z1513,Z1513⟩,⟨(R u108 Z2467 108),Z7232,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3251,(R (R Z7791 u52 52) u116 116),Z3251,Z3251⟩⟩,⟨⟨(R Z908 u22 22),(R Z4656 u48 48),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6554 u52 52) u116 116),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2748 u85 85),(R Z7354 u104 104),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3666,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1201,(R (R Z5165 u14 14) u48 48),Z1201,Z1201⟩,⟨(R u108 Z2154 108),(R (R Z6978 u52 52) u116 116),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2932 121),(R (R (R Z7584 u52 52) u85 85) u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z475,Z3864,Z475,Z475⟩,⟨(R u91 Z1388 91),(R Z5848 u48 48),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2311 101),(R (R Z7133 u52 52) u116 116),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3138 121),Z7695,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z718 u80 80),Z4428,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u86 Z1544 86),(R (R Z6385 u52 52) u116 116),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2548,Z7255,Z2548,Z2548⟩,⟨Z3279,(R Z7816 u104 104),Z3279,Z3279⟩⟩,⟨⟨(R u91 Z977 91),Z4709,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1787 u36 36) u39 39),(R Z6609 u104 104),(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R u86 Z2788 86),(R (R Z7384 u52 52) u116 116),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3447⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3719,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u86 Z1238 86),(R Z5363 u36 36),(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨(R Z2194 u44 44),Z7004,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2949 57),(R (R Z7607 u85 85) u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z509,(R Z4095 u48 48),Z509,Z509⟩,⟨(R u27 Z1404 27),(R Z6071 u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2361,(R (R Z7169 u52 52) u116 116),Z2361,Z2361⟩,⟨Z3179,Z7730,Z3179,Z3179⟩⟩,⟨⟨Z742,Z4520,Z742,Z742⟩,⟨(R u91 Z1584 91),(R Z6430 u85 85),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2589 u116 116),(R (R Z7287 u52 52) u116 116),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3306⟩,⟨⟨(R (R Z1038 u68 68) u116 116),Z4948,(R (R Z1038 u68 68) u116 116),(R (R Z1038 u68 68) u116 116)⟩,⟨(R u101 Z1896 101),(R (R Z6660 u52 52) u116 116),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2827 u39 39),Z7503,(R Z2827 u39 39),(R Z2827 u39 39)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3577,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 (R Z1144 u85 85) 86),(R (R Z5081 u14 14) u48 48),(R u86 (R Z1144 u85 85) 86),(R u86 (R Z1144 u85 85) 86)⟩,⟨(R u57 Z2076 57),Z6916,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2868,Z7534,Z2868,Z2868⟩⟩,⟨⟨(R u86 Z290 86),Z3784,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1324,(R Z5713 u36 36),Z1324,Z1324⟩,⟨(R u108 Z2261 108),Z7042,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7642,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4172 u14 14),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1470,Z6185,Z1470,Z1470⟩,⟨Z2417,(R Z7216 u85 85),Z2417,Z2417⟩,⟨Z3207,Z7766,Z3207,Z3207⟩⟩,⟨⟨(R u1 Z836 1),(R Z4584 u36 36),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1647,Z6500,Z1647,Z1647⟩,⟨(R u37 Z2708 37),Z7333,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3352⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3632,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1168,(R (R Z5138 u14 14) u36 36),Z1168,Z1168⟩,⟨Z2137,(R Z6959 u85 85),Z2137,Z2137⟩,⟨(R (R Z2911 u104 104) u116 116),(R (R Z7563 u52 52) u116 116),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨Z406,Z3830,Z406,Z406⟩,⟨(R u27 Z1367 27),Z5752,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u37 Z2278 37),(R (R (R Z7103 u52 52) u85 85) u116 116),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3105,(R (R Z7674 u52 52) u116 116),Z3105,Z3105⟩⟩,⟨⟨Z669,Z4284,Z669,Z669⟩,⟨(R (R Z1526 u14 14) u22 22),Z6254,(R (R Z1526 u14 14) u22 22),(R (R Z1526 u14 14) u22 22)⟩,⟨(R u57 Z2493 57),Z7237,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3260,(R Z7803 u104 104),Z3260,Z3260⟩⟩,⟨⟨(R u86 Z922 86),(R Z4664 u48 48),(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1712,Z6560,Z1712,Z1712⟩,⟨Z2758,Z7360,Z2758,Z2758⟩,Z3403⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3690,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1219,(R (R Z5177 u14 14) u48 48),Z1219,Z1219⟩,⟨(R u108 Z2158 108),Z6986,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2936 121),(R (R Z7589 u85 85) u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z484 u14 14),Z3874,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u91 Z1392 91),(R Z5852 u48 48),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2320 101),Z7143,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3149 121),Z7702,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z723 u80 80),Z4456,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1553,Z6389,Z1553,Z1553⟩,⟨Z2560,Z7262,Z2560,Z2560⟩,⟨Z3292,(R (R Z7838 u52 52) u116 116),Z3292,Z3292⟩⟩,⟨⟨Z985,Z4724,Z985,Z985⟩,⟨Z1813,(R (R (R Z6615 u52 52) u104 104) u116 116),Z1813,Z1813⟩,⟨(R u86 Z2797 86),(R (R Z7392 u52 52) u116 116),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3471⟩⟩,⟨⟨⟨(R (R (R u4 Z166 4) u8 8) u36 36),Z3742,(R (R (R u4 Z166 4) u8 8) u36 36),(R (R (R u4 Z166 4) u8 8) u36 36)⟩,⟨(R u86 Z1242 86),Z5393,(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨(R u108 Z2201 108),(R Z7010 u104 104),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2953 57),(R (R Z7611 u85 85) u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4116,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1424 91),(R (R Z6085 u52 52) u116 116),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2368,Z7178,Z2368,Z2368⟩,⟨Z3187,Z7738,Z3187,Z3187⟩⟩,⟨⟨Z764,(R Z4528 u48 48),Z764,Z764⟩,⟨(R u91 Z1591 91),(R Z6439 u85 85),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2593 u116 116),Z7291,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3311⟩,⟨⟨(R Z1063 u22 22),Z5008,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R u101 Z1902 101),(R (R Z6690 u52 52) u116 116),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2837,Z7510,Z2837,Z2837⟩,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3546,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u86 Z1132 86),(R Z5062 u14 14),(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨(R u101 Z1998 101),Z6891,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2853,(R (R Z7518 u52 52) u116 116),Z2853,Z2853⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3749,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u72 Z1247 72),Z5538,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u108 Z2250 108),Z7022,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2974 121),(R (R (R Z7627 u52 52) u85 85) u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4138 u14 14),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1429 91),Z6091,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2379 u102 102),Z7185,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3195,(R Z7745 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R Z771 u80 80),Z4544,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1606,Z6476,Z1606,Z1606⟩,⟨(R Z2618 u52 52),(R (R Z7316 u52 52) u116 116),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3593,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1150,(R Z5113 u14 14),Z1150,Z1150⟩,⟨(R u121 Z2100 121),Z6927,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2879,(R Z7541 u104 104),Z2879,Z2879⟩⟩,⟨⟨(R u72 Z331 72),Z3810,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1345,Z5728,Z1345,Z1345⟩,⟨(R u108 Z2266 108),Z7057,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7650,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z637,(R Z4188 u14 14),Z637,Z637⟩,⟨Z1496,Z6196,Z1496,Z1496⟩,⟨Z2430,(R (R (R Z7223 u52 52) u85 85) u116 116),Z2430,Z2430⟩,⟨Z3219,(R Z7773 u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u65 Z872 65),Z4605,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1656 u80 80),Z6521,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u37 Z2719 37),(R (R Z7339 u52 52) u116 116),(R u37 Z2719 37),(R u37 Z2719 37)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1183,(R (R Z5148 u14 14) u36 36),Z1183,Z1183⟩,⟨(R Z2143 u44 44),(R (R (R Z6967 u52 52) u85 85) u116 116),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u57 Z2924 57),(R (R Z7570 u85 85) u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u65 Z437 65),Z3841,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1380 91),(R Z5778 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2290 37),Z7118,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z3116 57),(R (R Z7682 u52 52) u116 116),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z705,Z4300,Z705,Z705⟩,⟨(R u86 Z1535 86),Z6282,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u121 Z2519 121),Z7246,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3266,(R (R (R Z7808 u52 52) u104 104) u116 116),Z3266,Z3266⟩⟩,⟨⟨(R u27 Z941 27),(R Z4672 u48 48),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1759 u102 102),Z6580,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7368,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3707,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u86 Z1229 86),Z5264,(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨Z2163,(R Z6993 u104 104),Z2163,Z2163⟩,⟨(R u121 Z2942 121),(R Z7596 u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z497,Z3884,Z497,Z497⟩,⟨(R u27 Z1397 27),Z6053,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R Z2350 u38 38) u48 48),(R (R Z7159 u52 52) u116 116),(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,⟨Z3166,Z7720,Z3166,Z3166⟩⟩,⟨⟨(R u16 Z728 16),(R Z4476 u36 36),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u27 Z1564 27),(R Z6408 u85 85),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2567 u52 52),(R Z7269 u104 104),(R Z2567 u52 52),(R Z2567 u52 52)⟩,⟨Z3299,Z7846,Z3299,Z3299⟩⟩,⟨⟨(R u4 Z1003 4),(R Z4907 u14 14),(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z6622 u104 104),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨Z2810,(R Z7490 u85 85),Z2810,Z2810⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3564,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u86 Z1136 86),(R Z5069 u14 14),(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨(R (R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39) u48 48),Z6908,(R (R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39) u48 48),(R (R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39) u48 48)⟩,⟨Z2857,Z7526,Z2857,Z2857⟩⟩,⟨⟨Z247,Z3757,Z247,Z247⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5604,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2254 108),(R (R Z7027 u52 52) u116 116),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2978 121),(R Z7631 u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4146 u14 14),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1449,Z6128,Z1449,Z1449⟩,⟨Z2401,Z7205,Z2401,Z2401⟩,⟨Z3200,Z7756,Z3200,Z3200⟩⟩,⟨⟨(R Z775 u80 80),(R Z4560 u36 36),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u16 Z1620 16),(R (R Z6480 u52 52) u116 116),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R Z2641 u116 116),(R Z7323 u85 85),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3602,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1158,(R (R Z5120 u14 14) u48 48),Z1158,Z1158⟩,⟨Z2112,Z6950,Z2112,Z2112⟩,⟨Z2889,(R Z7545 u104 104),Z2889,Z2889⟩⟩,⟨⟨Z352,Z3816,Z352,Z352⟩,⟨Z1352,(R Z5736 u48 48),Z1352,Z1352⟩,⟨(R u108 Z2270 108),Z7083,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R Z3074 u52 52),Z7658,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R Z643 u14 14),(R Z4228 u48 48),(R Z643 u14 14),(R Z643 u14 14)⟩,⟨Z1501,Z6214,Z1501,Z1501⟩,⟨Z2434,Z7228,Z2434,Z2434⟩,⟨Z3234,(R (R Z7787 u52 52) u116 116),Z3234,Z3234⟩⟩,⟨⟨Z898,Z4636,Z898,Z898⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6536,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u101 Z2734 101),(R (R Z7349 u52 52) u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3661,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1196 u85 85),(R (R Z5155 u14 14) u36 36),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2148,Z6973,Z2148,Z2148⟩,⟨(R u57 Z2929 57),(R Z7578 u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z459,Z3860,Z459,Z459⟩,⟨(R u91 Z1384 91),(R Z5798 u48 48),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2304 101),Z7128,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3132 121),Z7691,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z715,(R Z4396 u48 48),Z715,Z715⟩,⟨(R u86 Z1540 86),Z6358,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2537,Z7252,Z2537,Z2537⟩,⟨Z3273,(R (R (R Z7813 u52 52) u104 104) u116 116),Z3273,Z3273⟩⟩,⟨⟨(R u91 Z967 91),Z4696,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1763 u102 102),(R Z6606 u104 104),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u86 Z2783 86),(R Z7374 u104 104),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3715,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u72 Z1235 72),Z5352,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2188,Z6999,Z2188,Z2188⟩,⟨Z2946,(R (R (R Z7601 u52 52) u85 85) u116 116),Z2946,Z2946⟩⟩,⟨⟨Z506,(R Z4052 u14 14),Z506,Z506⟩,⟨(R u27 Z1401 27),Z6067,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R (R Z2355 u14 14) u38 38) u48 48),Z7165,(R (R (R Z2355 u14 14) u38 38) u48 48),(R (R (R Z2355 u14 14) u38 38) u48 48)⟩,⟨Z3174,(R (R Z7727 u52 52) u116 116),Z3174,Z3174⟩⟩,⟨⟨(R u16 Z733 16),Z4508,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u27 Z1571 27),(R Z6425 u85 85),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2586,(R (R Z7283 u52 52) u116 116),Z2586,Z2586⟩,⟨Z3303,Z7852,Z3303,Z3303⟩⟩,⟨⟨Z1026,(R (R Z4914 u14 14) u48 48),Z1026,Z1026⟩,⟨(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R Z6657 u52 52) u116 116),(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R (R u37 Z1888 37) u38 38) u39 39)⟩,⟨Z2817,(R Z7496 u85 85),Z2817,Z2817⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3572,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z1140 86),(R Z5077 u14 14),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨(R u57 Z2067 57),(R (R Z6913 u52 52) u116 116),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2862,Z7530,Z2862,Z2862⟩⟩,⟨⟨(R u72 Z284 72),Z3780,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5659,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2258 108),(R (R Z7033 u52 52) u116 116),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2982 121),(R (R Z7639 u52 52) u116 116),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u16 (R u4 Z570 4) 16),(R Z4156 u14 14),(R u16 (R u4 Z570 4) 16),(R u16 (R u4 Z570 4) 16)⟩,⟨Z1461,(R (R Z6156 u52 52) u116 116),Z1461,Z1461⟩,⟨(R (R Z2406 u39 39) u48 48),(R (R Z7211 u52 52) u116 116),(R (R Z2406 u39 39) u48 48),(R (R Z2406 u39 39) u48 48)⟩,⟨Z3204,(R (R Z7763 u52 52) u116 116),Z3204,Z3204⟩⟩,⟨⟨(R (R u16 (R (R Z801 u8 8) u14 14) 16) u48 48),(R Z4573 u36 36),(R (R u16 (R (R Z801 u8 8) u14 14) 16) u48 48),(R (R u16 (R (R Z801 u8 8) u14 14) 16) u48 48)⟩,⟨(R u16 Z1626 16),Z6493,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2700,(R Z7329 u85 85),Z2700,Z2700⟩,Z3339⟩⟩,⟨⟨⟨Z35,Z3616,Z35,Z35⟩,⟨Z1163,(R (R Z5128 u14 14) u36 36),Z1163,Z1163⟩,⟨Z2134,(R (R Z6955 u52 52) u116 116),Z2134,Z2134⟩,⟨(R (R Z2908 u104 104) u116 116),Z7558,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),Z3824,(R (R (R u72 Z403 72) u80 80) u104 104),(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨Z1356,Z5749,Z1356,Z1356⟩,⟨(R u108 Z2274 108),(R Z7097 u85 85),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3094 108),(R (R (R Z7663 u52 52) u104 104) u116 116),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z665,Z4272,Z665,Z665⟩,⟨(R (R Z1521 u14 14) u22 22),(R Z6244 u85 85),(R (R Z1521 u14 14) u22 22),(R (R Z1521 u14 14) u22 22)⟩,⟨(R u108 Z2473 108),Z7233,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3257,(R (R Z7792 u52 52) u116 116),Z3257,Z3257⟩⟩,⟨⟨(R u86 Z914 86),(R Z4657 u48 48),(R u86 Z914 86),(R u86 Z914 86)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6555 u52 52) u116 116),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2753,Z7357,Z2753,Z2753⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3668,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1206,(R (R Z5174 u14 14) u48 48),Z1206,Z1206⟩,⟨(R u108 Z2155 108),Z6980,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2933 121),(R Z7585 u85 85),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z480 u14 14),Z3866,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u91 Z1389 91),(R Z5849 u48 48),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2313 101),Z7134,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3142 121),Z7696,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4432 u36 36),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1545,(R (R Z6386 u52 52) u116 116),Z1545,Z1545⟩,⟨Z2551,Z7256,Z2551,Z2551⟩,⟨Z3282,(R Z7817 u104 104),Z3282,Z3282⟩⟩,⟨⟨(R u91 Z979 91),Z4712,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1788 u36 36) u39 39),(R Z6612 u104 104),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨Z2790,(R (R Z7388 u52 52) u116 116),Z2790,Z2790⟩,Z3449⟩⟩,⟨⟨⟨(R (R u4 Z162 4) u8 8),Z3721,(R (R u4 Z162 4) u8 8),(R (R u4 Z162 4) u8 8)⟩,⟨(R u86 (R u72 Z1239 72) 86),(R Z5366 u48 48),(R u86 (R u72 Z1239 72) 86),(R u86 (R u72 Z1239 72) 86)⟩,⟨(R u108 Z2197 108),(R (R Z7005 u52 52) u116 116),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2950 57),(R (R (R (R Z7608 u52 52) u85 85) u104 104) u116 116),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z510,(R Z4096 u48 48),Z510,Z510⟩,⟨(R u91 Z1421 91),(R Z6072 u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2362,(R Z7175 u85 85),Z2362,Z2362⟩,⟨Z3180,Z7735,Z3180,Z3180⟩⟩,⟨⟨Z744,Z4524,Z744,Z744⟩,⟨(R u91 Z1585 91),(R (R (R Z6434 u52 52) u85 85) u116 116),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2590 u116 116),(R (R Z7288 u52 52) u116 116),(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3307⟩,⟨⟨(R (R Z1040 u68 68) u116 116),Z4980,(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨(R u101 Z1898 101),(R (R Z6676 u52 52) u116 116),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2829 u39 39),(R Z7504 u104 104),(R Z2829 u39 39),(R Z2829 u39 39)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3578,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 (R Z1146 u85 85) 86),(R Z5084 u14 14),(R u86 (R Z1146 u85 85) 86),(R u86 (R Z1146 u85 85) 86)⟩,⟨(R u57 Z2080 57),Z6922,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨Z2869,(R (R Z7535 u52 52) u116 116),Z2869,Z2869⟩⟩,⟨⟨Z300,Z3786,Z300,Z300⟩,⟨Z1326,(R Z5716 u36 36),Z1326,Z1326⟩,⟨(R u108 Z2262 108),(R (R Z7049 u52 52) u116 116),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7644 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4173 u14 14),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1476,Z6187,Z1476,Z1476⟩,⟨Z2418,(R Z7217 u85 85),Z2418,Z2418⟩,⟨Z3208,Z7768,Z3208,Z3208⟩⟩,⟨⟨(R u1 Z842 1),(R Z4585 u36 36),(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1650,Z6509,Z1650,Z1650⟩,⟨(R u37 Z2710 37),Z7334,(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3353⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3633,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1170,(R (R Z5141 u14 14) u48 48),Z1170,Z1170⟩,⟨(R Z2138 u44 44),(R Z6960 u85 85),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2917 57),Z7565,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z411 1),Z3833,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1368 27),(R Z5760 u36 36),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u37 Z2281 37),(R Z7104 u85 85),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z3106 57),Z7676,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z670,(R Z4287 u48 48),Z670,Z670⟩,⟨Z1527,(R Z6261 u104 104),Z1527,Z1527⟩,⟨(R u57 Z2497 57),Z7238,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3262,(R (R (R Z7804 u52 52) u104 104) u116 116),Z3262,Z3262⟩⟩,⟨⟨(R u86 Z927 86),(R Z4665 u48 48),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6564,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2764,(R Z7362 u104 104),Z2764,Z2764⟩,Z3408⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3691,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R (R Z1222 u8 8) u22 22),(R Z5179 u14 14),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u108 Z2159 108),(R (R Z6988 u52 52) u116 116),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2938 121),(R Z7592 u85 85),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z485 u14 14),Z3875,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u91 Z1393 91),Z5869,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2322 101),(R Z7147 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3150 121),Z7703,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z724,Z4460,Z724,Z724⟩,⟨(R u27 Z1554 27),Z6391,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2561,Z7263,Z2561,Z2561⟩,⟨Z3293,(R (R Z7839 u52 52) u116 116),Z3293,Z3293⟩⟩,⟨⟨Z989,Z4728,Z989,Z989⟩,⟨Z1814,(R (R (R Z6616 u52 52) u104 104) u116 116),Z1814,Z1814⟩,⟨(R Z2800 u102 102),(R (R Z7393 u52 52) u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3472⟩⟩,⟨⟨⟨(R (R (R u4 Z167 4) u8 8) u36 36),Z3743,(R (R (R u4 Z167 4) u8 8) u36 36),(R (R (R u4 Z167 4) u8 8) u36 36)⟩,⟨(R u86 (R u72 Z1243 72) 86),(R Z5399 u48 48),(R u86 (R u72 Z1243 72) 86),(R u86 (R u72 Z1243 72) 86)⟩,⟨(R u108 Z2203 108),(R Z7011 u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2954 57),(R (R (R Z7619 u52 52) u85 85) u116 116),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u27 Z528 27),(R Z4123 u14 14),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1425 91),(R (R Z6086 u52 52) u116 116),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2371,Z7179,Z2371,Z2371⟩,⟨Z3188,Z7739,Z3188,Z3188⟩⟩,⟨⟨Z765,Z4532,Z765,Z765⟩,⟨(R u91 Z1592 91),(R Z6440 u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2594,Z7292,Z2594,Z2594⟩,Z3312⟩,⟨⟨(R Z1065 u22 22),Z5011,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R (R u101 Z1904 101) u102 102),(R (R Z6691 u52 52) u116 116),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨Z2839,Z7511,Z2839,Z2839⟩,Z3525⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31185 ok31185)
