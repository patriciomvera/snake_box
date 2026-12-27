import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s20091 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 136352864755832) (lf 1138823) (lf 1138823)) (node (lf 9076653869361316282518) (lf 8412679184486756958292) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1144037465621479582) (lf 140750776959046) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 140204578824415)) (node (node (lf 102815008792731) (lf 138550008840236) (lf 102815008792731) (lf 102815008792731)) (node (lf 9298010295745849426076) (lf 15570722920) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 128108608643271) (lf 8560289170271767347292) (lf 128108608643271) (lf 128108608643271)) (lf 3457321)) (node (node (lf 123708011454623) (lf 6641602571436743295004) (lf 123708011454623) (lf 123708011454623)) (node (lf 1679499) (lf 129751768203278) (lf 1679499) (lf 1679499)) (lf 1135037413527748780) (lf 3309933)) (node (node (lf 12684992677) (lf 9150620980841263448104) (lf 12684992677) (lf 12684992677)) (node (lf 5839167513) (lf 1153049057351958632) (lf 5839167513) (lf 5839167513)) (lf 991351) (lf 954870333587488792))) (node (node (node (lf 891803995751907463) (lf 1144037459983581280) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 12416524441) (lf 9372063005305799114848) (lf 12416524441) (lf 12416524441)) (node (lf 6510321697) (lf 130857453863016) (lf 6510321697) (lf 6510321697)) (lf 70927023743073)) (node (node (lf 103914386186381) (lf 15034024032) (lf 103914386186381) (lf 103914386186381)) (node (lf 17114325179) (lf 87970326577184) (lf 17114325179) (lf 17114325179)) (lf 62129454243881) (lf 3440961)) (node (node (lf 125905424130211) (lf 9297996768450533867548) (lf 125905424130211) (lf 125905424130211)) (node (lf 5436465167) (lf 90170289389594) (lf 5436465167) (lf 5436465167)) (lf 70926084202601) (lf 3449251)) (node (node (lf 16040583343) (lf 1117002670294368300) (lf 16040583343) (lf 16040583343)) (node (lf 14832853203) (lf 846761396367736846) (lf 14832853203) (lf 14832853203)) (lf 1153058410315186360) (lf 1008892087766876188))) (node (node (node (lf 148439304617999) (lf 1135043458626453624) (lf 148439304617999) (lf 148439304617999)) (node (lf 35738222026781) (lf 12013633550) (lf 35738222026781) (lf 35738222026781)) (node (lf 141302345375905) (lf 990882088713158688) (lf 141302345375905) (lf 141302345375905)) (lf 141304359002361)) (node (node (lf 34636831121423) (lf 15435956326) (lf 34636831121423) (lf 34636831121423)) (node (lf 12953526433) (lf 10738532384) (lf 12953526433) (lf 12953526433)) (lf 1117020816129196200) (lf 3244363)) (node (node (lf 11745419427) (lf 9371954881531346681884) (lf 11745419427) (lf 11745419427)) (node (lf 123159329734856) (lf 114360216289360) (lf 123159329734856) (lf 123159329734856)) (lf 2007219) (lf 13087506460)) (node (node (lf 1466531) (lf 1135017069340753972) (lf 1466531) (lf 1466531)) (node (lf 12839366271999406669852) (lf 129752707727386) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 68727732019261) (lf 1116999921246863400))) (node (node (node (lf 14429708439) (lf 139648446742556) (lf 14429708439) (lf 14429708439)) (node (lf 68723570745373) (lf 127555362455656) (lf 68723570745373) (lf 68723570745373)) (node (lf 130307766132963) (lf 936857585150722118) (lf 130307766132963) (lf 130307766132963)) (lf 3383707)) (node (node (lf 1318945) (lf 8265105198911463276568) (lf 1318945) (lf 1318945)) (node (lf 1035937878814244998) (lf 114360216256592) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 68727060930661) (lf 3293533)) (node (node (lf 12416524453) (lf 9371954882630858309662) (lf 12416524453) (lf 12416524453)) (node (lf 14765695186) (lf 1153030365654286406) (lf 14765695186) (lf 14765695186)) (lf 8389566565) (lf 15033524320)) (node (node (lf 516135) (lf 1026937276695609428) (lf 516135) (lf 516135)) (node (lf 9298154428528259072156) (lf 14899511390) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 141304224653501) (lf 109964250579008)))) (node (node (node (node (lf 1204363) (lf 1008922874092453972) (lf 1204363) (lf 1204363)) (node (lf 8120639541) (lf 1008922872280514644) (lf 8120639541) (lf 8120639541)) (node (lf 6510338141) (lf 129756331606096) (lf 6510338141) (lf 6510338141)) (lf 9445881521099734106302)) (node (node (lf 8043618172539944263818) (lf 138550545711156) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4362592303) (lf 990879885126164512) (lf 4362592303) (lf 4362592303)) (node (lf 131407143526599) (lf 9445777921807710224476) (lf 131407143526599) (lf 131407143526599)) (lf 3375413)) (node (node (lf 123708011454617) (lf 8264916049926136627228) (lf 123708011454617) (lf 123708011454617)) (node (lf 1794187) (lf 10738565152) (lf 1794187) (lf 1794187)) (lf 69826572574767) (lf 3309935)) (node (node (lf 15906349229) (lf 900818893063749676) (lf 15906349229) (lf 15906349229)) (node (lf 8120967253) (lf 10334978062) (lf 8120967253) (lf 8120967253)) (lf 2040055) (lf 878288799225069596))) (node (node (node (lf 92369178402950) (lf 1117018065000661092) (lf 92369178402950) (lf 92369178402950)) (node (lf 94905178124558541550665754) (lf 1117018059967430756) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8657838161) (lf 6936696432321592819738) (lf 8657838161) (lf 8657838161)) (lf 70926889590849)) (node (node (lf 121506840682637) (lf 16644636792) (lf 121506840682637) (lf 121506840682637)) (node (lf 1581121) (lf 120955675410524) (lf 1581121) (lf 1581121)) (lf 66527500738601) (lf 3195205)) (node (node (lf 125906229469349) (lf 9371810766343270563868) (lf 125906229469349) (lf 125906229469349)) (node (lf 7449862223) (lf 999883789067599898) (lf 7449862223) (lf 7449862223)) (lf 62129722695761) (lf 3219847)) (node (node (lf 12953444521) (lf 1135001672419770412) (lf 12953444521) (lf 12953444521)) (node (lf 16846151899) (lf 108862657576974) (lf 16846151899) (lf 16846151899)) (lf 17114833147) (lf 1134992877333479452))) (node (node (node (lf 14161207443) (lf 86871887822876) (lf 14161207443) (lf 14161207443)) (node (lf 68723570860085) (lf 98416626597914) (lf 68723570860085) (lf 68723570860085)) (node (lf 9445746397716005126304) (lf 1153011675298791456) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 141304358969537)) (node (node (lf 88521357615255) (lf 138555109113976) (lf 88521357615255) (lf 88521357615255)) (node (lf 1630403) (lf 13959757904) (lf 1630403) (lf 1630403)) (lf 7315742819) (lf 3244369)) (node (node (lf 15503515783) (lf 9150620974244193681436) (lf 15503515783) (lf 15503515783)) (node (lf 5839167571) (lf 129753379078252) (lf 5839167571) (lf 5839167571)) (lf 2056419) (lf 13087637548)) (node (node (lf 11363716799950966136882) (lf 109963645943866) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 139103322218715) (lf 108862389141536) (lf 139103322218715) (lf 139103322218715)) (lf 68727329366109) (lf 1144021519279570988))) (node (node (node (lf 88520954929289) (lf 13423149096) (lf 88520954929289) (lf 88520954929289)) (node (lf 139100906021045) (lf 1466382) (lf 139100906021045) (lf 139100906021045)) (node (lf 130307766132901) (lf 1062963872275464272) (lf 130307766132901) (lf 130307766132901)) (lf 3326223)) (node (node (lf 35736342749209) (lf 7084261378811794538524) (lf 35736342749209) (lf 35736342749209)) (node (lf 128106595147913) (lf 999913475613114448) (lf 128106595147913) (lf 128106595147913)) (lf 13429734148749317144620) (lf 3318163)) (node (node (lf 128105521160357) (lf 900814494748737576) (lf 128105521160357) (lf 128105521160357)) (node (lf 1761367) (lf 1062963870664851536) (lf 1761367) (lf 1761367)) (lf 7852564533) (lf 1597552)) (node (node (lf 1515687) (lf 1035951073020133472) (lf 1515687) (lf 1515687)) (node (lf 53332690001951) (lf 17181212800) (lf 53332690001951) (lf 53332690001951)) (lf 9445872513900345131228) (lf 105562445316160)))) (node (node (node (node (lf 1597587) (lf 1135023663659057236) (lf 1597587) (lf 1597587)) (node (lf 8120639529) (lf 9150611997831264501844) (lf 8120639529) (lf 8120639529)) (node (lf 6510338129) (lf 127558113624156) (lf 6510338129) (lf 6510338129)) (lf 2105473)) (node (node (lf 33537319477275) (lf 138550948364346) (lf 33537319477275) (lf 33537319477275)) (node (lf 4228243487) (lf 130853897535598) (lf 4228243487) (lf 4228243487)) (node (lf 9076843046387410583718) (lf 9445804952201567518828) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359031)) (node (node (lf 1008911880453079192) (lf 7084360458003596869660) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 15906513101) (lf 13959790672) (lf 15906513101) (lf 15906513101)) (lf 139654017663206) (lf 3359091)) (node (node (lf 130303739076749) (lf 9297996777246626889772) (lf 130303739076749) (lf 130303739076749)) (node (lf 1549304248956272664) (lf 13288128526) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 8658034793) (lf 878300893853155356))) (node (node (node (lf 109962438312073) (lf 1117019164512288870) (lf 109962438312073) (lf 109962438312073)) (node (lf 855787295844221082) (lf 1144050653250650224) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 141302345490653) (lf 1062939682348564506) (lf 141302345490653) (lf 141302345490653)) (lf 70926621089889)) (node (node (lf 990879889489084556) (lf 123159664394326) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11806492703664705568800) (lf 130851280060526) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 128108608659625) (lf 3162439)) (node (node (lf 1026919682362613922) (lf 1135017067730141212) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1513271053890756686) (lf 846764700271607840) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 13577380161132188991568) (lf 3359103)) (node (node (lf 11678351528) (lf 900822192135553076) (lf 11678351528) (lf 11678351528)) (node (lf 9224371956933029675162) (lf 1062970465587003406) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17114816747) (lf 864777999202385950))) (node (node (node (lf 5838725143) (lf 105563585773596) (lf 5838725143) (lf 5838725143)) (node (lf 35738221977645) (lf 108863664783430) (lf 35738221977645) (lf 35738221977645)) (node (lf 15504023779) (lf 8707755003485306273824) (lf 15504023779) (lf 15504023779)) (lf 141304224555201)) (node (node (lf 122608365609119) (lf 7084252369413516525592) (lf 122608365609119) (lf 122608365609119)) (node (lf 1630279) (lf 15838806124) (lf 1630279) (lf 1630279)) (lf 15906726115) (lf 3195219)) (node (node (lf 1333122668064743462) (lf 9298275991627431346204) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 14698586323) (lf 990895281510514748) (lf 14698586323) (lf 14698586323)) (lf 1859763) (lf 12483387450)) (node (node (lf 134702859460773) (lf 1008911877164236864) (lf 134702859460773) (lf 134702859460773)) (node (lf 123709890928797) (lf 127554087092256) (lf 123709890928797) (lf 123709890928797)) (lf 141304224768221) (lf 1035935128356700206))) (node (node (node (lf 101165338640520) (lf 11275206696) (lf 101165338640520) (lf 101165338640520)) (node (lf 139101174472885) (lf 12013797408) (lf 139101174472885) (lf 139101174472885)) (node (lf 1062977070778040484) (lf 8117459208518689669180) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3490077)) (node (node (lf 53330676293657) (lf 9150296715071022415900) (lf 53330676293657) (lf 53330676293657)) (node (lf 1044949476249747592) (lf 84671790792718) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 139104127590605) (lf 3391845)) (node (node (lf 15637749897) (lf 1026930677478359080) (lf 15637749897) (lf 15637749897)) (node (lf 122609976533143) (lf 1044956069225103452) (lf 122609976533143) (lf 122609976533143)) (lf 16712114389) (lf 16913031292)) (node (node (lf 1466535) (lf 1035953272043389028) (lf 1466535) (lf 1466535)) (node (lf 105785658228184424664121374) (lf 122058407919676) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 9445872510601273245884) (lf 1135014321366990912)))) (node (node (node (node (lf 11208302727) (lf 123158389456992) (lf 11208302727) (lf 11208302727)) (node (lf 16711622837) (lf 1117015860944175200) (lf 16711622837) (lf 16711622837)) (node (lf 53332689952801) (lf 127558247841886) (lf 53332689952801) (lf 53332689952801)) (lf 70927023841345)) (node (node (lf 1279055281669775386) (lf 136352327729216) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 12953575583) (lf 1112519965414375528) (lf 12953575583) (lf 12953575583)) (lf 62129454243941) (lf 3195197)) (node (node (lf 15235080355) (lf 9297969746852769595420) (lf 15235080355) (lf 15235080355)) (node (lf 15906480269) (lf 15838838892) (lf 15906480269) (lf 15906480269)) (lf 1144045712696983726) (lf 3252619)) (node (node (lf 3154436111) (lf 9298023798844391161900) (lf 3154436111) (lf 3154436111)) (node (lf 6241869851) (lf 15570108430) (lf 6241869851) (lf 6241869851)) (lf 1153058410315284712) (lf 954848892238331932))) (node (node (node (lf 112160656171146) (lf 136352529055856) (lf 112160656171146) (lf 112160656171146)) (node (lf 1126004372998078618) (lf 9396355191) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 141302345490593) (lf 8560280126788628873242) (lf 141302345490593) (lf 141302345490593)) (lf 116061638510497148659695712)) (node (node (lf 990895282853224588) (lf 139653010145376) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12953559225) (lf 103363220307982) (lf 12953559225) (lf 12953559225)) (lf 136904835899561) (lf 3293511)) (node (node (lf 3154452519) (lf 9371909845535072895004) (lf 3154452519) (lf 3154452519)) (node (lf 1513271053890756686) (lf 1071944681640542240) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2023669) (lf 3539327)) (node (node (lf 434227) (lf 9298023803242437673012) (lf 434227) (lf 434227)) (node (lf 53332555767837) (lf 114359544709146) (lf 53332555767837) (lf 53332555767837)) (lf 9372081034554964132026) (lf 107212987826206))) (node (node (node (lf 14429659287) (lf 123155772080156) (lf 14429659287) (lf 14429659287)) (node (lf 68723839311917) (lf 120958292688988) (lf 68723839311917) (lf 68723839311917)) (node (lf 7315693667) (lf 8781641058972081029152) (lf 7315693667) (lf 7315693667)) (lf 1157564758855778496)) (node (node (lf 999887088878043286) (lf 8265006119719660945432) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 127008023060679) (lf 1153006176130039834) (lf 127008023060679) (lf 127008023060679)) (lf 1941613) (lf 3178845)) (node (node (lf 92919941079177) (lf 9371720695450234617886) (lf 92919941079177) (lf 92919941079177)) (node (lf 8043744303020015894674) (lf 999907978323411014) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8389599349) (lf 1638539)) (node (node (lf 1098979476296319140) (lf 1116998268758130752) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9298167940976811344076) (lf 12617809980) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 141304224719085) (lf 107214464221236))) (node (node (node (lf 32437673631771) (lf 102266124582956) (lf 32437673631771) (lf 32437673631771)) (node (lf 7084401006900703232156) (lf 13960110160) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1892455) (lf 9445723866517553774662) (lf 1892455) (lf 1892455)) (lf 3326241)) (node (node (lf 106113677910173) (lf 8412471988117571960860) (lf 106113677910173) (lf 106113677910173)) (node (lf 181426532859982) (lf 114358605185038) (lf 181426532859982) (lf 181426532859982)) (lf 1135037413930598572) (lf 3424615)) (node (node (lf 1342130966965370924) (lf 8486529186987256873000) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1108007568553853078) (lf 1044957168736731230) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16980549813) (lf 711652313336627224)) (node (node (lf 2023615) (lf 1117019164847833190) (lf 2023615) (lf 2023615)) (node (lf 140202833862815) (lf 140750105870396) (lf 140202833862815) (lf 140202833862815)) (lf 115457138711704186634616894) (lf 123158725681248))))) (node (node (node (node (node (lf 1204359) (lf 138551888470140) (lf 1204359) (lf 1204359)) (node (lf 4362543157) (lf 963886876006727764) (lf 4362543157) (lf 4362543157)) (node (lf 1144037465621446814) (lf 120960238452816) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 140204578824383)) (node (node (lf 102814874558611) (lf 102266661453876) (lf 102814874558611) (lf 102814874558611)) (node (lf 9298023808193998979228) (lf 15839158380) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 131407277777095) (lf 9445732885811436437596) (lf 131407277777095) (lf 131407277777095)) (lf 3162411)) (node (node (lf 106113677893785) (lf 6862963500321660567580) (lf 106113677893785) (lf 106113677893785)) (node (lf 1794243) (lf 130851279847438) (lf 1794243) (lf 1794243)) (lf 1957999) (lf 3162479)) (node (node (lf 11611185293) (lf 1116985074618597416) (lf 11611185293) (lf 11611185293)) (node (lf 8120967255) (lf 1071986463082397804) (lf 8120967255) (lf 8120967255)) (lf 1040503) (lf 1008889888743620632))) (node (node (node (lf 110511187370119) (lf 1144037463741677664) (lf 110511187370119) (lf 110511187370119)) (node (lf 16711622825) (lf 9372081019704308629600) (lf 16711622825) (lf 16711622825)) (node (lf 70925010313297) (lf 140753058660456) (lf 70925010313297) (lf 70925010313297)) (lf 70927023743041)) (node (node (lf 121506572230797) (lf 15302459492) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819226783) (lf 11007000712) (lf 12819226783) (lf 12819226783)) (lf 66527500754985) (lf 3522881)) (node (node (lf 99517413499043) (lf 900825489059872796) (lf 99517413499043) (lf 99517413499043)) (node (lf 6375989319) (lf 846761401736724506) (lf 6375989319) (lf 6375989319)) (lf 62129856913489) (lf 3473785)) (node (node (lf 130854635823270) (lf 1144024268058640428) (lf 130854635823270) (lf 130854635823270)) (node (lf 16846135515) (lf 936833390257324046) (lf 16846135515) (lf 16846135515)) (lf 2056315) (lf 85771236016156))) (node (node (node (lf 1216014783430770703) (lf 1144050654123114616) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 68723839311931) (lf 16577036302) (lf 68723839311931) (lf 68723839311931)) (node (lf 1153045214564942032) (lf 1044925284241702944) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 141304359002337)) (node (node (lf 52229017165839) (lf 16643981424) (lf 52229017165839) (lf 52229017165839)) (node (lf 17248559289) (lf 1343624) (lf 17248559289) (lf 17248559289)) (lf 1117020815994978472) (lf 3260747)) (node (node (lf 15503515811) (lf 1026906484464451612) (lf 15503515811) (lf 15503515811)) (node (lf 14027423944) (lf 120957286056028) (lf 14027423944) (lf 14027423944)) (lf 2056439) (lf 10604339230)) (node (node (lf 1466515) (lf 1144013269855240244) (lf 1466515) (lf 1466515)) (node (lf 12839492374438441861148) (lf 130852219371546) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 70926889558125) (lf 1135014319756378152))) (node (node (node (lf 14429642887) (lf 102265185058846) (lf 14429642887) (lf 14429642887)) (node (lf 95509714830349899516968988) (lf 135805256433768) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 128108474425509) (lf 990906278237405264) (lf 128108474425509) (lf 128108474425509)) (lf 3162383)) (node (node (lf 18144022470681) (lf 963853890657894424) (lf 18144022470681) (lf 18144022470681)) (node (lf 1035945575395639430) (lf 1071960074534895676) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 68727060930605) (lf 3162463)) (node (node (lf 11342749833) (lf 1026907583976079390) (lf 11342749833) (lf 11342749833)) (node (lf 16376307922) (lf 990906276626792528) (lf 16376307922) (lf 16376307922)) (lf 8389566549) (lf 15033983072)) (node (node (lf 93696104730989123072213014) (lf 1035944475950366804) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9298167940976408625308) (lf 15570600040) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 139104664527069) (lf 1008911878976176192)))) (node (node (node (node (lf 1335435) (lf 116557561593940) (lf 1335435) (lf 1335435)) (node (lf 4362543145) (lf 9150593983432754987092) (lf 4362543145) (lf 4362543145)) (node (lf 53332690051153) (lf 130855843250256) (lf 53332690051153) (lf 53332690051153)) (lf 9445881521099733975230)) (node (node (lf 8043618171440365453450) (lf 105565599039546) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362592287) (lf 990879886938439712) (lf 4362592287) (lf 4362592287)) (node (lf 131407143297191) (lf 8781713149551467921500) (lf 131407143297191) (lf 131407143297191)) (lf 3391797)) (node (node (lf 864779649745649816) (lf 774704905331245084) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1925259) (lf 1343628) (lf 1925259) (lf 1925259)) (lf 110620845065368920025317422) (lf 3441009)) (node (node (lf 15906218125) (lf 9297969755648862617644) (lf 15906218125) (lf 15906218125)) (node (lf 6510256153) (lf 10737680398) (lf 6510256153) (lf 6510256153)) (lf 2089207) (lf 756690508633669660))) (node (node (node (lf 109961364447366) (lf 1135032463510175844) (lf 109961364447366) (lf 109961364447366)) (node (lf 138001528627387) (lf 1117019159479058534) (lf 138001528627387) (lf 138001528627387)) (node (lf 6510223393) (lf 891802896508174362) (lf 6510223393) (lf 6510223393)) (lf 70926889525345)) (node (node (lf 121508719763613) (lf 16913072252) (lf 121508719763613) (lf 121508719763613)) (node (lf 70922862567457) (lf 122055187038302) (lf 70922862567457) (lf 70922862567457)) (lf 66528037642281) (lf 3227973)) (node (node (lf 125906229502117) (lf 1008916278163537948) (lf 125906229502117) (lf 125906229502117)) (node (lf 6375989263) (lf 1044919785341386778) (lf 6375989263) (lf 6375989263)) (lf 70926084186193) (lf 3375485)) (node (node (lf 12953428137) (lf 1144008871808729132) (lf 12953428137) (lf 12953428137)) (node (lf 14967070875) (lf 127554355527694) (lf 14967070875) (lf 14967070875)) (lf 16980599019) (lf 1135014318951071772))) (node (node (node (lf 14161240211) (lf 94568469331996) (lf 14161240211) (lf 14161240211)) (node (lf 33539064438813) (lf 135800021942298) (lf 33539064438813) (lf 33539064438813)) (node (lf 1153045214564843680) (lf 8117414157129253093408) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 141304358772929)) (node (node (lf 105014166282395) (lf 139654620758136) (lf 105014166282395) (lf 105014166282395)) (node (lf 1728707) (lf 14765064284) (lf 1728707) (lf 1728707)) (lf 893035) (lf 3260753)) (node (node (lf 8486285992611741450374) (lf 1116978477548830748) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6107619411) (lf 130852890706030) (lf 6107619411) (lf 6107619411)) (lf 2056403) (lf 13087653934)) (node (node (lf 1387172460663054386) (lf 1135017069743407162) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 123709890977949) (lf 114359947362336) (lf 123709890977949) (lf 123709890977949)) (lf 68726792364093) (lf 954870335063883822))) (node (node (node (lf 101715631349897) (lf 116559507521576) (lf 101715631349897) (lf 101715631349897)) (node (lf 103916399599773) (lf 10335182874) (lf 103916399599773) (lf 103916399599773)) (node (lf 134705812644005) (lf 1153042461892804700) (lf 134705812644005) (lf 134705812644005)) (lf 3162395)) (node (node (lf 53328528793625) (lf 7822131141761518780444) (lf 53328528793625) (lf 53328528793625)) (node (lf 128107132035209) (lf 1044949471886901328) (lf 128107132035209) (lf 128107132035209)) (lf 13429788193594314407980) (lf 3342687)) (node (node (lf 128104447385737) (lf 900818892795314216) (lf 128104447385737) (lf 128104447385737)) (node (lf 6376054855) (lf 1071971069919608912) (lf 6376054855) (lf 6376054855)) (lf 7852433461) (lf 16644137080)) (node (node (lf 1515671) (lf 123158725001312) (lf 1515671) (lf 1515671)) (node (lf 69825498701855) (lf 108864268189756) (lf 69825498701855) (lf 69825498701855)) (lf 9445872513900345000124) (lf 107215269527616)))) (node (node (node (node (lf 1597603) (lf 1135023667417153620) (lf 1597603) (lf 1597603)) (node (lf 12953526453) (lf 9298185950421209350228) (lf 12953526453) (lf 12953526453)) (node (lf 8657838175) (lf 129757136912476) (lf 8657838175) (lf 8657838175)) (lf 70927023841401)) (node (node (lf 51129505521691) (lf 13423345728) (lf 51129505521691) (lf 51129505521691)) (node (lf 8523341871) (lf 936857586157355078) (lf 8523341871) (lf 8523341871)) (lf 9076870068535266164902) (lf 3424567)) (node (node (lf 1008911880453062808) (lf 900818891990007836) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 14027432077) (lf 14765097052) (lf 14027432077) (lf 14027432077)) (lf 131407344877742) (lf 3391859)) (node (node (lf 130304812884109) (lf 900825490133614636) (lf 130304812884109) (lf 130304812884109)) (node (lf 1549304248956256280) (lf 13959299086) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 113643749955258445950943288) (lf 837755301926486044))) (node (node (node (lf 1155211) (lf 1135033563021803622) (lf 1155211) (lf 1155211)) (node (lf 1126004373065261234) (lf 1144052852273938544) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 123710025212065) (lf 1071946881603321882) (lf 123710025212065) (lf 123710025212065)) (lf 70926621089857)) (node (node (lf 990895282853224602) (lf 15033303136) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 106115691421857) (lf 140746884710528) (lf 106115691421857) (lf 106115691421857)) (lf 136904835915977) (lf 3211591)) (node (node (lf 1026919682631049378) (lf 8265096193911231774748) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 184724396580942) (lf 936836692819181600) (lf 184724396580942) (lf 184724396580942)) (lf 1007733) (lf 3383707)) (node (node (lf 12886327468) (lf 837768494254080052) (lf 12886327468) (lf 12886327468)) (node (lf 1810525) (lf 87971265249306) (lf 1810525) (lf 1810525)) (lf 17114816731) (lf 109961767116830))) (node (node (node (lf 10268893331) (lf 13423050780) (lf 10268893331) (lf 10268893331)) (node (lf 35738221977629) (lf 135802974732358) (lf 35738221977629) (lf 35738221977629)) (node (lf 15504007331) (lf 9445624766435030515744) (lf 15504007331) (lf 15504007331)) (lf 141303956119745)) (node (node (lf 122606218076311) (lf 8264843990133075312664) (lf 122606218076311) (lf 122606218076311)) (node (lf 1468229559387799623) (lf 15973023854) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 16846266603) (lf 3227993)) (node (node (lf 1333122668064743462) (lf 9372080982320913285148) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 14698602707) (lf 1044938477039059004) (lf 14698602707) (lf 14698602707)) (lf 1728691) (lf 13087752250)) (node (node (lf 846777897163571364) (lf 9150593972437638709312) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 139103322218701) (lf 129753110380576) (lf 139103322218701) (lf 139103322218701)) (lf 141304224768189) (lf 107214061568046))) (node (node (node (lf 828750302635278472) (lf 136350717116456) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 106115557073053) (lf 1466532) (lf 106115557073053) (lf 106115557073053)) (node (lf 1099005867797004452) (lf 8781541995173441486908) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3359007)) (node (node (lf 10625756950164884652056) (lf 9371657643955939688476) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 127556839325832) (lf 11007000590) (lf 127556839325832) (lf 127556839325832)) (lf 139104127590573) (lf 3457381)) (node (node (lf 128105521160329) (lf 1035937876733116456) (lf 128105521160329) (lf 128105521160329)) (node (lf 1108007568553951430) (lf 1062970467734618204) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16712114357) (lf 17047249022)) (node (node (lf 1466519) (lf 125357748256868) (lf 1466519) (lf 1466519)) (node (lf 123710025195735) (lf 127555966140476) (lf 123710025195735) (lf 123710025195735)) (lf 2089087) (lf 1144019867797536832)))) (node (node (node (node (lf 13355786375) (lf 1117015862219309152) (lf 13355786375) (lf 13355786375)) (node (lf 12953526441) (lf 1135030259722092640) (lf 12953526441) (lf 12953526441)) (node (lf 70925010329633) (lf 129757271130206) (lf 70925010329633) (lf 70925010329633)) (lf 70927023808625)) (node (node (lf 88521223397517) (lf 138551351017536) (lf 88521223397517) (lf 88521223397517)) (node (lf 17114341567) (lf 9396355086) (lf 17114341567) (lf 17114341567)) (lf 66527500755045) (lf 3350935)) (node (node (lf 1017911383462019235) (lf 7084387479601361141788) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 5436465223) (lf 15973056622) (lf 5436465223) (lf 5436465223)) (lf 62129856946281) (lf 3375481)) (node (node (lf 4228243471) (lf 9371810775139363586092) (lf 4228243471) (lf 4228243471)) (node (lf 6376087579) (lf 15838576654) (lf 6376087579) (lf 6376087579)) (lf 9445854497302812360888) (lf 954870333855924252))) (node (node (node (lf 112161729912970) (lf 138551552344176) (lf 112161729912970) (lf 112161729912970)) (node (lf 1548349) (lf 1466504) (lf 1548349) (lf 1548349)) (node (lf 141302345474257) (lf 9445723842328297963546) (lf 141302345474257) (lf 141302345474257)) (lf 116061638510497148122693696)) (node (node (lf 1302559) (lf 126459138850916) (lf 1302559) (lf 1302559)) (node (lf 12953559201) (lf 122054918258702) (lf 12953559201) (lf 12953559201)) (lf 128108474212521) (lf 3342663)) (node (node (lf 6912548903) (lf 1008892085954936860) (lf 6912548903) (lf 6912548903)) (node (lf 184725470445649) (lf 1153009474933358624) (lf 184725470445649) (lf 184725470445649)) (lf 2056437) (lf 3309953)) (node (node (lf 483379) (lf 9371810779537410097204) (lf 483379) (lf 483379)) (node (lf 68725987057693) (lf 120956614574106) (lf 68725987057693) (lf 68725987057693)) (lf 2072701) (lf 878307491728326696))) (node (node (node (lf 10671546515) (lf 10469900316) (lf 10671546515) (lf 10671546515)) (node (lf 33538661785629) (lf 135804451127388) (lf 33538661785629) (lf 33538661785629)) (node (lf 7315726437) (lf 9445723845626832846880) (lf 7315726437) (lf 7315726437)) (lf 1157563659344150720)) (node (node (lf 999903581619609754) (lf 7896161310237346398232) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 127007083520135) (lf 846764700003172384) (lf 127007083520135) (lf 127007083520135)) (lf 62129722712165) (lf 3195229)) (node (node (lf 128104447402149) (lf 9371783745845017919518) (lf 128104447402149) (lf 128104447402149)) (node (lf 1744981) (lf 1044943974597197894) (lf 1744981) (lf 1744981)) (lf 8121131109) (lf 1638595)) (node (node (lf 1098981675319574692) (lf 1144019866925006912) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8265136760400524181660) (lf 13288898630) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 141304224719069) (lf 1135014320561684532))) (node (node (node (lf 1270046982769180699) (lf 105564659515436) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 9298023808194401697964) (lf 14764703795) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 61029942616135) (lf 8191345275000580702288) (lf 61029942616135) (lf 61029942616135)) (lf 3375401)) (node (node (lf 123705863954589) (lf 8486258964412544385052) (lf 123705863954589) (lf 123705863954589)) (node (lf 1679555) (lf 120955675049998) (lf 1679555) (lf 1679555)) (lf 1067481769849749676) (lf 3178861)) (node (node (lf 163834346553388) (lf 1026913081534218280) (lf 163834346553388) (lf 163834346553388)) (node (lf 9076798001593970114710) (lf 1153043559793819742) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16443547861) (lf 878297595049787416)) (node (node (lf 1368215) (lf 136352864600176) (lf 1368215) (lf 1368215)) (node (lf 140202699579551) (lf 120959567364166) (lf 140202699579551) (lf 140202699579551)) (lf 141304358985967) (lf 126457260105830))))) (node (node (node (node (node (lf 1335431) (lf 139651400097918) (lf 1335431) (lf 1335431)) (node (lf 3825639465) (lf 9150548947436481200212) (lf 3825639465) (lf 3825639465)) (node (lf 1144036915530088606) (lf 122059750096976) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 140203773386943)) (node (node (lf 102815008776339) (lf 105565196386356) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564735) (lf 17181892736) (lf 1564735) (lf 1564735)) (node (lf 131407277777063) (lf 8707908158857985982556) (lf 131407277777063) (lf 131407277777063)) (lf 3195179)) (node (node (lf 123705863938201) (lf 7084324429206577840156) (lf 123705863938201) (lf 123705863938201)) (node (lf 1925315) (lf 140746884644878) (lf 1925315) (lf 1925315)) (lf 69826572574823) (lf 3244399)) (node (node (lf 15906218149) (lf 6862999537914772619308) (lf 15906218149) (lf 15906218149)) (node (lf 6510272537) (lf 1153051256375214188) (lf 6510272537) (lf 6510272537)) (lf 974951) (lf 107212585173016))) (node (node (node (lf 110512261111943) (lf 1035953271707844708) (lf 110512261111943) (lf 110512261111943)) (node (lf 16711622809) (lf 1035953266137808996) (lf 16711622809) (lf 16711622809)) (node (lf 53332555735073) (lf 130857722298476) (lf 53332555735073) (lf 53332555735073)) (lf 70927023611969)) (node (node (lf 121508719730843) (lf 15436677222) (lf 121508719730843) (lf 121508719730843)) (node (lf 17114325167) (lf 103363489366076) (lf 17114325167) (lf 17114325167)) (lf 66528037642341) (lf 3547567)) (node (node (lf 125906229436579) (lf 8265006121918684200988) (lf 125906229436579) (lf 125906229436579)) (node (lf 7449731143) (lf 936833394284298266) (lf 7449731143) (lf 7449731143)) (lf 70926084202577) (lf 3539321)) (node (node (lf 11745468585) (lf 9298113870836938735660) (lf 11745468585) (lf 11745468585)) (node (lf 14832853147) (lf 846764694902669326) (lf 14832853147) (lf 14832853147)) (lf 8523849851) (lf 1116978478823964700))) (node (node (node (lf 1216014783430770703) (lf 1144052856904466556) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 33539064504365) (lf 1466508) (lf 33539064504365) (lf 33539064504365)) (node (lf 1013431976714698912) (lf 1062939682751217696) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 141304359002305)) (node (node (lf 52228882915343) (lf 16912449648) (lf 52228882915343) (lf 52228882915343)) (node (lf 17248559265) (lf 12617580604) (lf 17248559265) (lf 17248559265)) (lf 1925227) (lf 3178833)) (node (node (lf 11745419399) (lf 9150611967044938924060) (lf 11745419399) (lf 11745419399)) (node (lf 15034097868) (lf 122056797683806) (lf 15034097868) (lf 15034097868)) (lf 2023651) (lf 13087522846)) (node (node (lf 1482805) (lf 9298023806540972556346) (lf 1482805) (lf 1482805)) (node (lf 12839492372788973043740) (lf 11007164448) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70926889492573) (lf 1144021519011135528))) (node (node (node (lf 7895918115861830975622) (lf 123155906297886) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115557187765) (lf 130853897338990) (lf 106115557187765) (lf 106115557187765)) (node (lf 130307497681061) (lf 999913477492162640) (lf 130307497681061) (lf 130307497681061)) (lf 3211535)) (node (node (lf 35736342749213) (lf 9150548914451132366872) (lf 35736342749213) (lf 35736342749213)) (node (lf 128107132035271) (lf 936857583271673926) (lf 128107132035271) (lf 128107132035271)) (lf 68726792429613) (lf 3211615)) (node (node (lf 15637749925) (lf 1116979577060458526) (lf 15637749925) (lf 15637749925)) (node (lf 134155184283858) (lf 999913475881549904) (lf 134155184283858) (lf 134155184283858)) (lf 8389566517) (lf 15302418532)) (node (node (lf 1515699) (lf 1008923977697722454) (lf 1515699) (lf 1515699)) (node (lf 1826911) (lf 15839035500) (lf 1826911) (lf 1826911)) (lf 139104664527037) (lf 1026927930309902400)))) (node (node (node (node (lf 1597579) (lf 116561319690324) (lf 1597579) (lf 1597579)) (node (lf 8120705081) (lf 8486529211176512684116) (lf 8120705081) (lf 8120705081)) (node (lf 70925010329693) (lf 140751448047696) (lf 70925010329693) (lf 70925010329693)) (lf 9445881518900173848766)) (node (node (lf 8043618172539877081226) (lf 13423296570) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8523358271) (lf 108863664980038) (lf 8523358271) (lf 8523358271)) (node (lf 9076870068535266394310) (lf 9445804943405474496604) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424565)) (node (node (lf 8265006124671624773784) (lf 9297933718055750565916) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1053962173263921290) (lf 12617613372) (lf 1053962173263921290) (lf 1053962173263921290)) (lf 110621361578709332567638062) (lf 3457393)) (node (node (lf 103915460010125) (lf 7084387488397454164012) (lf 103915460010125) (lf 103915460010125)) (node (lf 8120868889) (lf 1343502) (lf 8120868889) (lf 8120868889)) (lf 2023655) (lf 878296495806578716))) (node (node (node (lf 109962438189190) (lf 1144039662764933220) (lf 109962438189190) (lf 109962438189190)) (node (lf 138001394393243) (lf 1144040757645934694) (lf 138001394393243) (lf 138001394393243)) (node (lf 70925010214945) (lf 936838892781961242) (lf 70925010214945) (lf 70925010214945)) (lf 70926889525313)) (node (node (lf 121508719730829) (lf 123159530176596) (lf 121508719730829) (lf 121508719730829)) (node (lf 11806208975238779568160) (lf 127552745177192) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 136904835916005) (lf 3260741)) (node (node (lf 810742502202319010) (lf 109961632677916) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 7449731087) (lf 1062934183850901530) (lf 7449731087) (lf 7449731087)) (lf 70926084153425) (lf 3391869)) (node (node (lf 105564794618024) (lf 1026930677881012270) (lf 105564794618024) (lf 105564794618024)) (node (lf 14698569883) (lf 129753378816014) (lf 14698569883) (lf 14698569883)) (lf 16980599003) (lf 1144000076588236828))) (node (node (node (lf 945853788618670227) (lf 98966515908636) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 68723570860077) (lf 98417029251104) (lf 68723570860077) (lf 68723570860077)) (node (lf 1153045214430625952) (lf 8191201133424225517600) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 141304224751841)) (node (node (lf 122606352326811) (lf 139654889193596) (lf 122606352326811) (lf 122606352326811)) (node (lf 1859779) (lf 14899282014) (lf 1859779) (lf 1859779)) (lf 909419) (lf 3293521)) (node (node (lf 1333122668064743462) (lf 1134992876326748188) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 1522266157846528083) (lf 140748495356032) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 2056371) (lf 12080734260)) (node (node (lf 103916265447589) (lf 109964048597056) (lf 103916265447589) (lf 103916265447589)) (node (lf 139103053766869) (lf 120957017227296) (lf 139103053766869) (lf 139103053766869)) (lf 114852675792889672658419772) (lf 963877534318641198))) (node (node (node (lf 87971199107208) (lf 125355600674856) (lf 87971199107208) (lf 87971199107208)) (node (lf 139100906021037) (lf 12013748250) (lf 139100906021037) (lf 139100906021037)) (node (lf 134706081079461) (lf 1153051257985826924) (lf 134706081079461) (lf 134706081079461)) (lf 3195163)) (node (node (lf 53330676293663) (lf 7895918118056491204636) (lf 53330676293663) (lf 53330676293663)) (node (lf 127557309112518) (lf 999920072682881116) (lf 127557309112518) (lf 127557309112518)) (lf 13429788191944845590572) (lf 3514795)) (node (node (lf 12416524425) (lf 900825489865179176) (lf 12416524425) (lf 12416524425)) (node (lf 122609976631495) (lf 1153035863212425296) (lf 122609976631495) (lf 122609976631495)) (lf 16980582645) (lf 16644595832)) (node (node (lf 2023609) (lf 1117015866312949856) (lf 2023609) (lf 2023609)) (node (lf 69825364418591) (lf 114361826410556) (lf 69825364418591) (lf 69825364418591)) (lf 9445872513899808129212) (lf 1116998270033264704)))) (node (node (node (node (lf 873787397950750854) (lf 117660831318102) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 12416622761) (lf 9150593984532266614870) (lf 12416622761) (lf 12416622761)) (node (lf 6510338081) (lf 130856648556636) (lf 6510338081) (lf 6510338081)) (lf 70927023841393)) (node (node (lf 51131384569883) (lf 123158187999296) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953575611) (lf 1112510068198965328) (lf 12953575611) (lf 12953575611)) (lf 9076870067985174806694) (lf 3522871)) (node (node (lf 11208532131) (lf 8264952078723155656732) (lf 11208532131) (lf 11208532131)) (node (lf 15906611405) (lf 14899314782) (lf 15906611405) (lf 15906611405)) (lf 139654017663150) (lf 3424627)) (node (node (lf 1062952877763625100) (lf 864785693971841068) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1794139) (lf 14764703758) (lf 1794139) (lf 1794139)) (lf 136905641238713) (lf 878304192388087836))) (node (node (node (lf 1269899) (lf 1144040762276560998) (lf 1269899) (lf 1269899)) (node (lf 9224227824150620029082) (lf 9372081032898448162936) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345490641) (lf 8781541976481743814682) (lf 141302345490641) (lf 141302345490641)) (lf 70926620958785)) (node (node (lf 8117414157133615939724) (lf 136354475212896) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12953575585) (lf 1114126) (lf 12953575585) (lf 12953575585)) (lf 128108608430249) (lf 3227975)) (node (node (lf 1026919682631073957) (lf 9298113862040845713436) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 184725470322766) (lf 990879888347725856) (lf 184725470322766) (lf 184725470322766)) (lf 1007715) (lf 3441023)) (node (node (lf 12886327464) (lf 9297996781644673400884) (lf 12886327464) (lf 12886327464)) (node (lf 68725718605909) (lf 11007115290) (lf 68725718605909) (lf 68725718605909)) (lf 17114816699) (lf 954870333990141982))) (node (node (node (lf 10671562903) (lf 116558702215196) (lf 10671562903) (lf 10671562903)) (node (lf 68723839311925) (lf 114361222922320) (lf 68723839311925) (lf 68723839311925)) (node (lf 8634112179769926238370) (lf 8191345248612301635616) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 1157564759124410560)) (node (node (lf 122608365592731) (lf 8264852997332330070040) (lf 122608365592731) (lf 122608365592731)) (node (lf 179226167328839) (lf 891797397742075930) (lf 179226167328839) (lf 179226167328839)) (lf 16040943843) (lf 3277145)) (node (node (lf 162734700691497) (lf 900814494077648926) (lf 162734700691497) (lf 162734700691497)) (node (lf 14430134419) (lf 936857583540109382) (lf 14430134419) (lf 14430134419)) (lf 9224480056518695862450) (lf 12886040640)) (node (node (lf 9002857885867424759972) (lf 9298167925027583557696) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 139103322218653) (lf 130852622024736) (lf 139103322218653) (lf 139103322218653)) (lf 139105067180253) (lf 878307492533633076))) (node (node (node (lf 101165808427144) (lf 138549740404776) (lf 101165808427144) (lf 101165808427144)) (node (lf 139101174472861) (lf 12617932860) (lf 139101174472861) (lf 139101174472861)) (node (lf 1099008066820260004) (lf 8117504250012521594950) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3440927)) (node (node (lf 10625756967207516209176) (lf 900812294920142876) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 127557309112456) (lf 103363488743438) (lf 127557309112456) (lf 127557309112456)) (lf 130307497500845) (lf 3359079)) (node (node (lf 8560118005452542083208) (lf 109962437984296) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1108007568553951382) (lf 1071977666989375580) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16980549861) (lf 702645114081869848)) (node (node (lf 1564839) (lf 1117018065336205412) (lf 1564839) (lf 1564839)) (node (lf 140202833862875) (lf 129754989428796) (lf 140202833862875) (lf 140202833862875)) (lf 70927023726687) (lf 116561655914580)))) (node (node (node (node (lf 13355901063) (lf 1135030260728823904) (lf 13355901063) (lf 13355901063)) (node (lf 12953526425) (lf 1144037459111051360) (lf 12953526425) (lf 12953526425)) (node (lf 6510321745) (lf 140752387571806) (lf 6510321745) (lf 6510321745)) (lf 70927023808609)) (node (node (lf 103914654638235) (lf 139650862661696) (lf 103914654638235) (lf 103914654638235)) (node (lf 12819325103) (lf 1147016) (lf 12819325103) (lf 12819325103)) (lf 57731273498665) (lf 3375425)) (node (node (lf 95119098552483) (lf 900822190524940316) (lf 95119098552483) (lf 95119098552483)) (node (lf 6376005711) (lf 17181016192) (lf 6376005711) (lf 6376005711)) (lf 70926084202605) (lf 3408249)) (node (node (lf 7449468943) (lf 954873083708735532) (lf 7449468943) (lf 7449468943)) (node (lf 104576584825608357357961242) (lf 15972810766) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1153058410315284664) (lf 963856091493089308))) (node (node (node (lf 918828892453707914) (lf 139647305891952) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 35738222026805) (lf 114358336749619) (lf 35738222026805) (lf 35738222026805)) (node (lf 123709890896033) (lf 9445777885523826507802) (lf 123709890896033) (lf 123709890896033)) (lf 116061638510494949099438144)) (node (node (lf 18144022454287) (lf 15301738596) (lf 18144022454287) (lf 18144022454287)) (node (lf 17248559293) (lf 129751499767822) (lf 17248559293) (lf 17248559293)) (lf 136904835670185) (lf 3162443)) (node (node (lf 6912598055) (lf 9150593952646429409308) (lf 6912598055) (lf 6912598055)) (node (lf 123709085556937) (lf 103365100011580) (lf 123709085556937) (lf 123709085556937)) (lf 2007267) (lf 13087473688)) (node (node (lf 1482931) (lf 1008916279774150708) (lf 1482931) (lf 1482931)) (node (lf 68725718556701) (lf 122056126218266) (lf 68725718556701) (lf 68725718556701)) (lf 70926889607277) (lf 109962438205480))) (node (node (node (lf 14429642899) (lf 136349911810076) (lf 14429642899) (lf 14429642899)) (node (lf 68723570810925) (lf 122057804316766) (lf 68723570810925) (lf 68723570810925)) (node (lf 7852630117) (lf 9445732852826087604256) (lf 7852630117) (lf 7852630117)) (lf 3318163)) (node (node (lf 999903581619609750) (lf 8265096191712208519192) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1035945575462789314) (lf 990879888079290400) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 68727060930667) (lf 3244381)) (node (node (lf 11342766217) (lf 8265006123018195828766) (lf 11342766217) (lf 11342766217)) (node (lf 761941) (lf 1062958373106712646) (lf 761941) (lf 761941)) (lf 8121131093) (lf 14228676692)) (node (node (lf 466983) (lf 9298276011418640646208) (lf 466983) (lf 466983)) (node (lf 9298167940976811344028) (lf 13959987280) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 141304224719037) (lf 1144021519816441908))) (node (node (node (lf 1270064574955225115) (lf 13423181868) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 9298023808194401697948) (lf 14765416540) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 108203214782563847118798886) (lf 9445723872015111913552) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408169)) (node (node (lf 106113677910169) (lf 756690506821730332) (lf 106113677910169) (lf 106113677910169)) (node (lf 1794253) (lf 122055186694158) (lf 1794253) (lf 1794253)) (lf 1135037413930401964) (lf 3195245)) (node (node (lf 1417261) (lf 9150611973642008690728) (lf 1417261) (lf 1417261)) (node (lf 6510272597) (lf 1062977064804384872) (lf 6510272597) (lf 6510272597)) (lf 16443547829) (lf 864774700667502616)) (node (node (lf 2023591) (lf 138551887888496) (lf 2023591) (lf 2023591)) (node (lf 1144037465621479638) (lf 127556637229126) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 141304358887647) (lf 13422911600))))) (node (node (node (node (node (lf 1597575) (lf 963886881576763476) (lf 1597575) (lf 1597575)) (node (lf 3825639449) (lf 9298122900026426048596) (lf 3825639449) (lf 3825639449)) (node (lf 1843297) (lf 127557308317776) (lf 1843297) (lf 1843297)) (lf 9445881521099734106334)) (node (node (lf 8043492070650799079562) (lf 13423247412) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362592315) (lf 98417297850400) (lf 4362592315) (lf 4362592315)) (node (lf 128108608413863) (lf 8781695135152958406748) (lf 128108608413863) (lf 128108608413863)) (lf 3309867)) (node (node (lf 123708011454621) (lf 900814493943431196) (lf 123708011454621) (lf 123708011454621)) (node (lf 1925339) (lf 10335911962) (lf 1925339) (lf 1925339)) (lf 62129856897071) (lf 3285391)) (node (node (lf 12684992653) (lf 7084360466799689891884) (lf 12684992653) (lf 12684992653)) (node (lf 8120885273) (lf 1153052355886841966) (lf 8120885273) (lf 8120885273)) (lf 974935) (lf 711654512359882780))) (node (node (node (lf 110512261243017) (lf 125357412712548) (lf 110512261243017) (lf 110512261243017)) (node (lf 4094124059) (lf 9150621013826612281444) (lf 4094124059) (lf 4094124059)) (node (lf 70925010313249) (lf 140753327095916) (lf 70925010313249) (lf 70925010313249)) (lf 70926889590897)) (node (node (lf 103914654638221) (lf 1638512) (lf 103914654638221) (lf 103914654638221)) (node (lf 17114325151) (lf 114358605643856) (lf 17114325151) (lf 17114325151)) (lf 62129454227497) (lf 3178821)) (node (node (lf 125905692598437) (lf 864776897878818844) (lf 125905692598437) (lf 125905692598437)) (node (lf 5302181903) (lf 990876589812842522) (lf 5302181903) (lf 5302181903)) (lf 70926084186217) (lf 3187075)) (node (node (lf 12953444525) (lf 8412724198492798189612) (lf 12953444525) (lf 12953444525)) (node (lf 14967070931) (lf 936836688792256526) (lf 14967070931) (lf 14967070931)) (lf 8389615675) (lf 1116999920441557020))) (node (node (node (lf 10403111059) (lf 123155503644696) (lf 10403111059) (lf 10403111059)) (node (lf 33539064504349) (lf 2023564) (lf 33539064504349) (lf 33539064504349)) (node (lf 1153045214564941984) (lf 1071946882005975072) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 141304358969569)) (node (node (lf 86441664369572614550798358) (lf 17046683760) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 9445602264933595545760) (lf 13288669254) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 7449976939) (lf 3211601)) (node (node (lf 15503581351) (lf 1035913683719208988) (lf 15503581351) (lf 15503581351)) (node (lf 15034097864) (lf 127554355822696) (lf 15034097864) (lf 15034097864)) (lf 2023603) (lf 13087604776)) (node (node (lf 11363716799950966136882) (lf 1035937877941076026) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12839492374438441811996) (lf 103364830920736) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 70926889492541) (lf 878304193461829676))) (node (node (node (lf 1253401) (lf 136350046027806) (lf 1253401) (lf 1253401)) (node (lf 106115557187741) (lf 140749501988992) (lf 106115557187741) (lf 106115557187741)) (node (lf 134706081112293) (lf 1044949473765949520) (lf 134706081112293) (lf 134706081112293)) (lf 3244303)) (node (node (lf 53328528793629) (lf 9150593950447406153752) (lf 53328528793629) (lf 53328528793629)) (node (lf 114912455614601) (lf 990906276358357072) (lf 114912455614601) (lf 114912455614601)) (lf 13429788193594314408036) (lf 3277151)) (node (node (lf 101716168319113) (lf 9372080983420424912926) (lf 101716168319113) (lf 101716168319113)) (node (lf 16376365269) (lf 1044949472155336784) (lf 16376365269) (lf 16376365269)) (lf 7852564565) (lf 15436636262)) (node (node (lf 1564857) (lf 1026943873765376096) (lf 1564857) (lf 1564857)) (node (lf 69825498701911) (lf 15973253230) (lf 69825498701911) (lf 69825498701911)) (lf 139104127525053) (lf 1035935129564659776)))) (node (node (node (node (lf 1335443) (lf 1117009265149542484) (lf 1335443) (lf 1335443)) (node (lf 3825541145) (lf 1026937270790029396) (lf 3825541145) (lf 3825541145)) (node (lf 53332690051105) (lf 122060555403356) (lf 53332690051105) (lf 53332690051105)) (lf 9408965512754617893054)) (node (node (lf 1286173) (lf 125356808634426) (lf 1286173) (lf 1286173)) (node (lf 4228341791) (lf 114361223118928) (lf 4228341791) (lf 4228341791)) (node (lf 9076870068535266394278) (lf 8781713156148537688168) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473717)) (node (node (lf 1008911880453079196) (lf 6862999529118679597084) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14832771277) (lf 13288702022) (lf 14832771277) (lf 14832771277)) (lf 140203773452463) (lf 3482023)) (node (node (lf 130304812884133) (lf 900822191598682156) (lf 130304812884133) (lf 130304812884133)) (node (lf 8120967193) (lf 12616957966) (lf 8120967193) (lf 8120967193)) (lf 2023639) (lf 810733704162213916))) (node (node (node (lf 900812294652502150) (lf 126456924340326) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 138001528610971) (lf 1135043453861691504) (lf 138001528610971) (lf 138001528610971)) (node (lf 123710025212113) (lf 999889287565262874) (lf 123710025212113) (lf 123710025212113)) (lf 70926889394241)) (node (node (lf 846764701413228684) (lf 125358553464916) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 11806492703664705601592) (lf 129751768432748) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 128108608659657) (lf 3293509)) (node (node (lf 1026915284316102818) (lf 1117002669220626460) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1712209) (lf 1153006176398475290) (lf 1712209) (lf 1712209)) (lf 13577380161132323209296) (lf 3416479)) (node (node (lf 105564794618024) (lf 7084387492795500675124) (lf 105564794618024) (lf 105564794618024)) (node (lf 16846119067) (lf 1071965570347876366) (lf 16846119067) (lf 16846119067)) (lf 16980598971) (lf 878300893987373086))) (node (node (node (lf 2080579607) (lf 102265050841116) (lf 2080579607) (lf 2080579607)) (node (lf 68723570860061) (lf 12013830284) (lf 68723570860061) (lf 68723570860061)) (node (lf 6913040483) (lf 8781496943784004911136) (lf 6913040483) (lf 6913040483)) (lf 141304224751809)) (node (node (lf 122606352326807) (lf 5829873772398985314328) (lf 122606352326807) (lf 122606352326807)) (node (lf 21744091220) (lf 15570370664) (lf 21744091220) (lf 21744091220)) (lf 16040960235) (lf 3342673)) (node (node (lf 162734700568614) (lf 1144000075715706908) (lf 162734700568614) (lf 162734700568614)) (node (lf 14430150867) (lf 891816089708183612) (lf 14430150867) (lf 14430150867)) (lf 1859795) (lf 13087703092)) (node (node (lf 134702591025317) (lf 1144024269400817728) (lf 134702591025317) (lf 134702591025317)) (node (lf 139103322218709) (lf 122056528871456) (lf 139103322218709) (lf 139103322218709)) (lf 141304224768237) (lf 1035923581135798318))) (node (node (node (lf 101165808427158) (lf 126455112319016) (lf 101165808427158) (lf 101165808427158)) (node (lf 106115557138589) (lf 10335739930) (lf 106115557138589) (lf 106115557138589)) (node (lf 1099008067021611234) (lf 1153052357497454702) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3277083)) (node (node (lf 35736342732825) (lf 8264852999531353325596) (lf 35736342732825) (lf 35736342732825)) (node (lf 114362699792520) (lf 1146894) (lf 114362699792520) (lf 114362699792520)) (lf 139104127639781) (lf 3375461)) (node (node (lf 15637881001) (lf 1008916278968844328) (lf 15637881001) (lf 15637881001)) (node (lf 118211661586583) (lf 999920072951316572) (lf 118211661586583) (lf 118211661586583)) (lf 16712114405) (lf 16912572540)) (node (node (lf 1564851) (lf 1135030264822464608) (lf 1564851) (lf 1564851)) (node (lf 105784551419033653416149022) (lf 120958896275516) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 9335178535360133824700) (lf 1116999922857476160)))) (node (node (node (node (lf 10134560903) (lf 123154631360608) (lf 10134560903) (lf 10134560903)) (node (lf 12416622745) (lf 1117010363386036310) (lf 12416622745) (lf 12416622745)) (node (lf 70925010329681) (lf 140752253354076) (lf 70925010329681) (lf 70925010329681)) (lf 70927023841377)) (node (node (lf 51131384602653) (lf 12885819456) (lf 51131384602653) (lf 51131384602653)) (node (lf 12953575599) (lf 1112519964743286878) (lf 12953575599) (lf 12953575599)) (lf 1908841) (lf 3359035)) (node (node (lf 15235063971) (lf 810733702350274588) (lf 15235063971) (lf 15235063971)) (node (lf 14832738445) (lf 15570403432) (lf 14832738445) (lf 14832738445)) (lf 139654017630382) (lf 3506547)) (node (node (lf 1433647) (lf 9150449846254446313516) (lf 1433647) (lf 1433647)) (node (lf 6376104027) (lf 14898937870) (lf 6376104027) (lf 6376104027)) (lf 141303956185273) (lf 864776899690758172))) (node (node (node (lf 94568470126730) (lf 136348770959472) (lf 94568470126730) (lf 94568470126730)) (node (lf 1126003273486450842) (lf 9396355123) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123710025113761) (lf 8191291202118238208026) (lf 123710025113761) (lf 123710025113761)) (lf 70926084087873)) (node (node (lf 990895282651873420) (lf 138553498501216) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 17248559295) (lf 84671522357262) (lf 17248559295) (lf 17248559295)) (lf 136904835899593) (lf 3260743)) (node (node (lf 1368103) (lf 8265105201110486532124) (lf 1368103) (lf 1368103)) (node (lf 1513271053890756686) (lf 1044923083876270112) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 111830139851395718072385586) (lf 3473791)) (node (node (lf 12886311080) (lf 8412580087702768582708) (lf 12886311080) (lf 12886311080)) (node (lf 68725987057749) (lf 103364428267546) (lf 68725987057749) (lf 68725987057749)) (lf 16846250171) (lf 1008893187278503966))) (node (node (node (lf 10268893319) (lf 117658213859356) (lf 10268893319) (lf 10268893319)) (node (lf 35738221912093) (lf 135803645821008) (lf 35738221912093) (lf 35738221912093)) (node (lf 1876069) (lf 8707854082677108604960) (lf 1876069) (lf 1876069)) (lf 1157564759124213952)) (node (node (lf 855771900802187414) (lf 900814493674995736) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 179227241070663) (lf 1062934183582466074) (lf 179227241070663) (lf 179227241070663)) (lf 16846282987) (lf 3440987)) (node (node (lf 11342766245) (lf 8486276979910565527582) (lf 11342766245) (lf 11342766245)) (node (lf 14698569875) (lf 990900779068653638) (lf 14698569875) (lf 14698569875)) (lf 2007157) (lf 13087801408)) (node (node (lf 1098981675520925874) (lf 9371954901322555981888) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 139103053717661) (lf 140748226822176) (lf 139103053717661) (lf 139103053717661)) (lf 139105067180221) (lf 954870335466537012))) (node (node (node (lf 1269787) (lf 98967589650476) (lf 1269787) (lf 1269787)) (node (lf 139100905971869) (lf 13289021510) (lf 139100905971869) (lf 139100905971869)) (node (lf 1099008067021611172) (lf 8191291226307494019142) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3277089)) (node (node (lf 88521357631641) (lf 8264898035527627112476) (lf 88521357631641) (lf 88521357631641)) (node (lf 876635) (lf 108861046964238) (lf 876635) (lf 876635)) (lf 1135037413930598604) (lf 3408231)) (node (node (lf 163834346455084) (lf 1117002670025932840) (lf 163834346455084) (lf 163834346455084)) (node (lf 1108003719927611542) (lf 1153042460282191964) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16980549845) (lf 878287699444989976)) (node (node (lf 1564823) (lf 126457259884646) (lf 1564823) (lf 1564823)) (node (lf 140202833862871) (lf 130854501072956) (lf 140202833862871) (lf 140202833862871)) (lf 115457138711704186634747966) (lf 117661167542358)))) (node (node (node (node (lf 13356032135) (lf 1135030264486920288) (lf 13356032135) (lf 13356032135)) (node (lf 16711688377) (lf 9298276029010826690656) (lf 16711688377) (lf 16711688377)) (node (lf 8657838173) (lf 129757942218856) (lf 8657838173) (lf 8657838173)) (lf 70927023808577)) (node (node (lf 121506840682651) (lf 14228717652) (lf 121506840682651) (lf 121506840682651)) (node (lf 12819325087) (lf 84671791693850) (lf 12819325087) (lf 12819325087)) (lf 66528037642343) (lf 3408193)) (node (node (lf 99517145063587) (lf 8264979100320919928860) (lf 99517145063587) (lf 99517145063587)) (node (lf 7449747535) (lf 720660612170121242) (lf 7449747535) (lf 7449747535)) (lf 62129856946257) (lf 3424633)) (node (node (lf 16040452263) (lf 1008916279237279788) (lf 16040452263) (lf 16040452263)) (node (lf 14967087323) (lf 17180917774) (lf 14967087323) (lf 14967087323)) (lf 1121531563521933496) (lf 963877533110681628))) (node (node (node (lf 148439304486927) (lf 139651063988336) (lf 148439304486927) (lf 148439304486927)) (node (lf 35738222026797) (lf 114358337069136) (lf 35738222026797) (lf 35738222026797)) (node (lf 141302345474209) (lf 936838893184614432) (lf 141302345474209) (lf 141302345474209)) (lf 116061638501487749844697152)) (node (node (lf 52229017165851) (lf 136354743648356) (lf 52229017165851) (lf 52229017165851)) (node (lf 141300197728417) (lf 10335879194) (lf 141300197728417) (lf 141300197728417)) (lf 1117020816129425576) (lf 3195211)) (node (node (lf 15503532199) (lf 9298167905236374257692) (lf 15503532199) (lf 15503532199)) (node (lf 123159329734856) (lf 108862658150470) (lf 123159329734856) (lf 123159329734856)) (lf 2007251) (lf 10470121500)) (node (node (lf 1532083) (lf 1035937877538422836) (lf 1532083) (lf 1532083)) (node (lf 12839492374438441861204) (lf 127553684439066) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 68727732019293) (lf 107213658914856))) (node (node (node (lf 10671546503) (lf 138548935098396) (lf 10671546503) (lf 10671546503)) (node (lf 68723570810909) (lf 135804585345118) (lf 68723570810909) (lf 68723570810909)) (node (lf 13134604257418583777378) (lf 8707908125872637149216) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3547567)) (node (node (lf 999903581552459926) (lf 9150539907251877609496) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 963880284776317062) (lf 999887087334047776) (lf 963880284776317062) (lf 963880284776317062)) (lf 68726792478821) (lf 3277149)) (node (node (lf 128104447402121) (lf 8412679154799943008286) (lf 128104447402121) (lf 128104447402121)) (node (lf 134155184283858) (lf 1071965572361470022) (lf 134155184283858) (lf 134155184283858)) (lf 8121131061) (lf 14362894422)) (node (node (lf 417831) (lf 1008922878186094676) (lf 417831) (lf 417831)) (node (lf 9298167940976811278492) (lf 14765293660) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 141304224653533) (lf 1144021520219095098))) (node (node (node (lf 1270064576834273307) (lf 116559775957036) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 9298023808194401632412) (lf 14899634270) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 131407277777123) (lf 9445732879214366670928) (lf 131407277777123) (lf 131407277777123)) (lf 3424553)) (node (node (lf 123705863954585) (lf 9150341751067296202780) (lf 123705863954585) (lf 123705863954585)) (node (lf 1925325) (lf 127552744914958) (lf 1925325) (lf 1925325)) (lf 9298226494919463764140) (lf 3244397)) (node (node (lf 7315365933) (lf 1035920280788975656) (lf 7315365933) (lf 7315365933)) (node (lf 8120885333) (lf 1071984264059142248) (lf 8120885333) (lf 8120885333)) (lf 16443416757) (lf 109964250251288)) (node (node (lf 2023575) (lf 8265105231896812109908) (lf 2023575) (lf 2023575)) (node (lf 1008928926708973726) (lf 129755660517446) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 141304358887615) (lf 13423370352))))))
set_option maxRecDepth 524288 in
private def p20091 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x162c30746098b161822043c035010d0d661658358807b00cc01e4037806600da2cfc5890b3d166e2c4859a8b3316242cc460d8b161832026c1c30099075e0de81d68923163424845698b1a260a24ac58d092912362c6848c838f15a40e34c9b8b1a326a247c58d091d124e2c6849285bf0b2416f4455859a115208dc1c1023500ee019803a807300cc01c4c978b1e325a1b9c58f06e50dee2c7837a86eb163c1ba43798b1e0de2373c5471a411a9638386e687470e8c3524d7586d60be416a86bf0e521aca384c6e90e1135ce2fa850c9ae30b046b6c0171ad935be15a81a1036935b600c82009a4f00cc18b8d269ad705c40184d69861e10ec1a24d678b960f0a6b2c16904011a961d0855482e705cc100469583c61a9434a466d8e5219b26b1c4c30982114424a4b2396622c8c0498b509ac30b2c1864d5f82fa332a11ac1bf04691b7e36f87070d5935765b780951651356e2d9860a966b172c2754b1f963e024404b8b26963f2cd404a8b1e912b227444a861d1131356618983448df31c8437c4d57887217f432b4d55843a00a2389c7130a6d354e002812e9aa302445dc4d4f88420f026a6c3c11a971b6c36346fd8dfa1ca43634d35885e34d2119c1bf04651f8e1cf87e28cf31a6c33c4d4989ae13542aa443d861e10f41a04d478626351621b83449a3310e468c4d438c0a10026a0c06b02ce00c269fc5fd0a2934f62d782329a770b342aa46998e521a6269cc441068934de187843d068934d618783449a6710d41a246778e0e19da36dc7290db50dde2c783769a630e7c2004d2f873e17f421884009a5b108c19d4d2b812e0f0a694c4290675349e05480389a4b163c2c584049a470bf44abc58f0b160ff24aac95505b2255a690c1f10aa2123a68fc2ff1a3b120c2894d1b8156044a337c7070cdd34662fe84008bbb107457d45d38ba617742aa4d17830206b263fc2fb060231f60e181c1002931ee20e842b18a9104e2098c7b082210746414c7b882631f42048c7e8827104c214841f18f5345600483190079344e65382e0844300b4015822100dd344609d8c928e031ba43804d0f80ba0dd2678c58b054233c2305c58b0c1532f60de821703ad08c60df8230903707ac0f380de8edf1dbc3b547e388660f7a118c29f046116762c4859c8f63162440d47838e521bf23bec58919791de61128cbc8e871de43f187430f051de63d887790ef91ec607887b09a1701540374cfb83ee01ba114c1bb045133be0f581e701ad1cc6399873099a71624111859a90870e6c062807c906f1994354c7290d51206e25e8cd28f6f1ad438c86668d1b1c8434646978e661a5a3bcc0ed0ef11d0e07480f10f6d1a7e39f8d0b0e850ab609f849084371a7c15641d58aea086c0de82710252075240bc589044633ba25cc5890972166a3f9c58919dd1fb641b88430c42206a3f4c2a50a2518d63f68817106e18d43f447ed8fda1fcc31887e28fe718cc31a881686cf1fcc1b3483d99f618c430e883c99f315e40ec47f399f21fca0e4c1b9039134362c585a90c0d342e07287549a0700cc6818b15006a030c05f8b889a131e5c31987a29a0f06f413882130af2075a682c4ab0ff9340e01a8b8b179e34060628bb28edf1dbc31487548d031c3c3404821837e16d411c47f38fe618d44104cff8d421c7e390871e99fb15d42f54cfb902e186c41047b181d61ec20edc1bd03b533e630e861f0fc533de340870f0e451a8e0de821303ad036e345871c81b303640fb80da8cbf197c3514cf58b1215bc67981e90b351c462c485730432166a330c6610e2214da679c45109211a2e397868a99e316d430546918cc21a440f1467f8e4219fa37ac7330de933be2b6859a8e1b1c3c3864ced8a9a0802675c58b054a182c306854d19d3067c1004ce78b5217a40c485ea8fdb1fb431b881a99cb06fc2c585b50aa9338e0de81d483b306f40ec4ce1822a052a66fc34f06c517c61d2808683a706f40e945ed8be214ec2f64a31837e16bc11b4a2f837e08c2470c58911c111de2c6814308a6123a238c4710a7a11da03ac35d172901b603a81eb00d905d60f381f502e927664ec8a2f0c3228c266ec57b08dd336e325829b0c15336616182b70401335e0198191063200ea37fc6ff0d571c6435545a1843e1682170c2c905c133562c48cd3844616821b3c843103618943f6436186c214fc1b348e78a76152c1af48e5830600ea46fc13f09252376111859e86fb237446f88e506fa239a668c2250b412386112859e91bb236c470837f11b9236e1c1838911b5333e0a38451091d33362b78598995300cc65446838e4e1a0a665c45b09d1332610982c68d0f1c1c36f465d8cba1a1a663c4cf061933161d385549987133c27d46858e521a12660c3ab061932fe2e584ec997b15b42ce4cbb800a32e60b8802c8d631c9c3584cb783c61a243998690996b0a5c0d14cb3832e06c2658c163005932be0b5802c995b0c441a146638e4e198a655c069040119ae393866a99530c4c01d4ca78b1a04fc1004235854216d411a4ca582420052651c21d020601ba650c28b01da0ac264fc58b0a1e260e0a384949303260c51584a71301260e24c849d1305327624c89fa936f082410689b6993704fc2474c998932113c22f41c7840606e412881c6992f01641ba4c95840608f41574c93889e11f208ec11d0029) (ReplayFast.packedGroup 6 0x397618c81930079375e3948dd70d75396e18987129cb30e64049807c9acf025c20783971acd395e37e84e89cab1ac433182d5007e0da47174e5385ce0d0a728c46909f10d0618983408443006c173802b05be01641104e4f87560db402583588dbb1b74726c6ab059d392e2f084f89c930ae46e1c161036d007600e8dc29c8f01541ff4e458d960cca721c2c9061936fe10e82c6975b01641bb485790ba21541bf88569757022c6df808693ff0c6c21583329333106419949919b8e00a24c6c23f1109262e19382d4930f0c84199497787f20a9c30649059756116c5d6425784ae096c12589ae84a7094c1208901047a2412120c2530482091c4c3497393fe25dc24f8972930b0614708425392062614129898c80af015c4cc898b047a264202bc057131a09244c34057848609544c2405380ae014c00a4e418642010271fc86d095622f271ec6c5066938ee335884288c311841d14e3980ba005271bc48905c538d62ed857b07b938ce19080429ba707942cf49cb864e011212fc25f048e272a50ac41106730c7419c4a058abe374a4a3c71f0e151cae25189468d2f1a5c39549ff895612844fc48378b1a162c288470f803a0b821c2c2cf106e33ca1bec37d0e1e27fc1c28381141527fe502838b14291c3e1c6870f070e27fa23fc47f074525c64b88e3313e612a44fd4e33894e12ac4fa497192ea25dc25289709c63131c18f86929c5f02ec1ff4e2d86ba0efa715c01b05bd0f8e1cb831d0d790f761ee82fd07c538a618980389c4f10741994e2586260d0a711c0ad1c43061c01e4d9b9956366a70fc6df07890d0617383409aff35fc043417b899605ea6e7c3191b9d140629d859c89f313e417f85009c3b051c2474cd18b520fdc6684e1b875602222d6c01518fa050410045ab8b5616b41864293852617da70cc005026505b6174801b02d9196632c86570ada237270bc5a50bed38562bc8cbc9c270c8419a8def0081384626784fc9c1f16a4305433f86220cfa706c39f0619382e18f8523066938262fe85169c0f1cec2918de70e2d38160c1803c9c07108c29283309c031a04347467d829a19f422f4dff860e13ea371cc990cfb1b8c33e4dfd8b2633fc1574dfb886236026fcc2f90d0e0efa6fbc589097d37d60b28df3830a06da6a7cd7b072e353a6f8c2c5036d37be33486ce9bdb02f401f4deb884a0cca6f4c6c50661379e35a86c89bcb352c1e34de38e021b3419a4de187321af26efc21700dd377626785149bb711442aa4dd9864e00fa432c44510c91bae20a80c306560dac1f786eb1baf19a46e04177899605da6dec08b1b7a021a6eac317014600e26c7c6df1b1d374e10485929ba3067467943db87be0f6c2bb85ab0aa9373e0c5803a9a9f1a1c17c417386ba353a08dc14308a6046a0afc15f02e535c63358d709b9b0ca43494d8f881e363a6e5c36d06b1372609280148e770c9439d4dc7800a04c2348c6910cf6054a6e2c5fd0899331e1648cc69b87007c1004dc18656030c01f4dbf853e08ca660c4cf006a33026dec29f0d8101ce10b80729b770c640c8803c9b730c640c5803c9b5315cc6d44db789a613442aa4db58afa076a6d9c12d025e11b40eb4db185ae065c23c85129b5f1ad436e4dad8d7a1b926d5ccdb0a2534762678d1c9b5308642ce4da7801e04ba6d2c21903ad368e16b87b719e536861d685549ac3178c2ea83a31ac215526cfc29d0d813676267818509f5366e0ae80289b3317642aa4d978bbe13da390c1850e41183e15085b50c1d365632085ea9b270d3c1ba4d918afe32f2390c163036235bc0db819f19561c826c7c397078132ae0358caa9af70e5c6bd4d8d8d621a9a6c5c46909f536261f786a58d4a1ada6c3c183006d36160b580289b07006c0154d818bfa0ff202fc05b00be00526bfc0cb011608cc360854b0a760d8c1f04d7d89060b726bdc409078135e600d80149aef132c35e4d718db20f0269ecd6d005134860b281b688c7045c2314d19858a0442378c6f10ded34460b881b49a1f045400a4c9d858a06d264ac2f70785324e2458ce091cb0eac68c48db80d2057239dc47b05ad1cce16b850b0d731c2435c472f82c600a2396c2b51ae11ca61b582d48e4f033c10047219ae200a2231c46308fe1152242c48502951c662da82a1046505b624182e082bb05740b682008e2f0c6c19a47158b0a3442389c03311c91c3e1c788da8e0f1614649447d8b0a11f22c9c5810b2517e62c185f88bef160c2fb4703893632720e5c1b903951bb61438c948d8306fc69e469b8e421b020f1c72103c519a634d8668869b1ca41a646bd8e521af2338c6ed0ce11bce38786f28de31cbc38946e98e5e1cb2371c72f0de119ce39986728daf1ba439d46d58e0e1b52369c7190da51ad638c86b48d271c9c34946d18e4e1c0a361c7270dc514de38b85368d831c5429b439d8dae0e721a6c6d106990be636182f88d7f1b0417c46bd8d7e0be2349c6bd05f1078e34981e299eb00d406c4cf3864e01023bcc5890ef10ab62c682ac89730d546874223844612e2256c4ad19e9336e2c68cf299a3162c66d45f1806a17c2667c58919a133362c48ccc8b4316242d048dd8b1223724c1c58d199d237e2c688de811300d4044408b806a022a046c03501190b8e16482e285bb0b2416e46078b16181a11cc1bf047108de0df82368c1f)) (q (ReplayFast.packedGroup 6 0x3e4621b83469f1f383c28a4f8d885214ac1984f598a3a3d627bcc2bb1ef13e2e16c837c9f1332ac0894f879f0e044a649c19f192533a66b78ce89f0f01540874f85819e0d1408882fd00b20ffa7bfc2eb1efd3e0e263851f09d13e066d0808c9eff11041a34f7d83d2068a73cc2e91cf13dee6558d3c9ef306040db4f7788d615e409a4f75834217fc28b4f738986130422884749ee30bec1a24c6786ba2f32630cc6702da31827b7c2f5114d3db62198d309ed7131c28d8cca9e5b027c7964f698952250a7b3c2130401350e219839f1a8538c628784be9bd31074718851f063e37a27abc399177939ae6bb8f5682bf32ac0af8028831b06347354f578d8e3b2a1f1c35d083a28543638f5707c53d962be81d69ec736440eb857907b93c3e0358f0e8dff1bfc2764f61898e0c943494f5f8536183279ac4cb1a9305fc79a45db8ba2176c6a445b78b6e08da7aec48b05c53d6e6e585548de30d2c3784adf88162b7a7acc4c709d53d5e17b86a90db6137e16784df077d3d5630085b89ea7143c1714f518bde19527a7c39b0cdd3d363358e589e9701bc0144e31873238c2621c45b18853d2667b85929e8f06f40e081309e8b0bb44534f43837a07042a0855108de04c27a0c16702b2080279fc05504013cf6358873a9e770e6404a866e9e730d744564f37801e04b279ac5c709d53cce1cc809307813a0e18b8e829acb0e6473f8e310d89056e0ad8d649e63011c04643ef817e0e6c1f74f2f812219ba796c3a501113cae09a8d07036d3ca60de81c1026522ee45d88bd093e22fa793c2c905e21d6a792c2bb05053c8e17e830709f93c8664b8553195505be160816f036d3c7e1ae8a7c9e3b06242f384f898bb102c2118c5c9e3716341714f1985da00b21ddc18907753c5e18f852306613c560b08f04986f0e641cb8c369e27070c0df808a9e2310642168c829e1f059c0144f0d8d0e35ea6d0c3af1b410ce620c83389e170bf427fc30709fd3c262c883929e0f15e40eb4f05839a04d2781c57d19c53c0613d8eff813a08e277ec53b0a9211ca77dc58f00c2080277cc27b01020a0a6fbc58d1bed3bde1098cf48fc70c542f380ab0fc51b4636886c49ae70ca46b94a2d88f614842fa8a2c9deb0b040db4ebb8bea231a6ebc5611d75095e1938dd68483095c1204ef3863637aa701c31f1c051de60c2877899730bac65c40db8412036a778c3131a7101fe1cc807e876f023c1db4ea1999a3a8275cc6271d711ca619387289b1706146c54eef85d632ea76ac3191da9367e14c8d9e9d7b126475e4eb584123ad216bc32705ad388e18b8e22807b0c4c01e48e5819a239238ac49d0e293a1618b8e849d6709c4759446389aa118a25cc58f0971088e2b78222919b232c44e862911990eee18a83ba9ddb0aec0db4eeb83ae04d2658c01b19611de618a817108d204d46ce812f022a045c27c85df1dd600143bc4eeb85d212546d484be8ef31de40174ee985d632b2773c4371d993b961738cac8ef31de42614cb185ce32c2771c42b130d3b860b58030876b0ed427347e98fd21442753c2eb1ad605c475383469dbf032c15a810e887b0b9c21e4edd88a212c464d4edb8a520cd246dcedb0056236c0164edb8032005c76cccab02ba00c276bc0cd075602740434ed5832600ea769c41506d60c8c1f74ed1844a1672767c3211c4d3b3618883449af70d746bd43c987920c32765c31d08160cca4ccc31d133134ee1b4839091630b2c69d4191832213fa1c3c847070e22c2764c31f0a3e0cd21fcc5130a2e0a9c26b83f90c1539161e0831d0d0e3912763c3211bd537361cb8dcc9d8b131c28d84e89d8714a438b4d9f81fa36fa136c26d1b3d036e75a80db1409343e164801f1a1d3b0619187289d7f11bc18a8364989b01640374c29985203146264b23806a00cc58fcb1f16453af609e85070e0d3aee12c84e50b9937f62ad84a90422164a06fc06101bd157e10584ab0abe18cc6fe4eb98ab212ac2c94eb78aca072275ac55f03913ace1098eb18af2338a757c64f043e1df2756c3d508993aae0058ea982c604ba753c109036d3a96152860c9d470a7428a4ea1801636a466a81309d3f1cc42fb4e9d8f1612ac3d2483d83f6068a3f6c83d0fd93a6e10a857d0252076274cc5731d3133d614c82c68e87038467a87429d3308642cf4e97843215cc6714041864e010274ac30b06023a4e0c284fc9a1334243d2481d8c161442404c57f0d450ede1db881d077a2022748c5e109f9385637e84ea877300d401980af020a0ee405b43bb8bce13f21dcc3090602085c05581d71c2a15fc1ec43b7876e0ee41dd8810876f1e641db87a89d1f0b241658bac8ec31d8c3b080149d1b19043be4e8b8b2222d2744cccf19aa00c2743c7b1199e00a2742c0ad1cf93a0e051803c866f107419b4e81874e0ff26a4c5551a920b347064e7f884a0cda73ec18d007939ee10b81d29cf3006c0164d4b9a960f0a73bc2e71ceb006c1704e7388a21232738c5911151346e15d8d1a9cdf029c0c3803680ff089c04a807e9cdb011c06480869cd7029c01b4e6982b204540964e6782c606da732c46d08ca1552731c40b067137fe17e8dfe8d2b06ec14786949cc30c7c28f83369cab0c9c72a4db188d20c640c88cc28083198c3588db10081397e0978135022e07442aa466f8996089c17c866f00fd) (q (ReplayFast.packedGroup 6 0x235e0668ec115f905ee5208a431ec22c0c0cf81a119562bcc0b18f790e5a2bd40be817a919b0e6420484b9818a31321c2cb1906ba2c5c0cb845b0709123e1b08feb08e22d1c4f0427d800a00b20ecc2970546044206fc2e7068e39dc173801b05be110421b830f062216340a380df04fa00aa08fc1d9023e276213ec17d00d6041448d8f21192e0a9414e853f0a9616742f4827f03ae09045fc81d3823a233208fc1d904f9047608e89d903b2401a08ec61b0c4618544ee40df85ce006c16f8311061e0bec18080df195e3504015802d18fe01a46898297054a0a741a38441020a10dc74484b9192e047400a853f0a96047c2f482830482268c5fc89971329037e06f82e703a60694018427d8c5a28d20ecc6330c3e18a451941d381be39dc0a3858d05ce006c16f8311061e0c4c03581d3068e110421b891b1e42325c14e853f0a9607642f4827c81bf037c187836105ce123c0188347088205c474489a1133a0e3446b495583e6154c1ba448f85ce074e082834681bf39dc0a3858d05ce006c16f895501be02ec0e9848f1f223c82247c0310352042a0e9c30f0622079c14b82a5053a123c0e9810f021609042208437192e2fe42f6853f0b3a26544d189978c36188c4cb4995932a26a430c89aa92ab0bf44aa82a3053a02224aac2fd1e2639b473b81470b1a0b9c76c448f83ce0acc14e8cf881bf39dc23c82e700360b7c753848f03420d1c21b80df12a9123e0a381a3091e07dc14b82a30a9e3f9c1ba4b47968e116c5a446a59d821a94769500f88220ccc806cde70e5139663368e589cfb092406d4e21814e38826edc3a707520c1c2fe8e1109f614442ec8dda9b1317847084453814239f20a1c14308a6124264ac0bd1bb113b664a84ec989b0cac1b58d891315247e10f856f0ca6167248dc109043a3132488c2070395094e4a7894b0c3a24ea120c2530482246c487823f1221246e12882451235245648f8914a01729642048a5ca0132dbc57d872916ad401e309889a8c4b189445c491f848a096c48f445589a21152802cdc7005d0fd61fa830ca0030c542ef8e109fff0d5402e804c9ff315c42ce4ff585360a542dc4a83814e36ea0dfd0051505039e1d581bf0386039a742c18502ca11a409a4a719bde3742492c0a71cb9236604f8ff48eab133c18a8e0c84f306fc0de818704f11d4604d80388e9b1d443a6823d0ea921be24f84ab10dd23460d181ac84f30aec13c40e7819a0232071c0e701d6038c49240e791b2039c4684885910a222c124889a838315442a081c1037a060c742846f026501de538900500ed3fde0198d7880ef01dc5344e8583063ffa73fc1831ff901de73f832100ee198c0df81c3007e370405d900080ef01dc5364e7f9cfe1b147638a7c9cff29147fb807780ee39fa335c66b0d8a3b1a73fca83017a0c8401f86650cc61b1453e83c38db60c841e148638d8a3b8a1e1c42501260e6473f83c309ba1af203bc1ef03e601dc06b8a4510c63a1453948639ff202f40df88628cd719ac72c50059b9e2912801c1851ff93fde7fb8a6ca00302341d58a7e81e710ac05e80f29c4f1b147134fff82ca3ef27fec1631f793fee18a8cc6916f172c45b4ff9844e29d26bcc1c103860b246bc4ff781463fd61d28f1280ff19ac03f437d8b3e0df2372c0970dc93fce15c859c9a7711e42518d3b05c5364e6c983e09fe315f42aa41cf839e11ac09a4fd78e021b3419b4f3d9ed63cf437d446188ce118246fc8df1ce611dc0974fbb82ca11a47eb4f63842e3d8a0bbc65d02ed3d660c08fba8dfb380c37e8f589f3b17147ce4fef84220532372c5cb078d0fbe37e8f8280fb0dac05f83ef07360244372866d00f91c1638286b50e75292e0bf817a9493292c52482009fdb10b4198426b84d602e40434feb86ba2c4a5c3c52d170d3be61418ef90161044e162843f02253fa62fa88b89e2306247df426b811a021c133826b036d33b62128f108a87150c67649fb832a06b24bac4351d9921864b989fb13ee128c4ba485190b62144311886099bb33742a783629e1310a47844fe7886e043a7f2c35d18253f8e1e2812c9fc305840ab82009cb302f472c4fdf80360b9c16f4fdb830a3f6a7eec31b066516b62d6814504013f6e0b284691e5639427ecc1af1fab07a47ea4fd789f213ec66181b7036213447578569097d3f560f381a283fb07f40d14eed83123bb25d1c0bf17453f4e0698200885f10bc7664fd18312392a7e7c30707c13f3614a81b49f970ba416f472d80521cb40db4fc981863762112c22500dd3f1e6d4859d0ade04c27e2c29b0a293f0e18783429f6f067c7db4fc18b1a16242604fbf857a06da7dec1bd038204b27ddc2bd1a413ee635586c91dc53ede0d082009f6b0c3c7d44fb385ca0d0a7b3c1bd1ecd3ec60c080a51b4e17c20bdc22702f5225615e81ae8c4b17cc44a861f0c4a22d27d7c1631e313eb61628d109ea314e42a1858b1ea13eae16281b29f530bcc1a14f1583023c527d3c2bb1a2d3e9620b833084371a2c10d4d7d890635f438785110fd20dd42a5860a99f309fc67c82789f470cac3494f598b8a3d621e2c57d19790be617c868707893e860b28e789f3f00741b882e29f3b131c28e84e69f37131c28d84e69f33116c5f14f97803600a213ec27d03293e561ae8bfa9f271a0c0bb42638552098a7c2c4371f09) (ReplayFast.packedGroup 6 0x3e0c37d86b10e762a323e8c54103ca16723e7c7cf0fa231f2444c889047a224249bc933126e0dfc49e48f5925e23d4255892c921f0a6c30548fb91f62c4a2d9c5b3198923ee5848093160d13fe0b184fe8047085c011430986120c0c00a48ed86020c241f044ff9aa600b2011c023057601ba200c72b09fe10021c4c3890ed922ee499855d12790a4e28482928dfb1bf447647a1882231ea395c2fd0801130e6ae8bf087db2fe45f8841717d9051614b81451ecd01ce03987a48247007c7ae40fd8e56189c309894e80e71e641c487a08047085c03880fd042e075c29f804d0afa15cc29c84c3117639ec0398d91037a009c011806f056a25e465581a70246338462e83ed002a1e763cc87a506fe1e7245dc0fd020602cc0578e7b07d30c5c38940fd842e03f403743b795fe2cdc5b3899916f103f610b81d70ae614ec29f8d0700e632bc08482b501fa040c1628e1b0c16325c1f48253183901ce03983b7162e023c45d470396562d4c04a8b70876f1c0c10b8f65076d1c0e0b28e7a876f0edc10b8703097e15cc7758e968e071c0c1dbc08f1bbe042445d8f63195e069c6ef8109056a03f416283b7118325ec58643b782fa023c79680891c360bf41838d5b1cf60d1445d8515030a2c4c1db8b1c9177361c73d486f85fe3f3a261ce7b197a15cc03984c31946361c58b44c382ca130c260812b0e071c0c0d847ed88d2130a395c94d12a2186c4a9425384a61cac315861512811cae4a88631127d01ce24b8e9900e50ee61dc872b11f6127c47e472b89561caa1dcc8ff129612844a4412f8b160a6c7b340738fda39ec03981b1025e04ac71f83b88fdb0ee403987030fda12ac25188c08fdb21bc4384703852e16340a38f66877304bc65e857d117d01ce73d816300e639ec094812f042e06f415a8ca7117504be73d8217025e055c1dc82b5121e14e40eb43b9825e0ee473d46fd8e0627e425289f68773058c039412f9bbe04bc22b8caf056a03f408183b905f60bf404486fd0fd925ee583809516251bf673d821702461e6c2c68f6702921bf400a47ed88ae1fb473d4979842e06f40eb80710a7232ac49cc1151d511fb615a821703ae14e47b381151d5201c237ec1d70a7e01321dcce7b08ae1e6c15a858d1ece051c0d8818502fa052408a89710206361c1628109092e0d144bc8f63163a0edc22d8b72876f2c6c58886fd163104be22b8e7b092e364410b8001001600cc1808309077224e409781a712e21e6c2c681d71a0e14ec1f08b2302120ad41628345076e3d9c4bc86090fda2dda4bcc48b18be0bc249cc7a509521e2a476c9f513e2127c4f9479b92f22604514897b144d0fb63cf879b06fe1e9a1f4c8ed07d224dc1f6894087d30fac1f4893891db23bc47683e711e532be10b829503ae14ec1194c5f829612142458f1898bb0b641bb4c459af636bc7604c438e2e379c4c548438732210c2058d70881f030c2078c3d872e31321f7c3ef1d911a4e3318693007e0e547174c29860e3602396c3270e592e962cc8ccd0ada13da1e1c321017a00fc33286630d8a0f0a581c45108e52bc62ad84a50b2516c62d8860694b710946f28dea94870f5413a85ec80fb0c8c03e417b833a05ea352c39b017e1a92512c2c905e525fe2538be28a9f153c2a483b089db1b6c3c184ec92fb310c5218c5e878f0d7436e83c692f712844be497992f228944bd849b12fd289625484a31449169e2d3859292f312ac24f84a512f1290e22d8c44946b30a45d2470d8a0a1c3239bc5030ad11c362fb852f0e1a1cda4f0cbf9044e30f24eeca2f053a3f324dac4351ab1251e6ec8def1fb9033e06780d11e81248628a8511028e124234bce55060e01022e6c6f90e15169e4a3852e8453169c2e686970451246610a8eb0921f06f410a82008497092c122825d04b62482125c24b121e09844da424b849a092c48c49af84ba09344d749d9855e33fc50249cf847e096412889b4933326646f78dc0867337046f783389397109462e49a98302392208bc465022d09e605382788383335c0e049118ad624420e7c169039d268e0688d4293430614728499d84223ae24cbcf471cbd0f6e18383da932b16c4186491b86260e1246bc0bd073205cc7a686d8818b03141cd841118991ede2fe872d8a2a14440cb84791b451ae6190900e8cbb10d45f8450d83420ad40d644559cb21b1a08bc117091211521c2c2eb06850cf628887e91ab5047e2e285cb17f1047608e811f139d037e06f833d061e0c4c1b08feb113d04463db898a81bf0d1c17580df06220c3c18982ff05fa065c0888b7116e62d5c22d817b16ea14341c2852716ee067c16285fd1b023e14288863f86ee153c2484385832e2dc422d850d16ae2bec0bd8b7514b629641c280bb0546033c4e5815d19d219941608783036e132c6af438587fe0da41c2898a8a1b40241c2c6b30d523fac167417b8e761ae420f4111868e0bac06f831106260d740cb811116b62d7457b845b059e1abc380870902f62d7c28d84c7065a3e747cd850d16c216ec2f982c50cad05ee5288a53033e068465584cb167e058c7bc872d169e05f465f411186ba065c1c28a4315fe2c04520845b059e1abc35387090cba1b5c358841f1606067c0d08cab02222bc41cc817a883f146c23d84c7064a142a088c8d71a32044458282a90b8a164420f85270c7d)))) (q (q (ReplayFast.packedGroup 6 0x29d401c832f0a121d5c0748a7713bb1cf473d874e8a130bec01d81870e321dcc3a58bf9060a06ac14a87690a2a277436085091baa1dc464685cb192129de3a28013000e004407682550ec23ab43b84a7585f600ec0c381a70eae29cc3a280e90e7a39ec3a7823d04aa1d4c136877094e70bec01c80810ea6090c11e87710e9e17b475880a319dd29a608f82fb0e263122139c2fb007609cc01c4a658e9e08f43a94a5d80821b12431c04110c5047e52e830505f60b3400382c9023e29a4693803b1cde1c4c6e785ed02fa2fe46358a7305e23c646118a65055a06942898c6d1e7a31ba539c8030b9631b2534c11f14ba3c9c164811f14ba001c78c81631699047e18282fb023e373c6c58b4c823f0bec58e8d271cde1c4c2f6877118d6047c613491184222442533c2c905de1d6a532c2c91801029e0538e2894c3001c7434a5d9a6e0d843ae835d182d0e261c4876094b3006c7e54a558d8a198c528c19d1c6528568068a14949f00d41d28ffa949b0d841ac409d813a033470d441583862eaa03ec41500f929261888e92948b0c4469c46038c0637720e1c1c300963992064c0c91e6129062348b1694770c747d24a0d9612283404b8b12945727a466d85109453193c2f44a27874e3992434c3a91cc91c76434871d114d1cce29689ea8e3b12ac45446f983ea12443f4446f88e6061423741498036052424846e9834234fa34dccef19e90c96192873283bf113c37c869b03be1c1a272c4e50ac212a46fe87230e3a1bcc374845f0a6a375a509c1e703d207940f681eb1b3528462bd8cdc941f059c018827d042e04b2506cb3113ea2d42488cf4902a9083e72686be82a3083c0a88e011221281e13786a28aa707242a98c988b9b36b41f840db894a036a297c5071d7a17342974a01844613e24fec01d05c527e61038eb693ef0ef45dd4695809e1a524f4c511028e14524b7c9eb12de12844f449c9939a27f412189c893eb025c58649f3830e32a2348c14309220b3400a4289851204e4105869093e3133c2884901849224024dbca19143618a44e849b58b1e163416e40dd83d6079c06e44ef89de13c418649ad85a211ec7398a2a92f7173c2ec88b085ef0bdc273495f82723fba4aac29901b9254e1cb83291bf125462678311174925261cb8fa2927f0eac04348d988160e5c72244ff82c613fc13e8fe300611f4608f8a1287a73ecc1e9402f80360ba401747cf9bb237bc76146098c9218223e6c36d05c51f2e1888cc28ef7007c24582e08dcf3534198405380a601ba337c4cb02fe2cd2325c4cf07750f4e0c28fba851706e41458cb70b4d0f261e983c88bdf190470745e9843e166a2d8c2a31e7d169e2b28255039115ce1378ef6846315cc6d24081810208c2031c0631c71156602980228aa71bcc34745518b62343427e454d82e239e2056c0ad1cb9151e17b84091c5913061628d5686ef0f3c1af4279894a22a208ec0251475039e0b28134804b291408e80e70a0615442a081f11cfe373c7fb8475092a00940be8279127e2a3a13cc1ef0a0607c40d1854103ca05c425f859d1f5a01dc547402581ce140c0f885511fee12546e781bf0a8239fc23a81ef034600ec0d88c7f02e200947cc89f313e2141c4d6411d81ce140c08e86e70aa2150413c847306ee252437e8be286ef13040f780e70a0607c40d1811d0dce39dc13c802506ee2904530819d0f9e11ec546437783e6154c0738503023a1b9c73b83770982009c01281ef03e2068c2a0803318fa0d8c2a3819d14d1151e3e687cb07021dea260c0e70a06047437385510a8209e423981e50b3e1e6c5f1411d84f20bac656811c84f3039c28181f103de151c658816312aa0bac6b181a3068e06d432987d0823b15040f281f305d605c47b9834700621f44220806e81cf06fc32585510a82154c0738d3506be04744a68f1f12aa11cc7cc88ae823b192c0738d350a8213642a681f103de07942a382790ab232c47fe816312aa060417585ef068e00c421a8dbf0b3a06d46b184c10a1e04745334559949e09e632580e71a6a0cbc26c85510a9a15040f881ef03ca154c0de8e7f1fee32a44da891b08ea061c1b2859d0bd20b1c7cc84911e3e28445068a0f142626dc3138559093e169a073c64b12a6039c5228ff704f2349c53c8a7714fa29b453a80950cdd192e4a8864b148a373c0df854d04f2150469385ef0aa2236423a8ff70a82154c1b281f306f63c7c4af897b14fd26062e583c692f70dac53b495f9402281c2708a0291b307c40f781e503e607044aa81bf1f4229545208a5d14a20c8439484cb0d661af446c839b1491192e4a8895f14e62554175834301be192a4a8c95114ee01dc4a8897b14aa3fdc5494955a006058c7a1464b86860bfc1a385510a9a07bc28985150c16192c0da895502e238ac156497b80360b9c4aa82de92a325445268e7f150d254653f807714d207cc0f780dd12be254452a8e7f151d257e5328e7f15212546061895f1c4a0d0c187895092bf030c2a981f305a20dec2a881f103ca0bac248895f1b9e133c4a885110a2635a4675495f8aa2150423781bf15020dac22d895e92f302f4424495380ee29e24a8ca5914ba402c61e48d980ee236452c80e714ba0e5c1908d77037d19be1cc831b037e19bc53a494f893e1da24a6c2eb1f2125262a08dd2927f3fdc54081bf08b6) (ReplayFast.packedGroup 6 0x58c09c849f09321db41308764827304c40b182c9059a0ab43b88769060a0bec09c81a50e9200ec27e84e316f904e63b38769060a1d2c289850716fe373c2388c8f09c21d92098c7470ee204c43b68769133a12ac38d873102a6013c30882cd0592078409c813b051e1d2c3b387730ad2140c70b4131809e184417d8131092e1da40aa8a67065e3dc41a186530c8e12cc3ab877305161d9a0aac4970e8e001c01684b709661d943b3856109c21b8c0a74131800e0b240aa8e990e8e0bec009800705921da41a182f3005223842b78765026225fa147c2cd059204e409d874b193e1d9a108c05512a9054e108815319ee2672145c5a5051a1c32139c7190ca9098616689dc835707cc0d542078956257a102c1891d21080e2c585b283230c640c841ef84b226ba0eec56d1451013e2dd804e83970c9c3db41c98a3e35920dcc2fd1bb506ae0f58f9e82a30bfc1ed411f9f82358a049c09311ad04262c48f5080f315ec75f4065a0061c82027c0810392013c04086951071013e032821f0b12013c0a882cd0592042442082c703de07d414d829514e622c46d487dd0fbe12542ab856f049220143d88078821301943ad87b114ea09cc5854079907e1f1441a882d0fba1384102855280cb29fc10180650faa15943f587e10c5e1ec425b849709661eec3f287e7040a04ec270844f0cf901966d48a7e809f0d240e5830305f6087c08f828b020e0f840dc80650356013a032c1510ee5013e159823b020e0044145810906060404043821f0b12001c4128065040204dc41087531b5200441818087009e1ebc3c887d700f227da027c1bb00220c0c04381dd040e0ef43c087b5009e201a103cbbb00f21d120eec1bb0f121ddc3cf804f851e081c02789f90b0e32da0dcc10700220bec01c83030202021c20388c1037106ae2a0859c823f020400382c904c2047c0ee81ab02063dc401482ef0fdd0986040815107020ad40e5821f04c21404304426183960c1417d82c904c2069c28984ad09ee072c13081ab057629d40ca426186be09821c0c83f0c56208a1afc1cb1b522112130c2bb0396087c0a8830300223a5c1af871904c203e40468ff906060bec1c04261857605440e58e9706be1c64130438187b202da1afc7c90fba097459e4261967a09843c6824f0f8d0986130824d0f290d26101875683971db404081c98c4e1da209ec13d0e9506e62b981070e8105460a88771148602020a8c08106be0e0414581b91b5207243ed856b0b42247c24b8151100507260408381051606e42b1861506be168448f84970ffe05463d884b302a106e64098615101905460408151105620ec3ed87c31066081428287150dee1a2c0e541518b0618542d287d9104e1efc41781b9040a113c09d81511d1e20541a486610d121bbc0e485c708bd05463ec81510f090e061c086150c2e20621c0c83b0c42207a1afc20301021fc430a87ea8407020410185f30c31080e15480810e4a080c1af8803096e18ba1afc203010220ac41d828b1026159c401862f0f62125c25987c31066082c09d844f029a19f428e867a85170b2c53c420381022a0414583810efe0d7c1e880810c5a0b341648619101a209c4128c9f0ac61ffc40a882f0f62161c1a4849d089e36a43ec81b904061a2434786610de616f422f43d1810218b42b78ed10c3220343c2882514ed0a2e3bf808105160f4430c80810c5a25dc3ff862f09660fe21e8ca8101010a2e040828b15010d7e165857107a21e9c1af428b8efe020431686190fa61ee441288150b0e0144040862d0ffe1ec43df8da9041604e414587d887a30b2c1e887aa8eff20c4040438181020aa4392808f010218b40098a8706c236a41c0877f096e12f4098880d077a2f7a3bfca4b01010e060478a8706c20e04317ca6114490e06040862f0ff21fd44028ccf104a1dfc1c087f6950f0c0c17d82cb14f20f82540ca81107618dc40f4a818c5a18bc40c4a7f8e4a0202422c013108a04ca412c2cb0592209253ec57d08e9147637a851d0e291eae2b8835e8f4f020418182fb05961eac1f086290f4e29e62b8836294ef0e0440a4a758026087c7e3427184e23322539c30514d30a5c7e241dd85f600e20aacf191e4d053e0aa81dd029d292e31687fe86ef20342bb8376906318a43b6482587ee0dca284c831094a2092251c509094620e224ec499093a1efa2d3c58b0b5222c2101c2030b4d290e309876c93bb15bc2394845844604b2251c4a30f7d21061828303043e3fd416347258e4a20ec41c86290fd51fbe3fc88030c561ffa30cc6190c4618b44224619907e186441d47c18c461dca392c7250fe2189c3f747258c6618b442046958eda189c3b846859c1e35bc25a87e88b031a14525438f8e3234c21c1c2cb05921db41c783830e7a2eb43af45738026001c00887608a13127c25087c0843b04fc24a40eb8ece14143b94081963a02040758c0c823f0bec01d40eb9cb62fa2040cdcf05f61c4c08f82fb007600e40c38bf901d6020453987530eae15cc34d874f1baa09242f6877081d7047c53482fb0076061c5fc8a750e9600e4009800700221d14284875313ba1d5c0d587690e8e04e42c0874f04921dc4521876101d61cf46df821d19f5160674b8e7b1d661db439e87710b0208444ce86950e492776074823d13b914263a2811f14d20bec01d818717f2)) (q (ReplayFast.packedGroup 6 0xfe45a4444f87120fe457943eb8cee0faa112c225023d0fe65f283f581da2f7c5c683c3084a3bcc36386db176a00dc1f38bd887d71b2c6f543e786ba1b9201bc187014200da1ebc5cb1a550b4e2c2858705a50e261eb80ed1b9e3bcc36283e7099e0e221f3cdcf1de61b143318b4b1ba22bca1edca711bd50f5e0768dcf15f60f245ba83d194e227fa1e4c4cf15f601044cc86c516de3f740e5842d16ed0ef641b8cc505dd0e260208af2870706047df43818312175c7084007800e13ba1bdc0070791017e003805e86ef001c2d64365800e1562031c00700c5014e003805286bf001c6604349800e0fd2193c0070ea90c960038dc8861b001c63e4305800e16aa181c0071c190bee0038ca485df001c1864015800e0052166c5fd08890b2e6b684848593068c0fd80231cd10ace4e58c5a8563012473240ed81da2c22157c19d099a0c92156cdff1b790a4e0b1818508d237d40d8893919690a3e1ae82ce851b387c16740ed81da0c5c3898bc4851714a410d40ed97922b046e78b8b0516061c01b80a117662f345e98399064235dc33286c719e603b45e2819717ae058c44a428b95822e2c145828d03062f12146cdcf051a0a3c01d82ff178a058c5e385cb02fe22042f681b70c8a1cb2147cdcf17a50a366e78a8b1512312c62b8c410e260bfc143852b00821cb462d86c50bfa1e847ee428b97162f246e7828b051a061c01b80a117662f4c6f48bd4851b373c5e9826d189e05fc623818318ce0d8443f428b98b209b462b428784da132c0bf831b0e2e384c36386c503321e0c6bb86b109d213ac66582d71316116422e87070b821bc2136cdd11bde3b22130c39b0971091e20e8d4d1d9d087671d86c48397133c0e5421b9fae19ba10cc165036e039c4048d0713490856267804084170a6c3228e0e840f30a40e541ed899605fc274413f873e37ea076c52b1a59039609f84b119b5038e07180ed01d2039446941e198ea102463b41c78492091c42f4155842a04a47814153800e0a942d6414d90c2260c4b8413d800e356c4ca860a827722f425488c2827325c466d8860826f0e5c6ba41318636395471e40eb8956244206dca711d9d02060488bbc809f028472e401383521452006c21b038d001e0038081043a013c3ab8769001a18cc3b6856d0b4e0794746400d800e020410e87570f821da2003c007043a013c18282cd059618443268643051e003423c851101b6083409881bd0af204e43b4877301d60a3409b82af047604ec4bd85550b4616bc2fb87530e6a08fc38f87490516004a09dc1ed15323ac40b28d21025612fa09cc479059a125c2518155025211ca09bc69d0e621a8438f828f051a036c106800d009e001c30885930a6615742fb8505056504c6003804f0c861dcc06d800d0c2204c43a781370e6a1c7c4a78a04826f0a3c14680db041a003423c8007009e190c308876901d61d4c24f85f7140a276429a871b04a21bd43a4847d04da04f2098c28f01b618443a7823d0dda1a843468eb481b7001c027864d0ed90036003804f0c9a1db43b48131001a1d9c09b80db051e001c02786430c221dcc3a78747051a28142af872304a22994340874904da081c3a540db826e0a3c003804f0c8618441828153096214540d2874f0eca1d2412880da826f001c0278643051e16342bc82cd059606f42aa85af050e168c30882c9026e1c6c3988773052617dc39b874a826f013c2c68579059a0b2c0de85550ba20a3c10686110b261574473875c801b001c0278643001904c6003804f0c86125c006c00d0ecd00462d4856d1b29001e10e804f059a0b2c3ab81310b1215b413080810c823dc43b48773023a0a342aa897b0ba6168c2d78753055a1d3c10c8ce3002206dc003801383c21d92008c16502c63c9a003c2cb009e04c42b68261010216241668f71023a174c4bd86410ee608743ab87690aaa168c14685af0ea60ab43a78219002600440038761027617e439c865f0e6a19fc3a381b50416129c65082b1029a1d1409c81370b610ab611e86ed17da2fd434e851f1d3d0a1e14682870fbd09861308762851f08743ab428b8ab6126c2c94261843a1d5c31b8768843b0bec147803904c2013c1828303059a004c165800700220a2c3228651058a0af408e875d0ec21dcc3a087690aee04ec15685550b1a20dc4ab821c855b0c0c00885af0ba2022c58f428b809e047415685770b4e0a2a159c2cb06ed0ab6130875c851f013c13082cb0eba15dc1eb8364801b0b34164800d0919098602782cd00260b2c003801104c20204147858b0b520ab43b08769023a18c42aa856d0ed90ab6027828f19a21d7c2d4858b059a0b2c08e85550ada0dfc3b6428f84c20a2e040804f0ee61da430d8eaf0ed909860278013000e0044328864f071108760758a96827708741f283e702761d7a0f0c12b03c108761f58744801b0c14006800700220b244f486910a2107861668a7c82ab055441c8155105e126c41341558a12126424f882882a70b34164821c82770b2c164806106f504e60098007002204e2098c013000e004409841398eae1d84078873c82630e0c3b0404f82621dc409c817114ce125c02787690c220bec1978343097612f425a87650eda1d9c270852f0a621d2c38581a90e3e1d5c1068af082730bec16481391f523c9a09cc2c9059a04c415687670ed2) (q (ReplayFast.packedGroup 6 0x12e42f685f30e32031c29585c510ea224431c863b0376164414440c7825e0c6c5fc85cb05163cec43a814f018e19cc33d41e396de2dec2958e130436065c7d38bf0833709b416880ed063632740cb8cf30cce198c35a86c513160ccc1b48407040e039c7678b6e8333128c271812f04da0b4407680e7063628e451b8aa90952132c20e8ecf0d8e1b3436286bd1bc21b5c33186b1096a0e5454f8cf31bb2262c55980cd0332066c1b480510a56171420280c70be619d431c863b041a078a274c52b1565138e09780e706361ae457d83971cd504be0738b1904da0b4407682f7025e137e267883700c9113e18a844e8953039c254426d81ce2c6c26f849d04da128a26fc3f509be0bdc149812e89c310a45bb44df85ee039c19782d109be2904556818502c60f9a26fc2f7065e0b4423d818505da237c45244d78a5a34a225ec4291d1512e620283070a3112d621c8696822334bc09f80bb06d204446ec44b18cb237c2246c48d176912b625186b901ce2c52254c6b91555128e0738aee893b039c58c445f81ce2c721fac0e716350fae2958fec8713039c58b42f781ce2c2a097ca9d01cf039c09782d10712349c0734287874a35fa097c1831d060faa073c0e7025e117c1fa40e7825e039c5ca423588922282073c2d107ea039c0e480db0a5204bc621858714f600dc1438bee8393026c6c3412f87ea0c6c16881c90306361c6e7803b011e0bfc0738235013603b406d84251bd6125c36286b107f21cec0978c24846b07241fa818300760bfc6c3808f06360b440738037013603b406d84251bd6125c29486c70db61e0c22d82f7171e381c0978bf683930c6c1688235093a03b40e484250666039c36286630d622b4418c83f91f921cec566835f15a512761fa8d870136039a11ac3f505a2127411a81c8893b361c04d83ea89373cec5df4495872e102c6a58e6288b31c6404443f5971a0b4422c80db07ea03b4703899907d62f9418c848d97ce2f941af8be087eb0b4422c83f4846b3b0c36386a90a520c6c11a445988b20fac04d8db917c9116622c826d17cd11665ef83eb06361d4417f80411c4d0fae07383eb05a203841f4838887d7039c1688d2701d90abe23d82ae876b01247a041c5884a03b20e0c21d1d95039e16881c101da036c0738bbb172a02f43e783da81cf071416881c101b603b418d8deb0d8e1aa407383f9048f14a411ac45b076a0b3a073c183063637ac36286b10cc6109424b82d10cd61cec0738abf1b0e1c4c04782ff025d07165ef82d1038203b45da866b171907060e08b95038a1c4c17f8e6f03060704123826d17762fbc60a817f044e21e411a872c838b2f7c0e0c24703822afc1f58e6f176e361c0c18b8914de29ac536831b050e0a2c2468bbe8383091c1f5831b030607047378d8708b2058c19782d1038a3c640028d53025a15f450381b6838b0e6418d81c5091b058c2958e671be205bc15a8103150a34f222ccf3b1589071638b86c70db61aa40e28de087d72ed418d8f3b1cde2f621f3cd531e31091e123845f07cd091e1f38cd7178206345fa8fe5048d0f9e1ed8dcf1cde3f945fa8c31048f0e6404a824717350f6e6e78c12878701ec33243b58f06132c1da8d76851f116c147426385fa18140688404838b10741ae84de81cf2e7464a8bc281b7072407681c50712036c0738b1715de3b3c57786c50cc6376405d8cf3032e3f24358845502d60b5c23c8517092a098c0c081b084c71c6405c8e1b1629072e1538ddc83930e2406d80e7153907161c480db1626039e18d80ed07b610941f3818301ce361c0e5808f0e260bfc6f5812f82c61b1436786630cf233cc0cb81ad055203d4033872f000a005c00c8d53025a336c097851881cf0f6c07681c907ce2b3c0c184250786025c0bf8ecf0b96059436386c50d3213b4331845719e6039c0cb81c504c606ba1e1c3c307d611621e1c3c3157d0fae17f8a5d1de50f9e1ed831b01da2ad45cc81cb8e260bfc6c3808f02c6060c21281cb036e20dc15481450e5e019c1f580f4828b001400b814502590f6e0768b950e260bfc43141c98392335c60f41c99b6203b41ed81c9091a2b420e5c16b07cd07260e48c8506322664640835f039630e464480bd085a251a24cc3a909ae0bba1edcb991b622e6a0e4cdb11825036e1c480ed01b6072457783db1636109424d43db84da2dd20e4c0ed03922e641ed8425093630821edc26d190d072607681c907b6109424c849b94e2398224cc1c907b62b4c246c16b1de61b143318cf308bb065c1f3c18303610f6e0e4826d1829072618d8b95084a2e740e48e610d8e1b6c2128b89006e0f9c5c740db87120c6c076845d01b62dc45bf83db15fd036e7ed8b8316e6036c580445f99ae304a22ec45d01da335c6128ef30d8a198c6e88b9a88bb03b466b8c8b07a22ec21ebc18f1c950bde2e582f707ad11662298ac487130e2458541ff83fe07e406b8d24871311641c4407b8cda01ea22cc317171a03b42158947017a00e40518bb4889f133c6cb43f99b9e2e6a1c4c0ed07120fe4227845908ba123422f4495865e095c7678b290d8a198c358804119e60b5c183819708f239546e28516891b0f0c1978b2104ae3b3c5a286c5090b0eac23ec6630d62395467982d7089a065c23c8e0888bf113c22c838907f209b45a5445d87120fe45a144598712) (ReplayFast.packedGroup 6 0x101428785fd058e06ca0f7c34b030a3cac27c41e38a220b6420241cb919e23ac1c688f081ab0d2c0c284f9010a047467780d71e0e07ec09a81cb02c60bd2064c34b030a13e405a8b1f01b203240b08f07017f21242768bf1146a081c05f8ba0819302d458f8135046215e465e87a106f902161a58185095101e62678837023a0d2c0c2811700f20d7c04288e5019211b427880d50266070c11886a30c02077e0e98b1c81ab03341d58035106e021c7c0871908be1cac1178107019714140db40c9899e20dc0ef85070191021603c83ab06be133c41b811d069602e406a846d09e2105430085b9019604cc04282310d461cac32a844c81970d2c08e80b901aa13bc1a580790196133c41b80b90756047406a84150c0227a404380d3040200d4282835f09e228340c281b719b2087c276885b10be21743138bf881ab061415685010265015e275805703de26e412289c48197068406a81e280f304741a580790196141c12e452f971e14744c34507830a079c25c8f07025213e212ec4cf106e13bc064c18509f237fc68380c9036d032e03c84cf106e04741a581170266077c2368da101960d2c08e807903be04cc01a84cf106e0974282c161003a0bea12ec4cf006a0d2c08b811d106e01e40ef846d1b42001c099850709be06142978df1036e041c17a841304b9108e282842316dd09764de899f04ba27ba297cbf11be206dc5fc85e9020e105c17a89eb13de189c4f6451d8d8a14263318e4083bf04cc2678837030a13e46ff81350192032e0d080cb03bd03267f086c1019104ce2678837030a003c023804b025a04cc73281611fc23edc301450780f20d2c2678837023a061408b82ad08da368420a8e6d01161c6411789e90a863f8477a4505882e102c5bb44238846307203cc34b017201e42778501830a13e41568f0702c2369a277c18508da04a435181b6855b0ab427c40798172283403c84ed8696061442584a9109a0974122885f0d82213a25cc1a1097113ae15489cf00ad13a620c8adc894b0bd4242c87d110e097412288ab0d82223203cc035069606145f884a5154a006c0b180b900f208c427183c5042e369c24244e3817228341bec361088a24cc49e838d11a501e61a58163006a133c41b811d030a045c7348135025a11b40078da11c86022c043841501ba0a7c2a585431df601e402a837c8973377414d81ae896b283405c84ad85ea214a254c1a11bba0a6c0d944a58832102c62541cb899e20dc25181a10395128e77d849d803a0b7a242c3251e0e13e2159cced05650a361ae828c88fb25a44b6825112d5117e38c8ea30465116604b8ac088070344302840286fb11141be43f583f60dd409143f1884a2b7a1f0c2a71c1d0f466d08cc6879321dc43c823d10f50f062aa836d077b0bd416f439d96ce16445b64399817a030c5de4389817a030c617437987e2065c2f98ddc86d3037467a434b9b9e2c2a18dc38d115901fe04a807e85ef336c28b414582c605147d7428783860a1a168c2bb1fa204a416842d383420ad40d942d1831e133c1eb85e114560a0c13d85fb1dfd01fe1cc835d083a01fc1e042cb87321b9a15fcf011e490a4602f8200851735b40248014850f0c5404f828685130afc221426d831e3c1210dc171197635ac6b78fc100d201ac6558fb70595077e0ef808c83c70eac0f18ddc842b32ac6b5407f80fe1b62106c0951649076e18a81db0afe178c1f0420781863402101c06306f107b624c83bc83c702e422c41df8e3237720ddc0511b9e2c420cdcefd0a9e0ec429f84728333190c707413194563bf4073860a822723f447c84a511fd0446438886d094a21ca073c1f519b61fa206dc2030805031e3518e6680a3031c25183d100a1031e1fa84ad0226128c06d8111093a031c295845e818f0bdc08984a301b6044424e839f07ca031c028831b066a384c09886c70d8a065c20386630d62376464a898b05ae02ec1b48479097217cc1c481650082131435e831b066a1b1435882d30d9a1b5c36386a9018e140c06d83b300a20bdc073845f03320aa41558d17161906661a5863b0c7a170c2de839d03be0dfc16740c78946014407380c713322c52063c32f01ce044c24b84a301b6044406382d11e89053e22d81ec825f184422541138946133c431805081b7044c168805101c2036c0738e071635044e25182d100a2038406d80e7065e044c4cc812f16e62dbc76187cf0d8a02f42428b26825f014425180e713322c5402880e109460c6c6f586c50d620b5c23c898b06d2198c67981970cd6039c089832f1c1211f422683ab0d26132c59641138226014407383c88227014418d8deb0d8a085425140c78a5214b45c24051825e047417b826d05a203b4073831b00a2031c0a7816315de044c0cc839f086604c42958b1c83332dec2658f8d0a561b1c7098783032e3e9c6a48bf08227044421f8c9d14be35bc0cf8cab1a7a044c68c809f1035053e07382d101da01440638aab0866039c1368051018e04bc5558a9b073e04442748130818f1ae4251405189c604bc17b82d101da039c18d84a30332058c0cd805116ee132c7c6852b0d8e384c3c181971f4e35245a840518636039c17b82d101da09b409784a30332058c271819b03c61364767841d0d9a1b1436b86630d6233cc6ec898b05ae065c05d829100a20da42c384791f4e))))) (q (q (q (ReplayFast.packedGroup 6 0x18042aa81c306da14144fe850f036103e641b89e91fa61caa04ec34b0026003408e809d11f602c4256405b8696047404282fd0602133c41b818f036e032c0908fe100b6018c1ff409d85fa133c41b818f022e027427c8f150bca175c2aa836d02460ffc2018726813b133c41b818f022e11b427880f9013a3b5c11681c281f30bf441b80f913d21cac1fe811313523bea07cc2bb0c0a180415082390aaa04a413f836d01f20ffa02ec8fb10b1004e02e834b001a063c0098d89022e133c6ce89850576047441b846d04ea077422482791b7623ec42d8ab310ba18c442c405d869600340c780131b12110c1a58cd700b906f60de8281180906f621689cb082e315202ec34b002600340c78d8900ba2aca065c4cf106e04741a5818f010a032a02ec34b023a133c41b80131b3a00341c08e6500ba18d46638357031e362419e8985049e30140de8281881a300a0dec1bd0c49093e21186350c4a383c25c82fb162e0b6c399405d8696004c6ce846d001a063c6c4859880270d2c006818f0026178402e81bd8952383a074c71119a604d202ec4cf002614544f48837001a13c42eb85e50696045c78a81a1023a0074074820080270bf4180834b001a063c267883709f2004c0de81cd024a093c1328a69003a0054140883714d2007415e890f0a960ef402e83748503133c41b89e90b720ac4100424f869600340c784f90026049409481cd037a133c41b8301064a345a009c34b001a063c27c84cf106e0c64180811d049e0df404285051fc204cc02480b11cca0a0414185b500250df61a5824f02c200340c784f902420474267883706020a8428a832585ea0b7a150c2bb04f60a842da82be85bf06847db801d00c60b7a166c6310c42232a15fc2bb057d093e17a834b001a063c79b84b9023a13e423684cf106e0c6408b8eed036e111415c82bd049e104c13380b511f624aa133c0b104ce3e02006c34b19ae00320f7c1ef139908f64c98989047a263a159c2b3181901ce1b08072855b196c1668654854f006c10680351af209e2142c613143909e601a83d0827704ec13c86330c46232a13cc8c30c3e231a0ebc1d303ae2fe212fc8c5118618a444b425d8c521392104c2090791095645382791145093e3bd84a2843f087c12f89b1049e2702125c7191d4628ba121c9b70486287c31989d4848718b4315862713a5090630a862b13ad087e498891d0492244a0dcc3a91ea903565fc80d5037108362c78f1a84130824122898c8413220c128888a8277225c44c861b11390446088813b0956129c45f41ef84a208fc4d941d7910a222412182551105071e32d85fb1b3103f607e8bec837321340e3884e8367044c30281e282270a9c151851481ab03545bb410d85ea2182006c00d162103e607c81b681fb08345b140c9859e2d8c5b28d8f166502d66d0808680f3058c7cb400d80f202dc05a834b001a068415a85071bba1c64064400d80f223041a5800d016a137c07e81290462290417a88f481fb01e41a58a2f021a2304006846d016a137c2678837023a032416282c10bd200740f780fc8193043403c88c10696003423680b509be133c41b811d030a09045a9811302c203242cd81b282270d2c2678837023a06140d78197171e14742978321080e0cd42968bf9098206e46c085cf06da3992086c07911820d2c006846d016a137c0c2811302521a8c65e81d7035e206c0cb810d080e0bd4297891d120e08fc49141c19d3a1e8a089c34b016a01e40c288c10226068415a8ddd0e320702089c079016a0034460834b08da137c2678837023a0614517811304120b042f4801d01fa04847f081a91bba383c74a821e81fb061407e84f119fa0c14117c00b025903f607e824b121a240448140fd97f22d4c29683b90362252c28780fc841323040e0c24117e22e3c5f781c1176d044e03c834b145e02d426f84cf106e04740c28117058a09045f8822f041205847f0801d022508260c28208845f02d4162800d0696137c2678837023a061474a820902c204847f0801d043f018c1de4209835e065c297840b17dd003603c80b70696061427c800d0af21a8c6e18f06801b003403c834b030a13e451880b509be133c41b811d1c3204d40b088c101921fcc0d982b503df3f841b883bc836709045fc82f503dd032626786e908720b147c38fe0801b01e41a5818509f228c405a80e1016e230406481b3050a068415a8ddd048217fc0088bf9001a14b45a9400d9216252c48b8943124e082400640c9918202dc1188f0702c2032458b41ef925a248c319892e836701e446080b70696061427c8a31016a137c2678837023a045c70c81351fc2044c7078515035209044288bf8822704742ec85cf01d315541b783bc81ab025459740c9822603242558f688193252c2538944816b01e408e834b030a045c2678b1f016a021451780c908da03540d9801b02c60d840f78db3025a33bc11883c50d4600ac0d780e903da0c9417e8fff1ea6078a0f7c4cf106e003c00581ed05fa13c47aa8f5a836701e405a8b1f095903561a580c900f202140c280d504620f143d084e281d31dd43d287a30f0e1e2c3cb84ab01d22cda06aca2f016a2c7c3d08361088a24cc484891506ba2fba05fc0d9016a2c7c1a584ef017d03260428079099e20dc08e834b030a37fc06480d503de05847f083710356) (ReplayFast.packedGroup 6 0x3427c8e1100b2017c38c84cf106e009c0328163063240040dd81af0a1e2d3c02b8231141a02e41dc8bfc80bf0d2c00684cf106e009c032816309f200247088059063240040dd88950a1e03ec32383b705da25bc3d081e0804f0d2c00684cf106e13e40048e1100b217ec73280e706320c0479190010376009c039871900be06dc324807985e21c745ad405f869604847f0805f1e6202fa039c4cf106e384418c830109f2115c791834b200200240dd82bd036e04847f0812900c601241418359011e0d6c03940278696002400684f91c22016403c871903760c645ad82c505e2009c5a78e99002501e60dd8009099e0d2c0068e1106322d6c16282f109f2016407382d10542345c0cf8e990271008e0fd81e902b239a40118d3c80e703245ac88d916ad01662678a2a804f09ec02b8b4e801b00241a581bb099e06144c284f906320c5441b846508da28ac678805902c6019422480ff001a009c02e8513028612440a4812d03f60bb4011802a80bb0d2c0c280090289009e1218b60801b1c442f4800d004d01661a581850012133c27c8a2b01ce182c2a58985062a0bc42218ccd11ce104c1b989df13da0dfc4f24055890a2d3a013c27b169d004e02b89c9025225cc0d781470271003638885e900ad00261a584d9001200340df848313e216a426787e9106e11a408b8013035617f40ad84bf1b5215b46e387cd0aa9004e26784830fd227c441b84691a3a045c70781990bde191471881c702d2056c1b789fc801b00244d0834a8013004c012800d004e0c9c009834b00b2177c75085e7149e28c42ea85e300120e7c00d820d022e15541b68dcb079e0ffc02e8cef0d36015202ec4cf004e004c00d820d001a01642ea85e30696045c2aa836d073e0c9c0048dcb079e044c1ff81231956033c0144059801a0c544c2834a80ab18d4783874d17f100b67878db2804f004c00d820d0696003418a8117099e06146e7864b02c6400c0328985004e02148008d611c1e112c5d2800b06ce36cc005812d042e1d0c59d4027862a133c0c2864b1b3a20dc534900108da0b1c0b0802680270d2c009800d062a3672013c11703ca084c1d1822f1ff5004e1a5846d001a045c0098027023a0e8a013c2f5001a1d647fd4013899e20da006c34b001a004c00d820d005a04cc013805502c6063c26781351b4e341c13283611e1606e46e5899680ab0d2c1eb844d031e3ca400d820d022e0154302807300b215541b68e8080b3063c0e885e504f60a7c200405586960f5c226805502ce063c79489390036083408b820109f217942eb8555074e098a02ac34b031e3ca400d811704da04d40e8802900de342c1b880db0105009e1a5800d005a0f5c09980ff0892004c03c805503ee017445a80cb004e0e1c1ba834f00b1032e1a5800d005a0f5c09980ff0469017602a81e703ee04cc009801b1e9501561a5801302c60d2c006802d07ae04cc07f84490026063c79489390036083408b826d026a369c10081d11daa00a402a84f904ee02d402e4079869600340c7802d07ae0272039c4cf0bae08ac0dc4059916a0c6c423402d8026006c106834b001a063c08b846d005a3624153813300f233342268163031e133c7de80cb1c86002c019812d11f60164137807280f30d2c009816300f103fe0de82b281d7081c5d18ba680f30d2c006818f005a3624009841308da01e42f481330892045c1538dcf07022614487827506c223ec47b893b1176250449e861b01d501e600981c302c60d2a02cc18f1b12133c7de80cb1c8618d458e402d869611b4009801b001a0c0417e84f118fe016403c802d089a093c2cf80fb857a0ab2016c46d003608340c78117099e00b4534825f020200ac01481e305f63d0430082b0805b006c106802d02520bec13d8283020a03ec01581e303660ed4672402d803608340168029036603fc65581e307ee048a03cc01300b20d2c26f807905fa058c108426386e201245264211803600a4037808386e2391a03cc34b001a004c02c84df003613c418c846d031e045c0b381cd1aaa0a0c13d83611df202c43958e4f19c90166006808300b20a24222405986960034009824f01060af4209813308da167c00d8c7f06320bf4180820d022e0d8403c821100a601bc007805904ce021c47d893680f30d2c03c801284bf01a40118e691955093e04182b9001908e650c82851435020e1a5800d0026006c27883190602063c09981c302520bec13d8283010602c20e1c34b001a063c0db41338696137c00941138226181420240f984be03e43168633119103e644c86271135032e1d38868813b1c4466a813480b7073409282908027004c006834b022e133c08e8837013a0d2c009811d01f2016c2678837001a063c08b80cb07ae13e478a85e50bae15541b6844d04c60bd424e40cb86020d2c009811d01f2016c00684f10386032c15e844c819704741a5818f036e032c0948283026602c20e1c11d0696063c17a81c31bba06c409482a083870aec2678837031e06dc4d4812105bd03e6267883700660c646638499144e367202dc00d0026133c41b811d0696045c02d809d87023674732846d06da07b400083bc80b70d2c0068013023a02142678837031e045c02d84f91e2a17942eb801d0781016e1a5800d002604740428301099e20dc0c7811708da016c15c809d01f2)) (q (ReplayFast.packedGroup 6 0x2d42f3802d17f206140048085170201940aa820880cb06147338009035e0bd4032402d8026061406d81dd01ca018c0168b6705ea0952016c18500c600b2072c01301b6077415a80830bce0614004809d005a2fb407281d5094903965b382f50e39027615a8163013a07f40d8402d801200b47b740db802606140048d0d010a04ea06ac2f50df9033e0d78fd51dd502d62f385d514620354360406382c6018c1f340a9826a15e4775409d856a0b0406d408381062c72044ce671539020e00980890012077468680828113004c0048d0d030a021402b4087810e02241348f36810b205c7ec87f280af104c2218624805b14b42928b7e802726840168013015236ea009c0090026061427c846d0bd2015c1768e7300e602d202bc185002613e423282b505823a54004805705ea018e15a801b0e5e083412f4057936a007403180ce802700b418a809d0012061473384f90aa213f4236805705e202145fc859901ca004c5c040e589a608cc2db80d583f20a1a042c05903a5015e0168315030a13f427c80090aa23c8c733809d00b2074c5fc82f500ae06bc0328b8080af3b740aa82dd0e1e015c6c9809f0b6d00b666b8009010a3d7c016818509f211b42f480d481b7058c06540d581062db40288b608107110c041408599ae021205acb5b00a22d9a016ccd7030a036c00d80850b420834221816309f211b423280091ebe02740168029001e04940818d9f04be02d414a80e501a9036e0c280db05ea26d2072c25301fa130c38184170a5a08e206dc4f908ca021400480db1d2a0ad403140db89f21194004808505820ad400e82f5019f0b8470e81b0810b061404240c9806a02da042c4f908da02740048e67010a334c0aa8ab303a6183c02b83ed0886090a042ce6709f211b42328009035e3a9470e808503ce166c0e9810d1701021600484f9035e3a94733846d019e021204ec0c9031e13e40048e73150611b415d8e6705e2027430680db19a6021206dc60d0576036c0e988611701036e15d8d17019f3df42cd40c9950603244da820d00360bd2065c25f1a79032606484d3031e13e42368db70616119400482bb1cce027403182bf1a2e073470e81a3003a0b8c1aa8d0e8193063c27e830109f211b423280090576399c04e860d00c6345c2cc82f51c3a074c4308c22813b0aec27c81e70b3602740d78e9b0542021204ec1e703ee0aec675808583a62aca031c12102c2326c7f0806313f9020e04182cd118618744634083917222d430d88b280f316dc1254065892e053202ec5291c250166666809c80ab18b4120400d92a20032015c503135900261a5800d037600246d88b0e804f36a43be8169026900366e7834b030a13640df800d005617642f080270c8a0b0c02a8ddd03523baa02ac02b004e136400481bf001a191402c40278056133c1a58185004e13640dd8009037e00342ec85e100ba17f428881431d520bc45ad805511ba095202ec02b0696061401384d9037600240df800d0bc2177c02e81631d52050c4f880110191017601381bb00120bc45ad8255099e13640dd8009037e003401585e10696173c22f81850bbe193443e888d1126228411f8bf117da102c6384055826a08c44b84027869613640dd8009037e00340c2802b0bc201540b181af0342067c3608b4f16b60bb466d81390462009a02ac02b0012020c0728f75069604a417884d9037606fc00681850bc20152015c34b19ae00ac26c8009037e00341a584cf030a29a441b806502c6137c02e82710a26050c096406580ca13640dd8009037e003401581dd06960bc45ad8255099e119423684f103da20043fe8d05093e1ef407287fa80cb00ac26c81bf001a0d2c267818500f2058c26f8065026a29a413840658696058c0c2802b09b206ec00481bf001a01947078271025a050c28b8a5300b901e61a58185005613640dd8009037e003426782f116b601e40428a6903523e3a03cc02b09b200240df800d00ca383c03c80e50352145a03cc00909b206ec0df800d0056077403c402b8696335c01540bf8a7a15242f5402b805606ec004834b030a02fc0b18ea9026a050c38880c98f362d6a05fc009069600ac0c282f103762d6c04284d9037e003440b8254810b04d43888970810737cc1a5402b89b206ec00481bf001a0d2c279802b02c606bc0cf82ed02c6373c042402b869600ac00484d9037606fc006881719ae2d6c178800901ca01ce45388a9093e2292015c1bb00120d2c66b82f109b206fc00684f3017d009e11e847d03de12844e38245137d0036004834b099e003401385fd1456020a013c34b130a0d2c041834b0602003400480590c0a162c06486011cca009c03984f508ca133c02e851302860524096836505da00aa064c34b130a0d2c004807301920c642d081bb00f1032626781850352055c6d584f880e70034004834b099e01cc2fe8d570cae195451589e90a2210c474c819107ae124429e82ed11c2237480284b480e70d2c041800905da01ca05fc1af033e0216666813916b501ce03980090376088c07c8c0080e70d2c0398083830a13e2039c34b030a33347088319001206ec5ad81af033e04e2006c34b030a0032032c1f505360a5c17b405f86120d62013c16702420a2c7a0400d8696003426788370012009c0b1805f00ca0b0c02e8513028636ca032c34b0012) (q (ReplayFast.packedGroup 6 0x1ae02a80ed01f2375418b8039011e01ac0288baf186a0c8403d822718e501ae02881391751015600f8433004a01fc00d820d019a268c05180550576346c055806900d632ac087815d1f6e122c091814b06da0fec08c81510a31028e00d802502c63c3c6498f7a80ab033400f807f02da10cc693847101462d1c02a8195134e10a458e40cd803e01fc00d820d004a10cc69380cd05d205c47d08e75090e085415a80d1021e34c405582a513f5033600f812502c63de42198d27161a05fc0a180cd071e04ba0a1cb1716362bbc58384c71ed6089c0ce86fb0d0605e208ac1151d520f1473440cb82c60094733816f019504fe0fb883c824b349c585411789962522051c195014502b620e84e081470b142fe8439096101fe0288d27161d01560bf8b3c809f0674285401f80fe007c7118a9c803f2b2c0278ab50642028c00f805506661b1426589491599028605086c6803f2ad4190841d06661b1c00f811681431aa4123401f956a028c02880ad00fe2a740c3807700662b043358ac3157e0284229801f158d045e354804f051e2b3a056cad300fe2a7405680a102a9015602a83f115d902b654e807f1c46013c0ad8aca809f2b44197800915a62a7402780ad00fd013e0518a9d00fe2b04215831f0666013c5658abf08aa2ad2032c32f00c9028e03f8a9d031a2b0a03fc117153a01fc18b80a31c0a2b0a048cde3199501fe03f8143024a2b1455f8ac1012205841978009157a2aec18e839b1e5d04960a1811d00fe045c0928ac500660c5c18184c5065e0024028813f17662b5455b8ad701ae0c840bf8ad907d614ac0a2413f827e2b020a3c22700f504fe0488ab5044e0c8403dc0bd00f619946f640d7873e07fc218813f1a5e17f41b8836d01ae176c0a341619dc60874566414380fe2afc0a18adb15722b8c05e8a551dc5050e5608091044e2ad405e816915a50496092807f154a0cbc0048a9f15422abc0a18a9a824b01fc5528a9f15422ac454d8091044e02f40b44117959601fc0c88ac1022e2b14092816115690646569807f15820c7c6f58ab502d71b140ce850882c30c842e5816082d30f0c5284167864205861ae8a5a820313340ce810082ab361c561407f80fe349c54e407f958a2a7403f81c9158501fe0aa8acb00fe2ad41908f3b157d056e6f48abe80ff01fc56b4159872e102c2e5835d07c6009c6fc84db0db905566e78a9c829b068c0fb807103b1051e14c8656828b171c70a41439dc616043634139833a147c7094135961a3cd458e413380a22d72097c0cd1e59004e0098523170d004e1978013170104a61fb8518824b0cbc0048ad0822f116456241139faa0dda02dce031e2e2e02025c93f1c36012c79b8da7045a3fc200fc2ff02ca120c2318d1f106e007c3f4851105c606ac300836d1f6e073c2aa401f8756000c002801f1aa624fc045812d053e016a086c05116ad04066b986d1147503fe0288bfa81fb175c27e40fb999e36a466a8ccd132103e60288b3e81d701445ed40e986420c7457e40e586ba0be206ec05116bd036e6c6873a819f116c06740d59ace1b643318dc0819f132c10740b58a520ce2054c5cb092902760288af6805f05ac017402183e607c4010830c810b04dc26e808386461ca409b8daf0a8d01ce1a983550115018e0288bea80af01445874055881613a2016c36b11c6285c1c68a02804f0e5c20485cb077d004e6e78b1500e6018c20d802d00261844004802717da0aac02b8c0b0bea0c54004818b0aa22fb402a83a50146381468a81db0be2037467a89291336096c4dd405597da00246a880eb01b2020c02a4057805a018c0398013025e015a041c3150aa2256447983d509fa259c2db824d12b5015e02b81851681015607580d900aa3d7c4ae40578012009c5f68c0b0bea0aac18a841b0c2215444eb808515f1015607580d912c1009e30880090836015c2fa844b062a18440c485510bce3c8c78e802707b2288c2bd862700aa3fcc510407380c600b400986110892020c039408581860da44b040838316184400483190aa2106c7f48056804f18440138a1d055234347528243140206ba039c063005a0024039805708360ca42668b6315f20e5c06185cc80e717d45b5406380262f2c016c01300c61844225802c80cb002458d40639b9e00242928b1a805b105c4594027943a3d7c4e840138c2204740098bdd004e0c643088009031615446dc8925023a004c5ec8be1082e2f9c29285f5143a26ac08389db005a096451940578012302a013c611023a004c5a080270c220474009800900ad00b64d581b7005a276a02bc057168a2d2c2928eba80af18447af86071a1a3a94688853b01f2334c0da402d84a224644e140278c220474551801399ae004c004802d1d0a009c683818508d2179c0b28f77019d009e009802d030a059474280091a0e06bc7ea8f070026061401684691d0a341c02b81651b4e37dc7bb8dff0bae018c5b08027097e1fb424082d9149a1552031c05116d9015e016818508d200240098d0d004e015a016c1850026002404183150bce178c016806501d213ec26880850582018c5c080a919360bd40394085830a0c5427d84d10bc603a42f380091cce2e040678c9b01a901960098083005a179c0c2800900ca077404e8b8105ea021476e8072810b0b040c2886108ee36ca032c0130106) (ReplayFast.packedGroup 6 0x2f1201cc00f1805008e01181a2805f003c5e5401f9622003e00780391b9e2bba009c5910bea232a007c03900a6335c01c8065001e004c01c8053030a11a46ff89a10b76007c0b18da71d5637dc74287791b9e038426c81bf065e002468381af027e3f5408982a3053a01bc046802f11f6059c08640138072373c58b816b1c15003e029803919ae003c190832f0012007c149801301da015c59b801b06ba0cdc39780630d92019c59d86d31e11004e01c8cd7003e0cbc0048293030a058c1d98df1015a3fac02d86c70d921aa436982cf162e2c7422b8f091aa6019c397400f80d6007c028801b0072014c0c28dcf02c60c84197800905261cbc02c806716260c540078b3b00ae2cdc26b84bd0852164436686c908961dac43987090da60e7c69d82ef098a013a007c01f0036014c397801300d20834007406b803e014400d806280a300e40298185003e373c0b18051065e03b45ab8df10ef201645b08b5b05da39c2009c03900a6335c00f801b00c63e84197800900262c740808b14801f007c3978039030a058c26c81bf1e1e1f8c6d98115001e002c65582b501a206b40a98f6c80c7007c029872f007206140b1832f001206c40db82b70591015e197803900122ce42918b3680a70d2c01cc0391736007c03b803900a2014c7d08bfe80a7018c02b803900a6304c3358b19006e2f02029c05700fe3b1c36786790d921b4c36386a900722fd404b8425003e014c00d8063064201dc0b1806b03061cbc1b080671fca21ac43f80f507260b3c12e8a5a80ff00e40318c1280a701dc02b80e1003e0cbc01c813305da014a031c07700720fa458c405780ee00e40358bd303921c4c18b8d87011e00e47f2805700c60fe45e088431835015e00f807b00ad01de01c8be480d700e458c406380720f6a02ec5ff02b900e601c806b010a0174389831700c601fa02ec039003e02146c3818300d639bc03b805d1b09018e389831700c502160358051003e15345ed4039807202844cc8aee80732c2401c806b003e2c540b880e9010e2c2c0428afb1ef2056457a4085803e3e840b8809d162605640428f79169d02761f18a1516ad021e00f803900d62c545858fa1013a01ac58580870a56147c00f8fa1161e007c0128171018a291c58d8b1d160e35bc7d682c5087e027c0cf8f88810f007c7d08a15161d01ae01c80a5015202d406380cd1732021c5e88bf300d610643898317065e030c43240cd810e1c4c18b80cc810f1c4c18b8087190103365e88c1101aa2e62063cbe3016b02a406380cd0e260c5c0438bcd016a2e52066c713062e021c60740c781522f845e280b5171902a66938e6f018e0c740548be303922fcc24d8c108153031c7378d270a5203346c381c9011e02a41f18bee815314a418e80a91e9e2eea066c0c71a4e14a41f18bde818f306400f8e6f065e2f846c3818300960bb400f81630a522fc400d872f0206053c0bf81ad0df6065c7c940a5803e009405240bb96f20a3c5b740a5814a00e458a8b17161202d457740a5803e2c2c0b1832f014a147c2948b7f14c635bc46d80a305d9029658b80a1003e2c2c0b18f79007203a420883310d8e1e0c0a78b0c814300e458a4091859e0d745a1406b806e036202ec1031ccd012e0c184fe807300e4025805d003e01ac048807b00c7007c7d081c5065e0d8405080631eb2113479c40a1803e3e840e280ed1b0e023c0c1823b0b96059c03a83c702fe115c10c409180d6015c043cd87011e021c2128091014a00dc0508b99171201d479980ab8dbe0a3a050c3210cd63b1c0508bbe814b2fcc5c78fb9051d024621285cb02ce2e6422d83c6810f361c0478c67010e2f1c5e88b8b006e14a420e832105962eca043c5cb17a2116c20e83c680d701ac03fc01f1f4203fa03dc7130306361c0b180331cde072403b872f00520414691407782c600146a9812d08d6031a035c01f1b0e023c197805700a60bb400d872f00ce01ac5e68077006e2fba03bcb951dc61b3c33c80f3177501ae02b8bcd172a3b8c3638783182214a40a740538306058c0198a0f006209f4029405d803e01742a680ea80bb00e45ef84711f320d841ae88ae80530bf45098025005201a4082810301ee06b439583ff1ffe054a02bc01f0e26060c6c38163004a0cbc73784ff05da006c106872f1426041408180f7022a3dec0d682a50e5501561478b5a8097014400f804b16163e84587404b80723fac58b852908b60b3c35586c91db60cec19085dc807f14e42a284751bed00e6035805500ee007c01f8033062e388c6ea871300721264181803b011e08dc262817d178a2e34190804b02da035c2388f99111e015c4f0852b1cae0faa02bc5290121012e0288beb00a20c840a38c2a807f2bbc035801f00ae05b458b832100aa2c2c035801f00ae006c584820d02c601dc1cf852908b6017419a81970d8e1b143c186a90cc60b3c6f6803f06b602ec697813503022c1c0528fb1010e012c43783dd1c6e1144094406b80d6388c58d806b1616007c02a805700fe00bc52c837100f501fe58b8aef033a017203dc06f0302058c0f481e705722342035c01f073e01ac03d80331baa0c5c2a6803b0e260bbc238817d0b6e01fc6198f99111e089c5ec407f87de04e4482407b963601ac00f8b0b1f422c5c22d8b0d02fe0fba035c06b07d20374028813915ed)))) (q (q (ReplayFast.packedGroup 6 0xc40028025005b34d40164025800a00c401d8e5b1baa03645618d691baa396c48d8053004a2f0460d86a517fd00961c48be3004a2fa201dc031000a00b61f4806e804b164422d852712ca33344b14005803e00c41878a9d1a6a394c0028b15161e00ec583400580622a7469a80ff061e394c58b8345080e35a401a83a505de13540028067162a2c3c58e832b06d616440124005962e2c2c0b180fb0e5e00140a482030f36284458c8b15161e2c74293802c80770e6c3754031806200de02b8b128063018c0238031019a396c5f24031884200c41ae8093006e035414786ad0d0e1b940534037884200c40b8835d084200dc075806f08ba00ea018c35d1cb60c4c4f98e2912363e641a2808f059e0f1c3568f0d0061011e015801f008e018c58a840f161e05b4028404796320f941b0835d0842011c05c89f5126610d401885ed1269011e0498b07023a018c1d58b0b02c626a40c081b1148e3edc02380d304d5018e54e805b1cb62b0a030c5fd086a34cc395834705fa0bfc4f48d8105ce1444030863e80b30d2428840318b96171402c402b80262c6a012c2d50d6e1b541c8402384ae2faa00cc18901f9005e1d683af1cca37fa009c013003200c472d8a9c802700c400c8cb102c6396c015835d023a004c281801700c6061446f81b703620a5c0358f11004a03ec08782cf0d4e1ac439d8a53004501ae14b8fd500d5005e6588163002d018e00c80311962396c0814031803e018c018809300f6029e0758037806e02b203dcdcf08420d74066819d0075018e00f801907d200e201dc6e502fe05dc37040198026140c01d806f1616006456140598cba2fe201dc06f161600ec5618013044227cc6e78ca91c5205f4047806308422f6402c8be480c7004c4be8bd106ba004c16786af0d4e1c043588ec50e76314201dc06f161600ec56580130442373c08640599f322602018c013005d005e1758cb9002e3b8200cc05305d600c2009c01900b2140c03183110176396c0c280a700f6291400940bb86960062031c0630766006402c850306ba373c58580c701ba06142048163052637c407b80fb08860d8450540a786220f4a031c0e100c501ee0c281631cce3de40d882c1056a01ae0b18185027e36ca02ac471076604e200cc0e10032018c1ae806b062601641968e290ea2029c0478055183613346a740699af61b64358872917fd0156714808f06ba0cb42638d4f17e23d5c06840199632006426380e11616018c1ae805502ca3de4034840912a6172c552406980b22c5202ac0e100c60ecc00c84c7161601ac02c832d0a0601a41cb8b790176116c28d86af0e023e742738b7b0b9601ec5f84019898e0384585806b00b20cb42818cb10032018c1d980d7072e373435f86a70d6a1ca402a40d796b22de406d80ba813f061c01e407b8302110404f401982c632c47bf82eb19723bbc6a080191f8e047a035c0e100d6018c02c8e6f01d601ec6c381c9011e003c06680d1865a131c2e580e480f701ac73780eb01c2018c02c80d106ba131c2e580870812254a035c0e116160164063806301d20e5c204835d098e3e8c4a986a70b8a172c14780d701d63d64035405980b2351c03d41398bda04e209fc141034501ee02d8059027e396c014c18d00661c4c0e4804b00f6060c6c3816305da006c1068028827f01646a3806e82733e643e84137860e0cf203ec07d070104d603e8984826701f4708412f80fa3672094c7cb0011049619f8008823301f41af41159d9a0022089ccad0011043e22b879a82030c8c09b405980b22a7204fcfab0706055c087406986ba083c22d8aac80b30164080801e80b30474585850300d2016400f4069805601a4773810280d30ecc281806905da027c03588db06ba11ec0fa849306c2278a087cfd5029904366098bfb02f63042080c2e71f2103e61d9806280fb0c44004403b80c600ac6ea803b0202016c07c8d351c462afc5628ac700fa2b32080c03b123601ba01dc3e91b9e2b0c18b803b02fa01bc0298be317ca3cf45ed405982ca32c477782eb19723b841a38019086a047c7e385951da100ae5898063003e00ac585401395562ab4281855100b2004c559402b80562a72022c0c3020100ae2818163196203fc0868185085e06dc0d888df1ad216847af8197004a00ac57b8afd145a2c12012c18502c606c40db8297004a298c011402b8f3600ac5ac801316c100ae196873b0d7619a402280c316f614842c8802a821b03fc6588163021a2bfc5808af71e7a1c140be8cb3083d043607f8cb102072c5c58782af0a362c62080c0bd165103fe1758fc280af015c01c40f985ca3892027cb09009e00ba018c171197200c400bc019002e0892007c00f186d03de007839c81eb003c63040f3801e28f2076c00f152903ae0078bec81d3003c5b440dd801e2a9a06bc00f16d903560078c0681a3003c63440cd801e3022063c00f16c903160078ae8816b003c60540ad801e2ee2054c00f185902960078aea8143003c572409f801e2d5204ec00f15cd02360078a3e810f003c6324085801e2b8203fc00f187d01de0078c6280df003c5ee406b801e2d9a034c00f14ad01960078b9280c701940318057162501960318065009e2c22032cd3700c700e40178d27003d016e0078ac880af396c5ef40538626394a028c2e7196232b4247404f9cb6) (ReplayFast.packedGroup 6 0x152014c0170052000a018ce2900a204141a0402f8002000c0078d3717bd00a61898e210001006e038810a801f005c72d8003802e000c03780010052016a001c0170062000c02d8497000205c473780eb1ade006c01782ff106e003c04385cb010603d2017c71300dd006e0768077001f060c0654003800600c401e8017000239bc007804b00360bb2007c001002e39bc0758039001e00ba00dc01b041a060c0b1850d014500be2e5802f012a02a2017cf990519000e01880170002010c02282fd0082000c062808d01e6027401780a08007026c0b88e6f039200fc07580030886104c2f688b700ed000e0b88d6f1cda3c4c1628fad033e3edc0af85970006022c6de82728083000400b809b0062011417e8e6d1e260bfc02182ed007a39bc0e484710082110c2098f9913cd0106162810911b6068402040458ea20002021c001002e00c402181c90109010e04d87511fee006c17e82ff041a284c7368fb70082110c76f82010916048c1fa851919e201ca020cc9d00ba145201ec0c5013a0294195835d072e033a018c0171a4e000200fc1751add005e00b8aa31692000400f8031129a000400f8031008200f45a380910d4e1ac46a282ff01be144c23c82d7167d00c600f8001007a04740188b4701221a9c5a181171689010621e816d05ce123a01ecd37000100be1ae800101c20e5c0418c4502022334394836b0b9617242df809909921acc1a686710a6d005e58c8017153a000400f8d3706c23fac44f82eb005d00c6175821a805f2c4c5868b17099605fc2e5845b0dfe0a3a00bc0010576060404440018062000401e8043005d000601780311952062c020802f0062125c0008e5b06c2319c238897d115d001e01a8017000d01060208d35005d0106020802f00022b0401880438002246c5e840418082125c01883170002375472d80d91ad20d142038ac11b9e014c238897d179e00045d98207073631344b18c510a4e314a020c03100020fa403f403d80022b02018c001161100be000802e804b133c0108131031e04ca000c041000200aa011c5751605001625781128003001400480010046009401880b3032632a2012c005099e0024188800100660bbc0128031800a0004004818b007900961e581148003008c00088fb016200140048311099e0094018804d008a01b402180570efa3abc677804702261a7c2598058808f038c467804711d1015e0048311099e13dc25b8112808700140008023016223ec0218024809b001401180250062003400088fb0162010e0048311099e0454021873f05dd010e1b083f310ad00c64ba8008804b00040028057008601b4018802301b200041b088fb0162001408a864d004901167748008806300c400280090622133c27b8043022601b4011800111f602c4002800906220014234802301b20d8426c8013096e072c05e80c30919010e00280091dd200c6011800106c223ec058800500120c442678043006201141778feb0f3101162e78009099e153c1d883531fbe248432181148063008c06c88fb016201b402281cb119e23ac3268eaf071600c2021c0430c22008c06c800106c223ec0588005099e002418884f709b229246da819b00f20bbc3c987a90f321e1c3c78563017a03041248228808700140048311099e0812012c3990395008651580e71c1d000600280091a6a001426780090046009432580af0086000400a80d9062201342ea85e30042019c094869f00d7243c0d38ddc80cf00142ea802301b213cc03384cf097612bc25c881c804320dc177802108fe04da026c025000a133c00080090622008c32580af0086005406c84f708ce013447683630a96019c257869f121e1442026c4cf001220dc18882ef0042118200ac2e51af900060028025001200047da400b80120c442678a49026213da000c0050046009432580af0086003403680010baa178c00a800b00d6243c6ee81a7009a04a2035c0050046192c05780d90d3d0136267890f0d46377428881a9091204b4239401580120c4426782ef06f604dc1e68f8b0249000601180050c9602bc0048311099e04cc27b8015000223b42bd8cdf1c6e11ba00ac005099e0024524831109ee3bf401180250c9636d403c80af0086003417783a1026e046c00a821f1589005616d8015009a07ac0fb82c70c16075a021c0090622113c2ef843b0085019e68187b280870f7c1ee8e3506a20d8a012c0050012133c0118ee91dca0eec6b4842f015e003406c8043004a02044bc8bbc80872fc45a98bf9018616444334023800a373c01580230083373c0024023804600142678009062200d417783950232019c0218aab000a04642678009062200d417783950046019c0028043012e05cc36c8009099e3b940208b588087025c061842102e6010c36c4067800a04642678009062200d41778395074a019c01140438656198c36183790085019e5658c0f0476283405c800500120d8477286eb1f2a2152011c023158a00142678009062200d417783a5023201b400280090622133c1b082050312111c09b8129067e12bc179800d1f15008e00284cf00120c4401a82ef074a046400280091dca019c0118bf080cf002418884cf040a015e223811480a30b9c6c1404780ce03c4018c8d512ba03bc477402584ae2c3a002c025000a00c41f4803b80262f9a012c02b000b)) (q (ReplayFast.packedGroup 5 0x2e6a001c0650003000c0008013016a396c000803a800700ac000c003000200140038009124a34dc778803306220c1467e818b0251001e0c58132800b000c00480011dce000c00380050226002418884cf096612dc4f887e90bde13da002c003022600bc00280010006001c005800d022a041c0008003001600bc0038005001a0ecc0048311099e003c34284f6801f002418884cf095e12ec09b81b705de0624064400d8012133c1d98361062200341058a69027a2c741ae88111016189c407400d80120c441c284cf001e003427b400f9c1e0f84007400d80120c4426784af026e1fa41778e0f0ede2c72002c0031bba001409481a7000600242678007005e005409d872d180100160038003000a27c2003c00300120c44267800b076600bc0068007002213dc00b8e0f03ea04a43f484910a7a339a00bc003001600bc006800700120c4426783b3002213dc0948921031202fa008c0090622133c09880251456039c010813d026604ac0938038801f07dc0f3801a800f000c017800d00120004772800f000e16a430582d3030a007a003c0010006002c1d9802f001a003c2678ddd0a22001c09481a502222c5a003c00906220d0c16c8489023a00341b084cf106e13cc2ba8023000e004467e80b711821e741824011899e20dc03e801c801f00247728311099e04cc27b81351dfa007c035860b03bd002e005802f002e000c0048311099e00041a1800f09ee1a1401780030012133c00580150622005c00784f7025206241a180111bba069c014400f80060024766840706220d0c2678015095e12dc4f885130fd204f4707860b006a04cc00c80b71182003c0d38d088017000c017800d007a005c00484cf0002002c7728c11003e00c47078ddd0a22008c09481a5022100c60048311099e04cc27b8efd00d6182c0e98b768017133c005813102520624018402f800200bc001403d8006002418884cf1b1600f2014c72d027631e2008c011005100f600b8001000600bc09a800d007a133c004883706220614097811d05a633f40038e0f060a02dc46087ad0f461e9430d8b76807b000c00b8361000200bc09a85d7099e063c0948021106e1794232801d9ef204744d482d302423f842aa801d00920dbc02f4039806a02dc03c88c10f521e8c3c987a50f1e07043138e7c806302fc49086f91c1d00be5228008805312cc4f840178002000c69b80088007005c01480011a8e00bc014801700062b44714808f000200c40348c1a805f00a400080031a6e304a014c0030199003e6418c3b04c231e2001c003002e003c014891b158500a6001801700020c4c69c800f005e0ecc1b0802906ba) (q (ReplayFast.packedGroup 3 0x13c0088003001a002c031800906c21084000800f00c210d44ba80071412146c002400f801e373c00a400980220022007c011001a005c004804f000a004c22d85c5084e0f1c001808f001d004603180151236000a006c003002a003448d8062801b000c00a8dcf0036002c00080110012001400c828f011e1ab43438027013e003200dc00b006d003e7148014801703e400a801b0022038400180631baa088400786a50015006e0168014803302ac6bd4017800610dc6ac80148003000403a401580022bba009c001173d00460008b96801f00045c4400d80022e3a005c001172100260008b98800f00045ce40058002) (ReplayFast.packedGroup 0 0xd800d002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20091 : (runProg 6 (evenMask 217) (s20091,get4 s20091 0) p20091).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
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
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h2 h8 h10 h21 h34 h36 h38 h44 h71 h72 h74 h85 h88 h98 h103 h108 h120
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u9 := (R u2 (R u1 Z5 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u34 (R u2 (R u1 Z39 1) 2) 34)
  have u6 := (R u34 (R u2 (R u1 Z42 1) 2) 34)
  have u18 := (R u34 (R u2 (R u1 Z45 1) 2) 34)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s20091 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4578 u36 36),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z1393 91),Z5790,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2432 u103 103),(R (R Z7264 u10 10) u74 74),(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3251⟩,⟨⟨Z647,(R (R Z4811 u8 8) u72 72),Z647,Z647⟩,⟨Z1551,(R (R Z6218 u10 10) u74 74),Z1551,Z1551⟩,⟨Z2623,Z7833,Z2623,Z2623⟩,Z3512⟩,⟨⟨Z813,Z5089,Z813,Z813⟩,⟨(R u101 Z1893 101),(R (R Z6898 u6 6) u71 71),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R Z2805 u120 120),Z3816⟩,⟨⟨(R u88 Z1132 88),Z5409,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u44 Z2227 44),(R Z7033 u6 6),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u57 (R u27 Z3003 27) 57),Z4088⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4670,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u91 Z1428 91),Z5851,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u44 Z2448 44),(R (R Z7288 u10 10) u74 74),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3272⟩,⟨⟨Z705,(R (R (R Z4861 u8 8) u36 36) u72 72),Z705,Z705⟩,⟨(R u91 Z1592 91),(R (R Z6716 u4 4) u6 6),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2654,Z3616⟩,⟨⟨Z913,Z5136,Z913,Z913⟩,⟨(R u37 Z1962 37),(R (R Z6918 u6 6) u18 18),(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z2864,Z3861⟩,⟨⟨(R u88 Z1183 88),(R Z5470 u36 36),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u101 Z2307 101),(R Z7057 u71 71),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R Z3103 u108 108),Z4162⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u8 8),Z4724,(R (R (R Z323 u3 3) u5 5) u8 8),(R (R (R Z323 u3 3) u5 5) u8 8)⟩,⟨Z1503,(R (R Z6030 u6 6) u71 71),Z1503,Z1503⟩,⟨Z2481,(R Z7405 u18 18),Z2481,Z2481⟩,Z3291⟩,⟨⟨Z732,(R (R (R Z4894 u8 8) u72 72) u120 120),Z732,Z732⟩,⟨(R u88 Z1649 88),(R (R (R Z6749 u4 4) u10 10) u74 74),(R u88 Z1649 88),(R u88 Z1649 88)⟩,(R Z2698 u120 120),Z3665⟩,⟨⟨(R u91 Z973 91),Z5177,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z2059 u72 72) u103 103),(R (R Z6951 u6 6) u18 18),(R (R Z2059 u72 72) u103 103),(R (R Z2059 u72 72) u103 103)⟩,(R u121 Z2934 121),(R (R Z3980 u8 8) u72 72)⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),(R Z5615 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2351 u38 38),(R (R Z7185 u10 10) u74 74),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3167,Z4304⟩⟩,⟨⟨⟨(R u91 Z557 91),(R (R Z4767 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1520,(R Z6086 u6 6),Z1520,Z1520⟩,⟨Z2568,(R Z7531 u18 18),Z2568,Z2568⟩,Z3341⟩,⟨⟨Z777,Z5029,Z777,Z777⟩,⟨(R Z1814 u103 103),(R (R Z6798 u4 4) u18 18),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2764,Z3747⟩,⟨⟨(R u88 Z1026 88),Z5297,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R Z7008 u6 6),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,(R u57 Z2951 57),(R (R Z4022 u8 8) u72 72)⟩,⟨⟨(R u27 Z1371 27),(R Z5755 u36 36),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2380,(R (R (R Z7210 u10 10) u18 18) u74 74),Z2380,Z2380⟩,Z3199,(R Z4516 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4594,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u27 Z1398 27),(R Z5798 u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2436 44),(R (R Z7269 u10 10) u74 74),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3259⟩,⟨⟨Z668,(R (R Z4836 u8 8) u72 72),Z668,Z668⟩,⟨(R u27 Z1558 27),Z6325,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2632,Z7839,Z2632,Z2632⟩,Z3563⟩,⟨⟨Z822,Z5095,Z822,Z822⟩,⟨(R u101 Z1902 101),(R (R (R Z6902 u6 6) u10 10) u74 74),(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z2815,Z3824⟩,⟨⟨(R u88 Z1136 88),(R Z5433 u36 36),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u44 Z2235 44),(R (R (R Z7037 u10 10) u71 71) u74 74),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u121 (R u91 Z3029 91) 121),Z4124⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),Z4684,(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,⟨Z1470,(R Z5857 u120 120),Z1470,Z1470⟩,⟨(R u44 Z2452 44),Z7296,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3277⟩,⟨⟨Z712,(R (R (R Z4865 u8 8) u36 36) u72 72),Z712,Z712⟩,⟨Z1606,(R (R Z6725 u4 4) u6 6),Z1606,Z1606⟩,Z2662,Z3633⟩,⟨⟨Z924,Z5147,Z924,Z924⟩,⟨(R u37 Z1972 37),(R Z6927 u6 6),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2871,Z3868⟩,⟨⟨(R u88 Z1232 88),(R Z5504 u120 120),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u101 Z2316 101),(R (R Z7086 u18 18) u71 71),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3132 121),Z4182⟩⟩,⟨⟨⟨(R u65 Z447 65),(R (R Z4751 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1507,(R Z6038 u6 6),Z1507,Z1507⟩,⟨Z2485,(R Z7410 u18 18),Z2485,Z2485⟩,Z3297⟩,⟨⟨Z751,(R (R Z4901 u8 8) u72 72),Z751,Z751⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R (R Z6756 u4 4) u10 10) u74 74),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u37 Z2706 37),Z3691⟩,⟨⟨(R u91 Z982 91),Z5184,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u57 Z2067 57),(R (R Z6956 u6 6) u18 18),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2939 121),(R (R Z3992 u8 8) u72 72)⟩,⟨⟨(R Z1330 u10 10),(R (R Z5668 u36 36) u120 120),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2358,(R (R Z7193 u10 10) u74 74),Z2358,Z2358⟩,Z3175,Z4368⟩⟩,⟨⟨⟨Z596,(R (R (R Z4789 u8 8) u36 36) u72 72),Z596,Z596⟩,⟨Z1533,(R (R (R Z6102 u10 10) u71 71) u74 74),Z1533,Z1533⟩,⟨Z2580,(R Z7543 u18 18),Z2580,Z2580⟩,Z3390⟩,⟨⟨Z783,Z5062,Z783,Z783⟩,⟨Z1854,(R Z6858 u4 4),Z1854,Z1854⟩,(R Z2776 u38 38),Z3756⟩,⟨⟨Z1030,(R Z5317 u36 36),Z1030,Z1030⟩,⟨Z2170,(R Z7013 u6 6),Z2170,Z2170⟩,(R u57 Z2955 57),(R (R (R Z4036 u8 8) u72 72) u120 120)⟩,⟨⟨(R u91 Z1380 91),(R Z5769 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2389,(R (R (R Z7214 u10 10) u18 18) u74 74),Z2389,Z2389⟩,Z3205,(R Z4538 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4614,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z1403 27),Z5804,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u44 Z2440 44),(R (R Z7279 u10 10) u74 74),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3264⟩,⟨⟨Z674,(R (R Z4847 u8 8) u72 72),Z674,Z674⟩,⟨(R u27 Z1570 27),(R Z6394 u18 18),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2644,Z7852,Z2644,Z2644⟩,Z3572⟩,⟨⟨(R Z828 u72 72),Z5116,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u101 Z1934 101),(R (R (R Z6909 u6 6) u10 10) u74 74),(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R (R Z2853 u103 103) u120 120),Z3833⟩,⟨⟨Z1140,Z5452,Z1140,Z1140⟩,⟨(R u44 (R Z2248 u36 36) 44),(R (R (R Z7044 u10 10) u71 71) u74 74),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,(R u44 Z3069 44),Z4140⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),Z4700,(R (R Z193 u66 66) u72 72),(R (R Z193 u66 66) u72 72)⟩,⟨(R Z1494 u85 85),(R Z5870 u120 120),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2464,(R Z7317 u18 18),Z2464,Z2464⟩,Z3281⟩,⟨⟨(R Z719 u74 74),(R (R Z4876 u8 8) u72 72),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R Z1631 u24 24),(R (R Z6729 u4 4) u6 6),(R Z1631 u24 24),(R Z1631 u24 24)⟩,Z2677,Z3642⟩,⟨⟨(R Z933 u66 66),(R Z5155 u36 36),(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R (R Z2032 u36 36) u38 38),(R Z6935 u6 6),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,(R Z2885 u24 24),Z3880⟩,⟨⟨(R (R u88 (R Z1250 u72 72) 88) u120 120),(R Z5588 u36 36),(R (R u88 (R Z1250 u72 72) 88) u120 120),(R (R u88 (R Z1250 u72 72) 88) u120 120)⟩,⟨Z2325,(R Z7160 u71 71),Z2325,Z2325⟩,(R u121 Z3142 121),Z4210⟩⟩,⟨⟨⟨(R u27 Z531 27),(R (R Z4757 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1511,(R Z6066 u6 6),Z1511,Z1511⟩,⟨(R u121 Z2516 121),Z7458,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3306⟩,⟨⟨Z760,Z4910,Z760,Z760⟩,⟨Z1765,(R (R (R Z6761 u4 4) u10 10) u74 74),Z1765,Z1765⟩,(R u101 Z2732 101),Z3699⟩,⟨⟨(R (R Z1013 u4 4) u18 18),Z5190,(R (R Z1013 u4 4) u18 18),(R (R Z1013 u4 4) u18 18)⟩,⟨(R u121 Z2096 121),(R Z6986 u6 6),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2943 121),(R (R Z4002 u8 8) u72 72)⟩,⟨⟨Z1351,(R Z5734 u120 120),Z1351,Z1351⟩,⟨Z2368,(R (R Z7198 u10 10) u74 74),Z2368,Z2368⟩,Z3187,Z4404⟩⟩,⟨⟨⟨(R (R Z615 u74 74) u108 108),(R (R (R Z4795 u8 8) u72 72) u120 120),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1539,(R (R Z6174 u10 10) u74 74),Z1539,Z1539⟩,⟨(R Z2590 u98 98),Z7699,(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3456⟩,⟨⟨Z796,Z5070,Z796,Z796⟩,⟨(R Z1867 u98 98),(R (R Z6885 u6 6) u71 71),(R Z1867 u98 98),(R Z1867 u98 98)⟩,Z2796,Z3776⟩,⟨⟨(R u88 Z1034 88),(R Z5376 u36 36),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z2214,(R Z7023 u6 6),Z2214,Z2214⟩,(R u121 Z2975 121),(R (R Z4044 u8 8) u72 72)⟩,⟨⟨(R u91 Z1384 91),(R Z5774 u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2406,(R (R Z7243 u10 10) u74 74),Z2406,Z2406⟩,Z3210,Z4548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R Z4660 u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1424 91),(R Z5847 u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2444,(R (R Z7283 u10 10) u74 74),Z2444,Z2444⟩,Z3268⟩,⟨⟨(R (R Z692 u6 6) u10 10),(R (R Z4856 u8 8) u72 72),(R (R Z692 u6 6) u10 10),(R (R Z692 u6 6) u10 10)⟩,⟨(R u91 Z1585 91),Z6696,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2648,Z3599⟩,⟨⟨(R u65 Z872 65),Z5125,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u101 Z1941 101),(R (R (R Z6914 u6 6) u10 10) u74 74),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R Z2858 u103 103),Z3854⟩,⟨⟨(R u21 Z1160 21),Z5462,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z2285 37),(R (R (R Z7049 u10 10) u71 71) u74 74),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R Z3099 u108 108),Z4154⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),(R Z4712 u120 120),(R (R Z295 u66 66) u72 72),(R (R Z295 u66 66) u72 72)⟩,⟨(R Z1499 u85 85),(R (R Z5955 u4 4) u6 6),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2471,Z7384,Z2471,Z2471⟩,Z3285⟩,⟨⟨(R Z723 u74 74),(R (R Z4888 u8 8) u72 72),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u88 Z1643 88),(R (R Z6737 u4 4) u71 71),(R u88 Z1643 88),(R u88 Z1643 88)⟩,Z2688,Z3649⟩,⟨⟨(R u27 Z941 27),Z5171,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z2036 u8 8) u36 36),(R Z6944 u6 6),(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,(R u121 Z2930 121),Z3886⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),Z5606,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2342,(R (R Z7180 u10 10) u74 74),Z2342,Z2342⟩,Z3155,(R Z4240 u120 120)⟩⟩,⟨⟨⟨(R u91 Z548 91),(R (R Z4761 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1515,(R Z6078 u6 6),Z1515,Z1515⟩,⟨(R u34 Z2547 34),Z7477,(R u34 Z2547 34),(R u34 Z2547 34)⟩,(R Z3315 u120 120)⟩,⟨⟨(R Z772 u71 71),Z5005,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1799,(R Z6778 u4 4),Z1799,Z1799⟩,Z2753,Z3742⟩,⟨⟨Z1018,Z5221,Z1018,Z1018⟩,⟨Z2112,(R Z7004 u6 6),Z2112,Z2112⟩,(R u57 Z2947 57),(R (R (R Z4010 u8 8) u36 36) u72 72)⟩,⟨⟨(R Z1357 u74 74),(R Z5747 u120 120),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2376,(R (R (R Z7204 u10 10) u18 18) u74 74),Z2376,Z2376⟩,Z3195,(R Z4456 u120 120)⟩⟩,⟨⟨⟨Z621,(R (R Z4801 u8 8) u72 72),Z621,Z621⟩,⟨Z1547,(R (R Z6202 u10 10) u74 74),Z1547,Z1547⟩,⟨Z2594,Z7786,Z2594,Z2594⟩,Z3475⟩,⟨⟨Z806,Z5082,Z806,Z806⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R Z6893 u6 6) u71 71),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,(R Z2801 u120 120),Z3787⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z5403,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R Z2221 u108 108),(R Z7027 u6 6),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z2979 121),Z4054⟩,⟨⟨(R u91 Z1389 91),(R Z5780 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2418,(R (R Z7247 u10 10) u74 74),Z2418,Z2418⟩,Z3234,(R Z4564 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4584 u36 36),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z1395 27),(R Z5792 u120 120),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2433 u103 103),(R (R Z7266 u10 10) u74 74),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3252⟩,⟨⟨Z650,(R (R Z4826 u8 8) u72 72),Z650,Z650⟩,⟨Z1552,(R (R Z6222 u10 10) u74 74),Z1552,Z1552⟩,⟨Z2626,Z7836,Z2626,Z2626⟩,Z3517⟩,⟨⟨Z815,Z5090,Z815,Z815⟩,⟨(R u101 Z1898 101),(R (R Z6899 u6 6) u71 71),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2806,Z3818⟩,⟨⟨(R u88 Z1133 88),(R Z5412 u120 120),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u44 Z2229 44),(R Z7034 u6 6),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u57 (R u27 Z3012 27) 57),Z4094⟩⟩,⟨⟨⟨Z176,Z4672,Z176,Z176⟩,⟨(R u91 Z1429 91),Z5852,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2449,(R (R Z7289 u10 10) u74 74),Z2449,Z2449⟩,Z3273⟩,⟨⟨Z706,(R (R (R Z4862 u8 8) u36 36) u72 72),Z706,Z706⟩,⟨(R u91 Z1596 91),(R (R (R Z6717 u4 4) u6 6) u18 18),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2656,Z3619⟩,⟨⟨Z914,(R Z5138 u36 36),Z914,Z914⟩,⟨(R u37 Z1969 37),(R Z6921 u6 6),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2865,Z3862⟩,⟨⟨(R (R Z1200 u71 71) u85 85),(R Z5472 u36 36),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u101 Z2310 101),(R Z7060 u71 71),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3105,(R Z4174 u120 120)⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z4726,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1504,(R (R Z6032 u6 6) u71 71),Z1504,Z1504⟩,⟨(R Z2482 u108 108),(R Z7407 u18 18),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3293⟩,⟨⟨Z733,(R (R (R Z4898 u8 8) u72 72) u120 120),Z733,Z733⟩,⟨(R u88 Z1650 88),(R (R (R (R Z6750 u4 4) u10 10) u18 18) u74 74),(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R Z2699 u120 120),Z3666⟩,⟨⟨(R u91 Z977 91),(R Z5179 u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R Z2060 u72 72) u103 103) u120 120),(R (R Z6953 u6 6) u18 18),(R (R (R Z2060 u72 72) u103 103) u120 120),(R (R (R Z2060 u72 72) u103 103) u120 120)⟩,(R u121 Z2935 121),(R (R Z3982 u8 8) u72 72)⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),(R Z5649 u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2353 u38 38),(R (R Z7186 u10 10) u74 74),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3169,Z4308⟩⟩,⟨⟨⟨(R u91 Z558 91),(R (R Z4772 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1526,(R Z6088 u6 6),Z1526,Z1526⟩,⟨Z2571,(R Z7540 u18 18),Z2571,Z2571⟩,Z3382⟩,⟨⟨Z778,(R Z5032 u120 120),Z778,Z778⟩,⟨(R Z1817 u103 103),(R Z6837 u4 4),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2768,Z3750⟩,⟨⟨(R u88 Z1027 88),(R Z5299 u120 120),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),(R Z7010 u6 6),(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,(R u57 Z2952 57),(R (R Z4024 u8 8) u72 72)⟩,⟨⟨(R u27 Z1377 27),(R Z5756 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2381,(R (R (R Z7211 u10 10) u18 18) u74 74),Z2381,Z2381⟩,Z3201,Z4526⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4606 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u27 Z1399 27),Z5799,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2437,(R (R Z7270 u10 10) u74 74),Z2437,Z2437⟩,Z3260⟩,⟨⟨Z669,(R (R Z4838 u8 8) u72 72),Z669,Z669⟩,⟨(R u27 Z1559 27),Z6327,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2639,Z7840,Z2639,Z2639⟩,Z3564⟩,⟨⟨(R Z824 u72 72),(R Z5098 u120 120),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u101 Z1903 101),(R (R (R (R Z6903 u6 6) u10 10) u18 18) u74 74),(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z2829,Z3828⟩,⟨⟨(R u88 Z1137 88),Z5441,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u44 Z2236 44),(R (R (R Z7038 u10 10) u71 71) u74 74),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u121 (R u91 Z3038 91) 121),Z4126⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),Z4688,(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,⟨Z1477,(R Z5863 u120 120),Z1477,Z1477⟩,⟨(R u44 Z2453 44),(R Z7311 u18 18),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3278⟩,⟨⟨Z713,(R (R (R Z4866 u8 8) u36 36) u72 72),Z713,Z713⟩,⟨Z1622,(R (R Z6726 u4 4) u6 6),Z1622,Z1622⟩,Z2665,Z3635⟩,⟨⟨Z927,(R Z5150 u36 36),Z927,Z927⟩,⟨(R u37 Z1973 37),(R Z6928 u6 6),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2873,Z3873⟩,⟨⟨(R u88 Z1238 88),(R Z5505 u120 120),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u101 Z2317 101),(R (R Z7091 u18 18) u71 71),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3136 121),Z4184⟩⟩,⟨⟨⟨(R u65 Z450 65),(R (R Z4753 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1508,(R Z6040 u6 6),Z1508,Z1508⟩,⟨(R Z2486 u108 108),Z7438,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3300⟩,⟨⟨Z753,(R (R Z4902 u8 8) u72 72),Z753,Z753⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R (R Z6758 u4 4) u10 10) u74 74),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u37 (R u21 Z2710 21) 37),Z3692⟩,⟨⟨Z985,(R Z5187 u120 120),Z985,Z985⟩,⟨(R u57 Z2076 57),(R (R Z6957 u6 6) u18 18),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u121 Z2940 121),(R (R Z3996 u8 8) u72 72)⟩,⟨⟨(R (R Z1331 u10 10) u18 18),(R Z5670 u36 36),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨Z2359,(R (R Z7194 u10 10) u74 74),Z2359,Z2359⟩,Z3178,Z4388⟩⟩,⟨⟨⟨Z608,(R (R Z4790 u8 8) u72 72),Z608,Z608⟩,⟨Z1534,(R (R Z6169 u10 10) u74 74),Z1534,Z1534⟩,⟨Z2582,(R Z7556 u18 18),Z2582,Z2582⟩,Z3441⟩,⟨⟨Z784,Z5064,Z784,Z784⟩,⟨Z1863,(R Z6859 u4 4),Z1863,Z1863⟩,(R Z2777 u38 38),Z3757⟩,⟨⟨Z1031,(R Z5342 u36 36),Z1031,Z1031⟩,⟨(R u44 Z2175 44),(R Z7014 u6 6),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u57 Z2956 57),(R (R Z4038 u8 8) u72 72)⟩,⟨⟨(R u91 Z1381 91),(R (R Z5770 u36 36) u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2392,(R (R Z7239 u10 10) u74 74),Z2392,Z2392⟩,Z3207,(R Z4540 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4616,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z1421 91),Z5805,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2441 44),(R (R Z7280 u10 10) u74 74),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3265⟩,⟨⟨Z675,(R (R (R Z4849 u8 8) u36 36) u72 72),Z675,Z675⟩,⟨(R u27 Z1571 27),Z6570,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2645,Z3575⟩,⟨⟨(R Z829 u72 72),(R Z5117 u36 36),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u101 Z1935 101),(R (R (R Z6911 u6 6) u10 10) u74 74),(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R (R Z2855 u103 103) u120 120),Z3835⟩,⟨⟨Z1141,(R Z5454 u36 36),Z1141,Z1141⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R (R Z7045 u10 10) u71 71) u74 74),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,Z3074,Z4142⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4704,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1495 u85 85),(R Z5871 u120 120),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2465,(R Z7318 u18 18),Z2465,Z2465⟩,Z3282⟩,⟨⟨(R Z720 u74 74),(R (R (R Z4885 u8 8) u72 72) u120 120),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1635,(R (R Z6730 u4 4) u6 6),Z1635,Z1635⟩,Z2681,Z3644⟩,⟨⟨(R Z934 u66 66),Z5158,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z6938 u6 6),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u57 Z2915 57),Z3881⟩,⟨⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),(R Z5594 u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨Z2329,(R (R Z7173 u10 10) u74 74),Z2329,Z2329⟩,(R u121 Z3143 121),(R Z4214 u36 36)⟩⟩,⟨⟨⟨(R u91 Z541 91),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1512,(R Z6068 u6 6),Z1512,Z1512⟩,⟨(R u121 Z2529 121),Z7460,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3309⟩,⟨⟨Z763,Z4914,Z763,Z763⟩,⟨(R (R Z1786 u33 33) u36 36),(R (R (R Z6762 u4 4) u10 10) u74 74),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,(R u101 Z2734 101),Z3727⟩,⟨⟨(R (R Z1014 u4 4) u24 24),Z5192,(R (R Z1014 u4 4) u24 24),(R (R Z1014 u4 4) u24 24)⟩,⟨(R u121 Z2102 121),(R Z6988 u6 6),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2944 121),(R (R Z4004 u8 8) u72 72)⟩,⟨⟨(R Z1354 u74 74),Z5735,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2369,(R (R Z7199 u10 10) u74 74),Z2369,Z2369⟩,Z3188,(R Z4408 u120 120)⟩⟩,⟨⟨⟨(R Z616 u108 108),(R (R Z4796 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1540,(R (R (R Z6178 u10 10) u18 18) u74 74),Z1540,Z1540⟩,⟨(R Z2591 u98 98),Z7703,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3460⟩,⟨⟨(R Z799 u8 8),Z5072,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R (R Z6887 u6 6) u18 18) u71 71),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,Z2797,Z3780⟩,⟨⟨Z1035,(R Z5377 u36 36),Z1035,Z1035⟩,⟨(R Z2217 u108 108),(R Z7024 u6 6),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z2976 121),(R (R Z4048 u8 8) u72 72)⟩,⟨⟨(R u91 Z1385 91),(R (R Z5775 u36 36) u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2409,(R (R Z7244 u10 10) u74 74),Z2409,Z2409⟩,Z3211,Z4550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4662,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z1425 91),(R Z5848 u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2445,(R (R Z7284 u10 10) u74 74),Z2445,Z2445⟩,Z3269⟩,⟨⟨Z699,(R (R Z4857 u8 8) u72 72),Z699,Z699⟩,⟨(R u91 Z1586 91),(R (R (R Z6713 u4 4) u6 6) u71 71),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2649,Z3613⟩,⟨⟨(R Z878 u85 85),Z5127,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u37 Z1959 37),(R (R (R Z6915 u6 6) u10 10) u74 74),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2860,Z3858⟩,⟨⟨(R u21 Z1162 21),Z5463,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u37 Z2291 37),(R (R (R Z7050 u10 10) u71 71) u74 74),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3100,Z4156⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),(R Z4716 u120 120),(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,⟨Z1500,(R (R (R Z5962 u4 4) u10 10) u74 74),Z1500,Z1500⟩,⟨Z2475,Z7387,Z2475,Z2475⟩,Z3288⟩,⟨⟨Z724,(R (R Z4889 u8 8) u72 72),Z724,Z724⟩,⟨(R u88 Z1646 88),(R (R Z6743 u4 4) u71 71),(R u88 Z1646 88),(R u88 Z1646 88)⟩,Z2689,Z3651⟩,⟨⟨(R u27 Z945 27),(R Z5174 u120 120),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R Z6945 u6 6),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,(R u121 Z2931 121),Z3891⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),Z5607,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2345,(R (R Z7182 u10 10) u74 74),Z2345,Z2345⟩,Z3158,Z4272⟩⟩,⟨⟨⟨(R u91 Z550 91),(R (R (R Z4764 u8 8) u72 72) u120 120),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1517,(R Z6080 u6 6),Z1517,Z1517⟩,⟨(R u34 Z2553 34),Z7478,(R u34 Z2553 34),(R u34 Z2553 34)⟩,(R Z3316 u120 120)⟩,⟨⟨(R Z774 u71 71),Z5021,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1801,(R Z6782 u4 4),Z1801,Z1801⟩,Z2754,Z3743⟩,⟨⟨Z1019,Z5257,Z1019,Z1019⟩,⟨Z2117,(R Z7005 u6 6),Z2117,Z2117⟩,(R u57 Z2948 57),(R (R (R Z4012 u8 8) u36 36) u72 72)⟩,⟨⟨(R Z1358 u74 74),(R Z5749 u120 120),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2377,(R (R (R Z7206 u10 10) u18 18) u74 74),Z2377,Z2377⟩,Z3196,Z4464⟩⟩,⟨⟨⟨(R (R Z639 u5 5) u9 9),(R (R Z4802 u8 8) u72 72),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1548,(R (R Z6209 u10 10) u74 74),Z1548,Z1548⟩,⟨Z2600,Z7803,Z2600,Z2600⟩,Z3508⟩,⟨⟨Z807,Z5083,Z807,Z807⟩,⟨(R u101 Z1890 101),(R (R Z6895 u6 6) u71 71),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R Z2802 u120 120),Z3810⟩,⟨⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),(R Z5404 u120 120),(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨Z2222,(R Z7030 u6 6),Z2222,Z2222⟩,(R u121 Z2980 121),Z4068⟩,⟨⟨(R u91 Z1390 91),(R (R Z5783 u36 36) u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2427,(R (R Z7259 u10 10) u74 74),Z2427,Z2427⟩,Z3239,(R Z4570 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4588 u36 36),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z1396 27),Z5793,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2434 u103 103),(R (R Z7267 u10 10) u74 74),(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3257⟩,⟨⟨Z656,(R (R Z4827 u8 8) u72 72),Z656,Z656⟩,⟨Z1553,(R (R Z6232 u10 10) u74 74),Z1553,Z1553⟩,⟨Z2627,Z7837,Z2627,Z2627⟩,Z3519⟩,⟨⟨Z816,Z5091,Z816,Z816⟩,⟨(R u101 Z1899 101),(R (R Z6900 u6 6) u71 71),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2811,Z3821⟩,⟨⟨(R u88 Z1134 88),Z5431,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u44 Z2230 44),(R Z7035 u6 6),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u57 (R u27 Z3014 27) 57),(R Z4108 u120 120)⟩⟩,⟨⟨⟨Z177,Z4676,Z177,Z177⟩,⟨(R u91 Z1430 91),(R Z5853 u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2450,(R (R Z7290 u10 10) u74 74),Z2450,Z2450⟩,Z3274⟩,⟨⟨Z707,(R (R (R Z4863 u8 8) u36 36) u72 72),Z707,Z707⟩,⟨(R u91 Z1597 91),(R (R Z6720 u4 4) u6 6),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2658,Z3620⟩,⟨⟨Z918,Z5141,Z918,Z918⟩,⟨(R u37 Z1970 37),(R Z6924 u6 6),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2867,Z3864⟩,⟨⟨(R u88 Z1228 88),Z5479,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u101 Z2311 101),(R Z7071 u71 71),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u57 Z3106 57),Z4178⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4732,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1505,(R (R (R Z6034 u6 6) u10 10) u74 74),Z1505,Z1505⟩,⟨(R Z2483 u108 108),(R Z7408 u18 18),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3294⟩,⟨⟨Z739,(R (R (R Z4899 u8 8) u72 72) u120 120),Z739,Z739⟩,⟨(R u88 Z1652 88),(R (R (R Z6753 u4 4) u10 10) u74 74),(R u88 Z1652 88),(R u88 Z1652 88)⟩,Z2700,Z3689⟩,⟨⟨(R u91 Z979 91),Z5180,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R (R Z2061 u72 72) u103 103) u120 120),(R (R Z6954 u6 6) u18 18),(R (R (R Z2061 u72 72) u103 103) u120 120),(R (R (R Z2061 u72 72) u103 103) u120 120)⟩,(R u121 Z2936 121),(R (R Z3984 u8 8) u72 72)⟩,⟨⟨Z1307,Z5661,Z1307,Z1307⟩,⟨(R Z2354 u38 38),(R (R (R Z7188 u10 10) u18 18) u74 74),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3172,Z4312⟩⟩,⟨⟨⟨Z560,(R (R Z4777 u8 8) u72 72),Z560,Z560⟩,⟨Z1527,(R Z6094 u6 6),Z1527,Z1527⟩,⟨Z2574,(R Z7541 u18 18),Z2574,Z2574⟩,Z3384⟩,⟨⟨Z780,Z5033,Z780,Z780⟩,⟨Z1850,(R Z6848 u4 4),Z1850,Z1850⟩,Z2771,Z3752⟩,⟨⟨(R u88 Z1028 88),(R Z5307 u120 120),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R (R Z2168 u74 74) u98 98),(R Z7011 u6 6),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,(R u57 Z2953 57),(R (R Z4028 u8 8) u72 72)⟩,⟨⟨(R u91 Z1378 91),(R Z5761 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2382,(R (R (R Z7212 u10 10) u18 18) u74 74),Z2382,Z2382⟩,Z3202,Z4532⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4608 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u27 Z1401 27),Z5802,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2438,(R (R Z7271 u10 10) u74 74),Z2438,Z2438⟩,Z3262⟩,⟨⟨Z670,(R (R (R Z4839 u8 8) u36 36) u72 72),Z670,Z670⟩,⟨(R u27 Z1560 27),(R Z6366 u18 18),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2641,Z7842,Z2641,Z2641⟩,Z3566⟩,⟨⟨Z826,Z5100,Z826,Z826⟩,⟨(R (R u101 Z1904 101) u103 103),(R (R (R Z6906 u6 6) u10 10) u74 74),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,Z2830,Z3829⟩,⟨⟨Z1138,Z5443,Z1138,Z1138⟩,⟨(R u44 Z2239 44),(R (R (R (R Z7039 u10 10) u18 18) u71 71) u74 74),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 (R u91 Z3040 91) 121),Z4132⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z4692,(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,⟨Z1483,(R Z5865 u120 120),Z1483,Z1483⟩,⟨Z2455,(R Z7312 u18 18),Z2455,Z2455⟩,Z3279⟩,⟨⟨Z717,(R (R Z4869 u8 8) u72 72),Z717,Z717⟩,⟨(R Z1627 u24 24),(R (R Z6727 u4 4) u6 6),(R Z1627 u24 24),(R Z1627 u24 24)⟩,Z2675,Z3637⟩,⟨⟨(R Z930 u66 66),(R (R Z5153 u36 36) u120 120),(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u37 Z1974 37),(R Z6929 u6 6),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2876,Z3874⟩,⟨⟨(R u88 (R Z1248 u72 72) 88),(R Z5545 u36 36),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨(R u101 Z2320 101),(R (R Z7092 u18 18) u71 71),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3137 121),Z4186⟩⟩,⟨⟨⟨(R Z455 u74 74),(R (R Z4755 u8 8) u72 72),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1509,(R Z6042 u6 6),Z1509,Z1509⟩,⟨(R Z2487 u108 108),Z7439,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3302⟩,⟨⟨Z754,(R (R Z4903 u8 8) u72 72),Z754,Z754⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R (R Z6759 u4 4) u10 10) u74 74),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u37 (R u21 Z2716 21) 37),Z3694⟩,⟨⟨(R (R Z1011 u18 18) u24 24),(R Z5188 u120 120),(R (R Z1011 u18 18) u24 24),(R (R Z1011 u18 18) u24 24)⟩,⟨(R (R Z2086 u9 9) u33 33),(R (R Z6958 u6 6) u18 18),(R (R Z2086 u9 9) u33 33),(R (R Z2086 u9 9) u33 33)⟩,(R u121 Z2941 121),(R (R Z3998 u8 8) u72 72)⟩,⟨⟨Z1344,(R (R Z5713 u36 36) u120 120),Z1344,Z1344⟩,⟨Z2361,(R (R Z7196 u10 10) u74 74),Z2361,Z2361⟩,Z3180,Z4392⟩⟩,⟨⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z4793 u8 8) u72 72),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1535,(R (R Z6170 u10 10) u74 74),Z1535,Z1535⟩,⟨Z2585,(R Z7565 u18 18),Z2585,Z2585⟩,Z3443⟩,⟨⟨Z787,Z5065,Z787,Z787⟩,⟨(R (R Z1865 u98 98) u108 108),(R Z6869 u4 4),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,(R Z2778 u38 38),Z3763⟩,⟨⟨(R u88 Z1032 88),(R Z5363 u36 36),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z2207,(R Z7015 u6 6),Z2207,Z2207⟩,(R u121 Z2973 121),(R (R Z4040 u8 8) u72 72)⟩,⟨⟨(R u91 Z1382 91),(R Z5771 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2401,(R (R Z7240 u10 10) u74 74),Z2401,Z2401⟩,Z3208,Z4542⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4636 u120 120),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u91 Z1422 91),Z5820,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2442 44),(R (R Z7281 u10 10) u74 74),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3266⟩,⟨⟨Z681,(R (R Z4852 u8 8) u72 72),Z681,Z681⟩,⟨(R u91 Z1580 91),Z6608,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2646,Z3579⟩,⟨⟨(R u65 Z859 65),Z5120,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1939 101),(R (R (R Z6912 u6 6) u10 10) u74 74),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R (R Z2856 u103 103) u120 120),Z3837⟩,⟨⟨(R Z1146 u85 85),(R Z5460 u120 120),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2276,(R (R (R Z7047 u10 10) u71 71) u74 74),Z2276,Z2276⟩,Z3093,Z4144⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4708,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1496,Z5872,Z1496,Z1496⟩,⟨Z2469,Z7368,Z2469,Z2469⟩,Z3283⟩,⟨⟨Z721,(R (R Z4886 u8 8) u72 72),Z721,Z721⟩,⟨(R u88 Z1640 88),(R (R (R (R Z6731 u4 4) u10 10) u71 71) u74 74),(R u88 Z1640 88),(R u88 Z1640 88)⟩,Z2683,Z3645⟩,⟨⟨(R Z935 u66 66),Z5163,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R Z6940 u6 6),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,(R u57 Z2923 57),Z3883⟩,⟨⟨(R (R u88 (R Z1252 u72 72) 88) u120 120),Z5596,(R (R u88 (R Z1252 u72 72) 88) u120 120),(R (R u88 (R Z1252 u72 72) 88) u120 120)⟩,⟨Z2335,(R (R (R Z7174 u10 10) u18 18) u74 74),Z2335,Z2335⟩,(R u121 Z3144 121),Z4220⟩⟩,⟨⟨⟨(R u91 Z544 91),(R (R Z4759 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1513,(R Z6070 u6 6),Z1513,Z1513⟩,⟨Z2537,Z7474,Z2537,Z2537⟩,(R Z3312 u120 120)⟩,⟨⟨Z766,Z4930,Z766,Z766⟩,⟨(R (R (R Z1787 u3 3) u33 33) u36 36),(R Z6770 u4 4),(R (R (R Z1787 u3 3) u33 33) u36 36),(R (R (R Z1787 u3 3) u33 33) u36 36)⟩,(R u101 Z2738 101),Z3729⟩,⟨⟨(R (R (R Z1015 u4 4) u18 18) u24 24),(R Z5212 u36 36),(R (R (R Z1015 u4 4) u18 18) u24 24),(R (R (R Z1015 u4 4) u18 18) u24 24)⟩,⟨(R u121 Z2106 121),(R Z7001 u6 6),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2945 121),(R (R Z4006 u8 8) u72 72)⟩,⟨⟨Z1355,Z5736,Z1355,Z1355⟩,⟨Z2371,(R (R Z7200 u10 10) u74 74),Z2371,Z2371⟩,Z3192,Z4428⟩⟩,⟨⟨⟨(R (R Z617 u74 74) u108 108),(R (R Z4797 u8 8) u72 72),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1542,(R (R Z6190 u10 10) u74 74),Z1542,Z1542⟩,⟨(R Z2592 u98 98),Z7770,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3463⟩,⟨⟨(R Z803 u8 8),(R Z5078 u36 36),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R (R Z1870 u98 98) u108 108),(R (R Z6890 u6 6) u71 71),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,Z2798,Z3784⟩,⟨⟨Z1039,(R (R Z5378 u36 36) u120 120),Z1039,Z1039⟩,⟨(R Z2219 u108 108),(R Z7025 u6 6),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2977 121),Z4050⟩,⟨⟨(R u91 Z1387 91),(R Z5776 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2411,(R (R Z7245 u10 10) u74 74),Z2411,Z2411⟩,Z3219,(R Z4556 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z4666,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1426 91),(R Z5849 u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2446 44),(R (R Z7286 u10 10) u74 74),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3270⟩,⟨⟨Z700,(R (R Z4858 u8 8) u72 72),Z700,Z700⟩,⟨(R u91 Z1590 91),(R (R (R (R Z6714 u4 4) u6 6) u10 10) u74 74),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2651,Z3614⟩,⟨⟨Z910,(R Z5128 u36 36),Z910,Z910⟩,⟨(R u37 Z1960 37),(R (R (R Z6916 u6 6) u10 10) u74 74),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2861,Z3859⟩,⟨⟨(R u21 Z1164 21),(R Z5464 u36 36),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2299,(R (R (R Z7051 u10 10) u71 71) u74 74),Z2299,Z2299⟩,(R Z3101 u108 108),Z4158⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4718 u120 120),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1501,(R Z5997 u4 4),Z1501,Z1501⟩,⟨Z2476,Z7394,Z2476,Z2476⟩,Z3289⟩,⟨⟨Z726,(R (R (R Z4890 u8 8) u72 72) u120 120),Z726,Z726⟩,⟨(R u88 Z1647 88),(R (R Z6745 u4 4) u71 71),(R u88 Z1647 88),(R u88 Z1647 88)⟩,Z2693,Z3661⟩,⟨⟨(R u27 Z954 27),Z5175,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z2048,(R (R Z6948 u6 6) u18 18),Z2048,Z2048⟩,(R u121 Z2932 121),(R (R Z3976 u8 8) u72 72)⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R Z5610 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2348,(R (R Z7183 u10 10) u74 74),Z2348,Z2348⟩,Z3160,(R Z4274 u36 36)⟩⟩,⟨⟨⟨(R u91 Z554 91),(R (R Z4765 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1518,(R Z6082 u6 6),Z1518,Z1518⟩,⟨(R u34 Z2558 34),Z7482,(R u34 Z2558 34),(R u34 Z2558 34)⟩,Z3326⟩,⟨⟨(R Z775 u71 71),Z5022,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R Z1812 u103 103),(R Z6787 u4 4),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2755,Z3745⟩,⟨⟨(R u88 Z1021 88),Z5261,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u44 (R u34 Z2128 34) 44),(R Z7006 u6 6),(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,(R u57 Z2949 57),(R (R Z4016 u8 8) u72 72)⟩,⟨⟨(R u27 Z1364 27),Z5750,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2378,(R (R (R Z7207 u10 10) u18 18) u74 74),Z2378,Z2378⟩,Z3197,Z4468⟩⟩,⟨⟨⟨(R (R Z640 u5 5) u9 9),(R (R (R Z4803 u8 8) u36 36) u72 72),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨Z1549,(R (R Z6210 u10 10) u74 74),Z1549,Z1549⟩,⟨Z2616,Z7807,Z2616,Z2616⟩,Z3509⟩,⟨⟨Z809,(R Z5084 u120 120),Z809,Z809⟩,⟨(R u101 Z1891 101),(R (R Z6896 u6 6) u71 71),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R Z2803 u120 120),Z3811⟩,⟨⟨Z1095,Z5405,Z1095,Z1095⟩,⟨(R u44 Z2224 44),(R Z7031 u6 6),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z2981 121),Z4078⟩,⟨⟨(R u91 Z1391 91),(R (R Z5784 u36 36) u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2429 u103 103),(R (R Z7261 u10 10) u74 74),(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3245,(R (R Z4574 u36 36) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4592,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z1397 27),Z5794,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2435,(R (R Z7268 u10 10) u74 74),Z2435,Z2435⟩,Z3258⟩,⟨⟨Z666,(R (R (R Z4828 u8 8) u36 36) u72 72),Z666,Z666⟩,⟨(R u27 Z1554 27),(R Z6294 u18 18),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2630,Z7838,Z2630,Z2630⟩,Z3524⟩,⟨⟨Z819,(R Z5092 u36 36),Z819,Z819⟩,⟨(R u101 Z1901 101),(R (R (R Z6901 u6 6) u10 10) u74 74),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2813,Z3823⟩,⟨⟨(R u88 Z1135 88),Z5432,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u44 Z2233 44),(R Z7036 u6 6),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u57 (R u27 Z3015 27) 57),Z4122⟩⟩,⟨⟨⟨Z187,(R Z4680 u120 120),Z187,Z187⟩,⟨(R u21 Z1455 21),Z5854,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2451,(R (R Z7291 u10 10) u74 74),Z2451,Z2451⟩,Z3275⟩,⟨⟨Z711,(R (R (R (R Z4864 u8 8) u36 36) u72 72) u120 120),Z711,Z711⟩,⟨(R u91 Z1598 91),(R (R Z6723 u4 4) u6 6),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2660,Z3632⟩,⟨⟨Z922,(R Z5144 u120 120),Z922,Z922⟩,⟨(R u37 Z1971 37),(R Z6926 u6 6),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2870,Z3866⟩,⟨⟨(R u88 Z1229 88),Z5488,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u101 Z2313 101),(R Z7074 u71 71),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 Z3112 57),Z4180⟩⟩,⟨⟨⟨(R u65 Z443 65),(R (R Z4744 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1506,(R (R (R Z6036 u6 6) u10 10) u74 74),Z1506,Z1506⟩,⟨(R Z2484 u108 108),(R Z7409 u18 18),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3296⟩,⟨⟨Z747,(R (R (R Z4900 u8 8) u72 72) u120 120),Z747,Z747⟩,⟨Z1655,(R (R (R Z6755 u4 4) u10 10) u74 74),Z1655,Z1655⟩,(R u37 Z2703 37),Z3690⟩,⟨⟨(R u91 Z980 91),(R Z5183 u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R Z6955 u6 6) u18 18),(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R (R Z2062 u72 72) u103 103) u120 120)⟩,(R u121 Z2938 121),(R (R Z3988 u8 8) u72 72)⟩,⟨⟨(R Z1329 u18 18),(R Z5667 u36 36),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R Z2355 u38 38),(R (R Z7191 u10 10) u74 74),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3173,Z4324⟩⟩,⟨⟨⟨Z565,(R (R Z4781 u8 8) u72 72),Z565,Z565⟩,⟨Z1529,(R Z6098 u6 6),Z1529,Z1529⟩,⟨Z2578,(R Z7542 u18 18),Z2578,Z2578⟩,Z3385⟩,⟨⟨Z781,Z5039,Z781,Z781⟩,⟨Z1851,(R Z6857 u4 4),Z1851,Z1851⟩,(R Z2774 u38 38),Z3754⟩,⟨⟨Z1029,Z5312,Z1029,Z1029⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),(R Z7012 u6 6),(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,(R u57 Z2954 57),(R (R Z4032 u8 8) u72 72)⟩,⟨⟨(R u91 Z1379 91),(R Z5768 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2388,(R (R (R Z7213 u10 10) u18 18) u74 74),Z2388,Z2388⟩,Z3204,Z4536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4610,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z1402 27),(R Z5803 u120 120),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2439,(R (R Z7278 u10 10) u74 74),Z2439,Z2439⟩,Z3263⟩,⟨⟨Z671,(R (R Z4843 u8 8) u72 72),Z671,Z671⟩,⟨(R u27 Z1565 27),(R Z6370 u18 18),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2642,Z7849,Z2642,Z2642⟩,Z3568⟩,⟨⟨(R Z827 u72 72),Z5115,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u101 Z1933 101),(R (R (R Z6908 u6 6) u10 10) u74 74),(R u101 Z1933 101),(R u101 Z1933 101)⟩,Z2850,Z3830⟩,⟨⟨Z1139,(R Z5444 u36 36),Z1139,Z1139⟩,⟨(R u44 Z2242 44),(R (R (R Z7042 u10 10) u71 71) u74 74),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u121 (R u91 Z3041 91) 121),Z4138⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4696 u120 120),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1489,(R Z5869 u120 120),Z1489,Z1489⟩,⟨Z2463,(R Z7315 u18 18),Z2463,Z2463⟩,Z3280⟩,⟨⟨(R Z718 u74 74),(R (R Z4870 u8 8) u72 72),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R Z1628 u24 24),(R (R Z6728 u4 4) u6 6),(R Z1628 u24 24),(R Z1628 u24 24)⟩,Z2676,Z3639⟩,⟨⟨(R Z932 u66 66),(R Z5154 u36 36),(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z2011,(R Z6931 u6 6),Z2011,Z2011⟩,(R Z2884 u24 24),Z3875⟩,⟨⟨(R (R u88 Z1249 88) u120 120),Z5587,(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨(R u101 Z2322 101),(R Z7143 u71 71),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3138 121),Z4204⟩⟩,⟨⟨⟨(R u27 Z518 27),(R (R Z4756 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1510,(R (R Z6046 u6 6) u18 18),Z1510,Z1510⟩,⟨(R u57 Z2490 57),Z7442,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3303⟩,⟨⟨Z757,Z4904,Z757,Z757⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R Z6760 u4 4) u10 10) u74 74),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,(R u101 Z2729 101),Z3696⟩,⟨⟨(R (R (R Z1012 u4 4) u18 18) u24 24),(R Z5189 u120 120),(R (R (R Z1012 u4 4) u18 18) u24 24),(R (R (R Z1012 u4 4) u18 18) u24 24)⟩,⟨(R u121 Z2093 121),(R Z6983 u6 6),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2942 121),(R (R Z4000 u8 8) u72 72)⟩,⟨⟨Z1348,(R Z5716 u36 36),Z1348,Z1348⟩,⟨Z2367,(R (R Z7197 u10 10) u74 74),Z2367,Z2367⟩,Z3186,Z4402⟩⟩,⟨⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z4794 u8 8) u72 72),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1538,(R (R Z6171 u10 10) u74 74),Z1538,Z1538⟩,⟨(R Z2588 u98 98),(R Z7566 u18 18),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3446⟩,⟨⟨Z789,Z5066,Z789,Z789⟩,⟨(R (R Z1866 u98 98) u108 108),(R (R (R (R Z6884 u6 6) u10 10) u71 71) u74 74),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,Z2784,Z3775⟩,⟨⟨(R u88 Z1033 88),(R Z5375 u36 36),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z2211,(R Z7022 u6 6),Z2211,Z2211⟩,(R u121 Z2974 121),(R (R Z4042 u8 8) u72 72)⟩,⟨⟨(R u91 Z1383 91),(R Z5772 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2404,(R (R Z7242 u10 10) u74 74),Z2404,Z2404⟩,Z3209,Z4544⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R Z4658 u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1423 91),(R Z5832 u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2443,(R (R Z7282 u10 10) u74 74),Z2443,Z2443⟩,Z3267⟩,⟨⟨Z687,(R (R (R Z4855 u8 8) u72 72) u120 120),Z687,Z687⟩,⟨(R u91 Z1584 91),Z6684,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2647,Z3589⟩,⟨⟨(R u65 Z866 65),(R Z5123 u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1940 101),(R (R (R Z6913 u6 6) u10 10) u74 74),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R (R Z2857 u103 103) u120 120),Z3840⟩,⟨⟨Z1148,Z5461,Z1148,Z1148⟩,⟨(R u37 Z2278 37),(R (R (R Z7048 u10 10) u71 71) u74 74),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3096,Z4146⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),(R Z4710 u120 120),(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,⟨(R Z1498 u85 85),(R (R Z5953 u4 4) u6 6),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2470,Z7372,Z2470,Z2470⟩,Z3284⟩,⟨⟨(R Z722 u74 74),(R (R Z4887 u8 8) u72 72),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u88 Z1641 88),(R (R Z6732 u4 4) u71 71),(R u88 Z1641 88),(R u88 Z1641 88)⟩,Z2687,Z3647⟩,⟨⟨Z936,Z5165,Z936,Z936⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z6942 u6 6),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u57 Z2929 57),Z3884⟩,⟨⟨(R (R u88 (R Z1253 u72 72) 88) u120 120),Z5602,(R (R u88 (R Z1253 u72 72) 88) u120 120),(R (R u88 (R Z1253 u72 72) 88) u120 120)⟩,⟨Z2341,(R (R Z7177 u10 10) u74 74),Z2341,Z2341⟩,(R u121 Z3149 121),Z4226⟩⟩,⟨⟨⟨(R u91 Z546 91),(R (R Z4760 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1514,(R Z6072 u6 6),Z1514,Z1514⟩,⟨Z2541,Z7476,Z2541,Z2541⟩,(R Z3314 u120 120)⟩,⟨⟨(R Z771 u71 71),(R Z4956 u36 36),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u36 36),(R Z6776 u4 4),(R (R (R Z1788 u3 3) u33 33) u36 36),(R (R (R Z1788 u3 3) u33 33) u36 36)⟩,(R u101 Z2740 101),Z3737⟩,⟨⟨(R u88 Z1016 88),Z5217,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u121 Z2109 121),(R Z7003 u6 6),(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z2946,(R (R Z4008 u8 8) u72 72)⟩,⟨⟨(R Z1356 u74 74),Z5737,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2374,(R (R Z7201 u10 10) u74 74),Z2374,Z2374⟩,Z3193,Z4436⟩⟩,⟨⟨⟨Z618,(R (R Z4800 u8 8) u72 72),Z618,Z618⟩,⟨Z1545,(R (R Z6198 u10 10) u74 74),Z1545,Z1545⟩,⟨(R Z2593 u98 98),Z7771,(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3472⟩,⟨⟨Z804,Z5081,Z804,Z804⟩,⟨(R u37 Z1885 37),(R (R Z6892 u6 6) u71 71),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R Z2800 u120 120),Z3786⟩,⟨⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),(R Z5379 u36 36),(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨(R Z2220 u108 108),(R Z7026 u6 6),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z2978 121),Z4052⟩,⟨⟨(R u91 Z1388 91),(R (R Z5779 u36 36) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2414,(R (R Z7246 u10 10) u74 74),Z2414,Z2414⟩,Z3233,(R Z4560 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z4668,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1427 91),Z5850,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2447 44),(R (R Z7287 u10 10) u74 74),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3271⟩,⟨⟨Z701,(R (R (R Z4859 u8 8) u36 36) u72 72),Z701,Z701⟩,⟨(R u91 Z1591 91),(R (R Z6715 u4 4) u6 6),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2652,Z3615⟩,⟨⟨Z911,Z5131,Z911,Z911⟩,⟨(R u37 Z1961 37),(R Z6917 u6 6),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2862,Z3860⟩,⟨⟨(R u88 Z1181 88),(R Z5466 u36 36),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u101 Z2304 101),(R (R (R Z7052 u10 10) u71 71) u74 74),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R Z3102 u108 108),Z4160⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u8 8),(R Z4720 u120 120),(R (R (R Z322 u3 3) u5 5) u8 8),(R (R (R Z322 u3 3) u5 5) u8 8)⟩,⟨Z1502,(R Z5999 u4 4),Z1502,Z1502⟩,⟨Z2477,(R Z7403 u18 18),Z2477,Z2477⟩,Z3290⟩,⟨⟨Z728,(R (R Z4891 u8 8) u72 72),Z728,Z728⟩,⟨Z1648,(R (R (R Z6748 u4 4) u10 10) u74 74),Z1648,Z1648⟩,(R Z2695 u120 120),Z3663⟩,⟨⟨(R u91 Z971 91),Z5176,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z2058 u103 103) u120 120),(R (R Z6950 u6 6) u18 18),(R (R Z2058 u103 103) u120 120),(R (R Z2058 u103 103) u120 120)⟩,(R u121 Z2933 121),(R (R Z3978 u8 8) u72 72)⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R Z5612 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2350 u38 38),(R (R Z7184 u10 10) u74 74),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3166,(R Z4300 u120 120)⟩⟩,⟨⟨⟨(R u91 Z555 91),(R (R Z4766 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1519,(R Z6084 u6 6),Z1519,Z1519⟩,⟨(R Z2563 u18 18),Z7483,(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3339⟩,⟨⟨(R Z776 u71 71),Z5026,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R Z1813 u103 103),(R Z6788 u4 4),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2758,Z3746⟩,⟨⟨Z1025,Z5286,Z1025,Z1025⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z7007 u6 6),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u57 Z2950 57),(R (R Z4020 u8 8) u72 72)⟩,⟨⟨(R u27 Z1368 27),(R Z5754 u36 36),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2379,(R (R (R Z7209 u10 10) u18 18) u74 74),Z2379,Z2379⟩,Z3198,Z4512⟩⟩,⟨⟨⟨(R (R Z643 u5 5) u9 9),(R (R Z4804 u8 8) u72 72),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1550,(R (R Z6214 u10 10) u74 74),Z1550,Z1550⟩,⟨Z2621,Z7811,Z2621,Z2621⟩,Z3510⟩,⟨⟨Z810,Z5085,Z810,Z810⟩,⟨(R u101 Z1892 101),(R (R Z6897 u6 6) u71 71),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2804,Z3813⟩,⟨⟨(R u21 Z1104 21),(R Z5408 u120 120),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u44 Z2226 44),(R Z7032 u6 6),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z2982 121),(R Z4084 u36 36)⟩,⟨⟨(R u91 Z1392 91),Z5789,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2430 u103 103),(R (R Z7262 u10 10) u74 74),(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3246,(R (R Z4576 u36 36) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20091 ok20091)
