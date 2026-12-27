import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s18878 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080973873409556526) (lf 57349) (lf 57349)) (lf 104465417232550) (lf 6510321697) (lf 3277077)) (node (node (lf 774704907278172292) (lf 108860778528776) (lf 774704907278172292) (lf 774704907278172292)) (lf 17114341567) (lf 13429788193594314407980) (lf 3211631)) (node (node (lf 121506840682637) (lf 8781713105571002810380) (lf 121506840682637) (lf 121506840682637)) (lf 6375989319) (lf 2056419) (lf 1144052853146370172)) (node (node (lf 125906229502117) (lf 8781641067768174051376) (lf 125906229502117) (lf 125906229502117)) (lf 6376087579) (lf 140204578824383) (lf 123159530176596))) (node (node (node (lf 1335431) (lf 1144037464077221984) (lf 1335431) (lf 1335431)) (lf 132503030833321) (lf 141302345375905) (lf 3326251)) (node (node (lf 5838675991) (lf 140746616209416) (lf 5838675991) (lf 5838675991)) (lf 141300197695649) (lf 1135037413930598572) (lf 3539325)) (node (node (lf 122606352326807) (lf 114359544709146) (lf 122606352326807) (lf 122606352326807)) (lf 1513271053890756686) (lf 16980549813) (lf 95667980976156)) (node (node (lf 15503581351) (lf 8191291226307494019142) (lf 15503581351) (lf 15503581351)) (lf 12839492374438441861148) (lf 70927023743041) (lf 5829873772398985314328))) (node (node (node (lf 1155205) (lf 8190984947447971807240) (lf 1155205) (lf 1155205)) (lf 1368215) (lf 1603345246266892324) (lf 3162439)) (node (node (lf 88520954929289) (lf 6493992581253686394892) (lf 88520954929289) (lf 88520954929289)) (lf 12027664488512300269574) (lf 9372026984762097385646) (lf 16644137080)) (node (node (lf 10625756950164884652056) (lf 120957017227296) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 14698569875) (lf 16980598971) (lf 136350046027806)) (node (node (lf 828759099802157192) (lf 9445795924111591833670) (lf 828759099802157192) (lf 828759099802157192)) (lf 1135030266232471708) (lf 141304224555201) (lf 7896161310237346398232))) (node (node (node (lf 110511187370119) (lf 8117306057544056471560) (lf 110511187370119) (lf 110511187370119)) (lf 12416524441) (lf 130857387704486) (lf 3195229)) (node (node (lf 8043618171440365453450) (lf 8781541968785162420236) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 114362699792520) (lf 132507192107185) (lf 1008893187278503966)) (node (node (lf 1008911880453062808) (lf 8781541981979301953572) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 6510272597) (lf 139104664527069) (lf 13423198254)) (node (node (lf 97318390243469) (lf 129757136912476) (lf 97318390243469) (lf 97318390243469)) (lf 8265145767599913156766) (lf 3293449) (lf 8264925063722461151272)))) (node (node (node (node (lf 155655) (lf 9150593972437638709312) (lf 155655) (lf 155655)) (lf 130854635823270) (lf 6510223393) (lf 3277083)) (node (node (lf 148439304486918) (lf 114358336749576) (lf 148439304486918) (lf 148439304486918)) (lf 12819226783) (lf 139104396091627) (lf 3441009)) (node (node (lf 990879889489084556) (lf 87971265249306) (lf 990879889489084556) (lf 990879889489084556)) (lf 778319) (lf 2007157) (lf 94568200896536)) (node (node (lf 8412526037914533249156) (lf 130853695766576) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 14832853147) (lf 1153061709118423230) (lf 125359358771296))) (node (node (node (lf 729663413244969092) (lf 9150593984532266614870) (lf 729663413244969092) (lf 729663413244969092)) (lf 1080969475564880044) (lf 1153045214564843680) (lf 3309873)) (node (node (lf 10268893319) (lf 5903651734897633214476) (lf 10268893319) (lf 10268893319)) (lf 1153027620231119008) (lf 110620845065368920025317422) (lf 10470121500)) (node (node (lf 999903581619609754) (lf 8707854079378573721626) (lf 999903581619609754) (lf 999903581619609754)) (lf 132506252353743) (lf 9298276040562678857908) (lf 116558702215196)) (node (node (lf 10920724719606218145828) (lf 120959567364166) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 139103322218715) (lf 70926889590849) (lf 900806797093486616))) (node (node (node (lf 4764803079) (lf 6493947543058389352456) (lf 4764803079) (lf 4764803079)) (lf 8120639541) (lf 16443613413) (lf 3342663)) (node (node (lf 101165808427158) (lf 8781388846397831544844) (lf 101165808427158) (lf 101165808427158)) (lf 118210990497927) (lf 62129856946257) (lf 711652313336627224)) (node (node (lf 123705863954589) (lf 114359947362336) (lf 123705863954589) (lf 123705863954589)) (lf 14832804051) (lf 16846250171) (lf 105564391079976)) (node (node (lf 1342130966965354530) (lf 8781641085360360095824) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 69825364418591) (lf 9482770506747171700928) (lf 9150548914451132366872))) (node (node (node (lf 900803497552822404) (lf 7674638242969750470664) (lf 900803497552822404) (lf 900803497552822404)) (lf 1414197357364863002) (lf 7449976939) (lf 3211615)) (node (node (lf 18143888236557) (lf 8781587004781436207116) (lf 18143888236557) (lf 18143888236557)) (lf 1486246157188972610) (lf 141303419347153) (lf 109962706640940)) (node (node (lf 15235063971) (lf 1441840) (lf 15235063971) (lf 15235063971)) (lf 6510272537) (lf 1153060609606910172) (lf 123157785346106)) (node (node (lf 96768634421388) (lf 9445804943405474496604) (lf 96768634421388) (lf 96768634421388)) (lf 9371950412022486253726) (lf 3244301) (lf 8265096200508301541416)))) (node (node (node (node (lf 548899) (lf 9298239982621621616704) (lf 548899) (lf 548899)) (lf 62126769446959) (lf 141302345490653) (lf 3277089)) (node (node (lf 1204243) (lf 8707854069482969071624) (lf 1204243) (lf 1204243)) (lf 70922862469153) (lf 139104127639725) (lf 3424633)) (node (node (lf 2214846491) (lf 8191147086930162090010) (lf 2214846491) (lf 2214846491)) (lf 16040730831) (lf 8389566549) (lf 116558433779736)) (node (node (lf 6912548903) (lf 1622086) (lf 6912548903) (lf 6912548903)) (lf 14698569883) (lf 70927023841401) (lf 139653010145376))) (node (node (node (lf 2483101701) (lf 9372063005305799114848) (lf 2483101701) (lf 2483101701)) (lf 16376070325) (lf 15772459235) (lf 3473719)) (node (node (lf 10671546503) (lf 8191048000041778364428) (lf 10671546503) (lf 10671546503)) (lf 581699) (lf 140203907735783) (lf 11678081070)) (node (node (lf 18144022470681) (lf 8707863086577828479002) (lf 18144022470681) (lf 18144022470681)) (lf 131955422773448) (lf 140754200461496) (lf 131951865233436)) (node (node (lf 101716705222821) (lf 122059079008326) (lf 101716705222821) (lf 101716705222821)) (lf 139103322218709) (lf 70926084087873) (lf 7822194189957278826520))) (node (node (node (lf 11208302727) (lf 84671522357256) (lf 11208302727) (lf 11208302727)) (lf 8120639529) (lf 1099008066820260004) (lf 3342667)) (node (node (lf 32437673631771) (lf 8781442889593360089100) (lf 32437673631771) (lf 32437673631771)) (lf 963883583378350214) (lf 62129856716849) (lf 1134990678310223896)) (node (node (lf 106113677893785) (lf 7305703376888051138596) (lf 106113677893785) (lf 106113677893785)) (lf 6376054855) (lf 70926889492573) (lf 138549740404776)) (node (node (lf 7315267629) (lf 9445732879214366670928) (lf 7315267629) (lf 7315267629)) (lf 140202833862875) (lf 9482761497348356702400) (lf 900814493943431196))) (node (node (node (lf 900812294652502148) (lf 8707655911099364409352) (lf 900812294652502148) (lf 900812294652502148)) (lf 16778748058) (lf 15906726115) (lf 3424615)) (node (node (lf 51129237069837) (lf 8781641047976964751372) (lf 51129237069837) (lf 51129237069837)) (lf 1925339) (lf 1153054011731837104) (lf 1116998270033264704)) (node (node (lf 88255274378863047984037892) (lf 8117459201921619902512) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8120868889) (lf 70927023726687) (lf 131954281152576)) (node (node (lf 129753983254668) (lf 8781713150650979549278) (lf 129753983254668) (lf 129753983254668)) (lf 53332690051105) (lf 3162383) (lf 9150593959243499175976)))) (node (node (node (node (lf 1204357) (lf 1008923977697722454) (lf 1204357) (lf 1204357)) (lf 11216124835161333661736) (lf 141302345490593) (lf 3162411)) (node (node (lf 115459056910483) (lf 8707863076682223829000) (lf 115459056910483) (lf 115459056910483)) (lf 141300197744817) (lf 139104127590573) (lf 3375485)) (node (node (lf 6375596059) (lf 120956614574106) (lf 6375596059) (lf 6375596059)) (lf 1712209) (lf 16712114389) (lf 136349643374616)) (node (node (lf 11342766215) (lf 1818718) (lf 11342766215) (lf 11342766215)) (lf 68725987057693) (lf 70927023808625) (lf 139654083887216))) (node (node (node (lf 9463472261) (lf 6051162634893771505672) (lf 9463472261) (lf 9463472261)) (lf 1515687) (lf 15772442787) (lf 3350935)) (node (node (lf 2214797321) (lf 9445426597056309575692) (lf 2214797321) (lf 2214797321)) (lf 15302459524) (lf 9372026984762366017742) (lf 1638539)) (node (node (lf 53328528793625) (lf 140747824168986) (lf 53328528793625) (lf 53328528793625)) (lf 14698586323) (lf 8389615675) (lf 95668115193886)) (node (node (lf 828759099802173604) (lf 129755660517446) (lf 828759099802173604) (lf 828759099802173604)) (lf 1135030266232520916) (lf 141304359002305) (lf 8264925054926368129048))) (node (node (node (lf 1122313) (lf 87970057289736) (lf 1122313) (lf 1122313)) (lf 16711622837) (lf 131407143526599) (lf 3293521)) (node (node (lf 120407194820755) (lf 130851279847436) (lf 120407194820755) (lf 120407194820755)) (lf 14027399367) (lf 70926083956785) (lf 963856091493089308)) (node (node (lf 864779649745649816) (lf 1343524) (lf 864779649745649816) (lf 864779649745649816)) (lf 122060220809414) (lf 141304224768221) (lf 123156845821996)) (node (node (lf 26941055082509) (lf 8781713142954398154832) (lf 26941055082509) (lf 26941055082509)) (lf 140202699612375) (lf 3178761) (lf 8264898036627138740254))) (node (node (node (lf 147336437276676) (lf 1114120) (lf 147336437276676) (lf 147336437276676)) (lf 8523341855) (lf 1126030764565946594) (lf 3260781)) (node (node (lf 6241361933) (lf 8781650055176219508748) (lf 6241361933) (lf 6241361933)) (lf 5436465223) (lf 958563) (lf 136352864755832)) (node (node (lf 99517413499043) (lf 8191291214212866113584) (lf 99517413499043) (lf 99517413499043)) (lf 1549304248956256280) (lf 141304358887647) (lf 14362935382)) (node (node (lf 7449485359) (lf 140753461313646) (lf 7449485359) (lf 7449485359)) (lf 70925010329681) (lf 3293455) (lf 1117002670294368300))))) (node (node (node (node (node (lf 155653) (lf 8265105211006091182126) (lf 155653) (lf 155653)) (lf 130853696299174) (lf 53332555735073) (lf 3326229)) (node (node (lf 85771370446980) (lf 8707754990291166740488) (lf 85771370446980) (lf 85771370446980)) (lf 12819325103) (lf 13429788191944845590572) (lf 3285391)) (node (node (lf 87971467575436) (lf 9445795892225754628108) (lf 87971467575436) (lf 87971467575436)) (lf 7449731143) (lf 2056403) (lf 85772107743256)) (node (node (lf 6641602578041397330052) (lf 122057602613296) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 14967087323) (lf 140203773386943) (lf 138552693194836))) (node (node (node (lf 1204363) (lf 8265105231896812109908) (lf 1204363) (lf 1204363)) (lf 132504104607917) (lf 1153045214564942032) (lf 3178801)) (node (node (lf 5838725143) (lf 8781713103371979554824) (lf 5838725143) (lf 5838725143)) (lf 141300197630113) (lf 1135039063399366828) (lf 3383707)) (node (node (lf 122608365609119) (lf 8781587012478017601562) (lf 122608365609119) (lf 122608365609119)) (lf 1513271053890756686) (lf 16443547861) (lf 98966515908636)) (node (node (lf 8486285992611741450374) (lf 114362497499206) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12839492372788973043740) (lf 70927023611969) (lf 900805697581842456))) (node (node (node (lf 1351813) (lf 76974940848136) (lf 1351813) (lf 1351813)) (lf 104465954029718) (lf 15906676963) (lf 3211591)) (node (node (lf 101715631349897) (lf 90169349013516) (lf 101715631349897) (lf 101715631349897)) (lf 12027736546106338197510) (lf 9372022478413690945710) (lf 16912572540)) (node (node (lf 10625756967207516225560) (lf 122056528871456) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 981902380739747986) (lf 17114816747) (lf 139648580960286)) (node (node (lf 3154485283) (lf 9445804931310846591046) (lf 3154485283) (lf 3154485283)) (lf 69825498701911) (lf 141303956119745) (lf 8265096191712208519192))) (node (node (node (lf 110511187370117) (lf 8781388844198808289288) (lf 110511187370117) (lf 110511187370117)) (lf 16711622825) (lf 127008761233574) (lf 3244381)) (node (node (lf 8043618172539877081226) (lf 9445624755439914237964) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 745551) (lf 141303419363537) (lf 1134993976845107230)) (node (node (lf 303139) (lf 8191291207615796346916) (lf 303139) (lf 303139)) (lf 8120885333) (lf 9445872513900345131228) (lf 131953073193006)) (node (node (lf 130304007577765) (lf 130856648556636) (lf 130304007577765) (lf 130304007577765)) (lf 9371954918371161194654) (lf 3326217) (lf 7822257249148155150376)))) (node (node (node (node (lf 286727) (lf 9298167925027583557696) (lf 286727) (lf 286727)) (lf 1450033) (lf 8657838113) (lf 3178785)) (node (node (lf 148439304617990) (lf 8781587002582412951560) (lf 148439304617990) (lf 148439304617990)) (lf 17114325167) (lf 132507057873069) (lf 3482023)) (node (node (lf 120956816408716) (lf 7305703371390492999706) (lf 120956816408716) (lf 120956816408716)) (lf 909391) (lf 8389599349) (lf 95667712540696)) (node (node (lf 8412526040113556504708) (lf 140749300564016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14967070931) (lf 1153061708313116862) (lf 131956428636256))) (node (node (node (lf 1089541) (lf 9150666047623862812768) (lf 1089541) (lf 1089541)) (lf 1080969475564880040) (lf 1153045214430625952) (lf 3391797)) (node (node (lf 14429659287) (lf 6493947545257412608012) (lf 14429659287) (lf 14429659287)) (lf 1153027620231053472) (lf 110621361578709332567638062) (lf 10604339230)) (node (node (lf 999903581619609750) (lf 8781641055673546145818) (lf 999903581619609750) (lf 999903581619609750)) (lf 132506252353737) (lf 1693423836756607032) (lf 117658213859356)) (node (node (lf 97318121824421) (lf 8707854103567829532742) (lf 97318121824421) (lf 97318121824421)) (lf 123709890977949) (lf 70926889525313) (lf 7822131139562495524888))) (node (node (node (lf 188423) (lf 7305604282303086018568) (lf 188423) (lf 188423)) (lf 4362543145) (lf 134706081079461) (lf 3195211)) (node (node (lf 101165338640520) (lf 8117360102938608271372) (lf 101165338640520) (lf 101165338640520)) (lf 127007083520135) (lf 62129856946225) (lf 864774700667502616)) (node (node (lf 106113677910169) (lf 120957017227296) (lf 106113677910169) (lf 106113677910169)) (lf 16443482325) (lf 16846119099) (lf 123156577386536)) (node (node (lf 1417261) (lf 9445723872015111913552) (lf 1417261) (lf 1417261)) (lf 105785658228184424664186958) (lf 9482770506747171569856) (lf 9150593950447406153752))) (node (node (node (lf 900812293645844612) (lf 8117360100739585015816) (lf 900812293645844612) (lf 900812293645844612)) (lf 12752216218) (lf 893035) (lf 3277151)) (node (node (lf 51129505521691) (lf 8191345237617185357836) (lf 51129505521691) (lf 51129505521691)) (lf 1794255) (lf 141303419347121) (lf 1008900883859898412)) (node (node (lf 124255955353763) (lf 129754184122416) (lf 124255955353763) (lf 124255955353763)) (lf 8120885273) (lf 1139548161054703836) (lf 136351925076026)) (node (node (lf 129754184655012) (lf 129757271130206) (lf 129754184655012) (lf 129754184655012)) (lf 1843297) (lf 3260685) (lf 9150539916047970631720)))) (node (node (node (node (lf 9518817198302440767492) (lf 9372026958916594040896) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 62126769446953) (lf 123710025212065) (lf 3326241)) (node (node (lf 221203) (lf 8781641045777941495816) (lf 221203) (lf 221203)) (lf 11806492703664705568816) (lf 139104396091621) (lf 3449251)) (node (node (lf 52229017165851) (lf 96767358402586) (lf 52229017165851) (lf 52229017165851)) (lf 14966972615) (lf 8389566517) (lf 123155503644696)) (node (node (lf 6912598055) (lf 130855172161606) (lf 6912598055) (lf 6912598055)) (lf 16846119067) (lf 70927023841393) (lf 136354743648356))) (node (node (node (lf 106501) (lf 9298276037806919712880) (lf 106501) (lf 106501)) (lf 16376045732) (lf 15369789603) (lf 3359035)) (node (node (lf 14429708439) (lf 84671790792716) (lf 14429708439) (lf 14429708439)) (lf 15369674953) (lf 132507192058031) (lf 12080734260)) (node (node (lf 35736342749213) (lf 8781650062872800903194) (lf 35736342749213) (lf 35736342749213)) (lf 131956429430990) (lf 16712106168) (lf 136349911810076)) (node (node (lf 97318121808009) (lf 8707863110767084290118) (lf 97318121808009) (lf 97318121808009)) (lf 123709890928797) (lf 141304359002361) (lf 8264916047727113371672))) (node (node (node (lf 13355786375) (lf 8707556831907562078216) (lf 13355786375) (lf 13355786375)) (lf 12953526453) (lf 1892455) (lf 3178833)) (node (node (lf 50031738724379) (lf 108861046964236) (lf 50031738724379) (lf 50031738724379)) (lf 1035941177416278150) (lf 70926084186193) (lf 864776899690758172)) (node (node (lf 123705863938201) (lf 8117360116132747804708) (lf 123705863938201) (lf 123705863938201)) (lf 122609976631495) (lf 14020102025499227619436) (lf 95669054717996)) (node (node (lf 3020201997) (lf 129756331606096) (lf 3020201997) (lf 3020201997)) (lf 123710025195679) (lf 3195139) (lf 9372062967922403770396))) (node (node (node (lf 1155211) (lf 8781442887394336833544) (lf 1155211) (lf 1155211)) (lf 4362592315) (lf 16846266603) (lf 3457383)) (node (node (lf 2214830093) (lf 9445723834631716569100) (lf 2214830093) (lf 2214830093)) (lf 1794187) (lf 1085498367919390896) (lf 1135012668542779456)) (node (node (lf 88255274414894044026257412) (lf 108863462883376) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 8120967193) (lf 14093889002893577273406) (lf 136352327729216)) (node (node (lf 1062946280693858444) (lf 9445804944504986124382) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 6510338129) (lf 3211535) (lf 7822284272944942678060)))) (node (node (node (node (lf 1335429) (lf 1117010368754810966) (lf 1335429) (lf 1335429)) (lf 106114751783085) (lf 141302345474257) (lf 3195179)) (node (node (lf 10182981046451145162756) (lf 8781650052977196253192) (lf 10182981046451145162756) (lf 10182981046451145162756)) (lf 141300197744801) (lf 1135039063399416036) (lf 3391869)) (node (node (lf 88521357615255) (lf 1261594) (lf 88521357615255) (lf 88521357615255)) (lf 1513271053890756686) (lf 16712114357) (lf 138548666662936)) (node (node (lf 15503532199) (lf 1933420) (lf 15503532199) (lf 15503532199)) (lf 68725718556701) (lf 70927023808609) (lf 138555109113976))) (node (node (node (lf 11074084997) (lf 6493884492663606050824) (lf 11074084997) (lf 11074084997)) (lf 1515671) (lf 1053968771944571042) (lf 3408193)) (node (node (lf 270361) (lf 87970325725196) (lf 270361) (lf 270361)) (lf 125358554284164) (lf 9372026984762366017710) (lf 14362435670)) (node (node (lf 53330676293663) (lf 8781713113267584204826) (lf 53330676293663) (lf 53330676293663)) (lf 14295916691) (lf 17114833147) (lf 13423067166)) (node (node (lf 792726454291169416) (lf 130855172161606) (lf 792726454291169416) (lf 792726454291169416)) (lf 1008927827197329564) (lf 141304358904033) (lf 963880281621315608))) (node (node (node (lf 9740061028098481635332) (lf 8707583853505326350344) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 12953526441) (lf 131407143526567) (lf 3342673)) (node (node (lf 6862900449933387776138) (lf 8117459182130410602508) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 13490512009) (lf 13577380161132323242032) (lf 1116978478823964700)) (node (node (lf 1008894837821505688) (lf 129753378816036) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 122060220809366) (lf 139105067180253) (lf 131952938975276)) (node (node (lf 59926672416805) (lf 122060555403356) (lf 59926672416805) (lf 59926672416805)) (lf 140202699612319) (lf 3211529) (lf 963880282023968798))) (node (node (node (lf 147337511018500) (lf 130851011411976) (lf 147337511018500) (lf 147337511018500)) (lf 12953575611) (lf 1941613) (lf 3309933)) (node (node (lf 88521223397517) (lf 129751768203276) (lf 88521223397517) (lf 88521223397517)) (lf 6376005711) (lf 2056437) (lf 1135030260728823904)) (node (node (lf 95119098552453) (lf 114361021104176) (lf 95119098552453) (lf 95119098552453)) (lf 6376104027) (lf 141304358887615) (lf 15034024032)) (node (lf 7449485359) (lf 53332689952801) (lf 3326223) (lf 8265096202707324796972))))) (node (node (node (node (node (lf 286725) (lf 9150539925943575281722) (lf 286725) (lf 286725)) (lf 130854635831471) (lf 70925010313249) (lf 3162395)) (node (node (lf 94567463469188) (lf 8781541966586139164680) (lf 94567463469188) (lf 94567463469188)) (lf 12819325087) (lf 13429788193594314358828) (lf 3309935)) (node (node (lf 990879889489084556) (lf 9445804899425009385484) (lf 990879889489084556) (lf 990879889489084556)) (lf 647239) (lf 1859795) (lf 86871619387416)) (node (node (lf 8412526040113757855906) (lf 8781650074967428808752) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 14832853203) (lf 1153061709118554334) (lf 123159664394326))) (node (node (node (lf 1335435) (lf 9150548947436481200212) (lf 1335435) (lf 1335435)) (lf 132504104607913) (lf 1013431976714698912) (lf 3211569)) (node (node (lf 10268893331) (lf 9445795890026731372552) (lf 10268893331) (lf 10268893331)) (lf 869299194036617376) (lf 1957999) (lf 3408255)) (node (node (lf 855771900802187414) (lf 8191345245313766752282) (lf 855771900802187414) (lf 855771900802187414)) (lf 184725470445649) (lf 16443547829) (lf 102265050841116)) (node (node (lf 1384489) (lf 8781587036667273412678) (lf 1384489) (lf 1384489)) (lf 12839492374438441811996) (lf 70926889590897) (lf 8264843990133075312664))) (node (node (node (lf 1105927) (lf 8707493781512778776584) (lf 1105927) (lf 1105927)) (lf 4362543157) (lf 130307497681061) (lf 3227975)) (node (node (lf 828750302635278472) (lf 8117306059743079727116) (lf 828750302635278472) (lf 828750302635278472)) (lf 127007486189767) (lf 1974385) (lf 17046790270)) (node (node (lf 10625756967207516209176) (lf 1310752) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 1744981) (lf 17114816731) (lf 95668786282536)) (node (node (lf 1342130966160048162) (lf 8191345275000580702288) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 53332690001951) (lf 141303419248833) (lf 9150539907251877609496))) (node (node (node (lf 110512261243017) (lf 9445471630853560107016) (lf 110512261243017) (lf 110512261243017)) (lf 16711622809) (lf 130857387475110) (lf 3277149)) (node (node (lf 1286173) (lf 114358605185036) (lf 1286173) (lf 1286173)) (lf 876623) (lf 141303419363505) (lf 1144001176099864606)) (node (node (lf 6644080675) (lf 8781587017975575740452) (lf 6644080675) (lf 6644080675)) (lf 5839167513) (lf 1153060609606975724) (lf 123157382692916)) (node (node (lf 130304007577741) (lf 140752253354076) (lf 130304007577741) (lf 130304007577741)) (lf 9371954918371161129118) (lf 3178765) (lf 1008916278968844328)))) (node (node (node (node (lf 286739) (lf 9371954901322555981888) (lf 286739) (lf 286739)) (lf 35737416622121) (lf 70925010214945) (lf 3211553)) (node (node (lf 148439304618014) (lf 8191345235418162102280) (lf 148439304618014) (lf 148439304618014)) (lf 17114325151) (lf 139104127639781) (lf 3252619)) (node (node (lf 120957017759884) (lf 7674638252865355120666) (lf 120957017759884) (lf 120957017759884)) (lf 14027448519) (lf 8121131109) (lf 98966247473176)) (node (node (lf 8412526040113757855876) (lf 8781713125362212110384) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 16846151899) (lf 1148555359906676926) (lf 136354475212896))) (node (node (node (lf 872488965) (lf 9298240000213807661152) (lf 872488965) (lf 872488965)) (lf 1387172460663054372) (lf 6913040483) (lf 3359031)) (node (node (lf 10671546515) (lf 84671790792716) (lf 10671546515) (lf 10671546515)) (lf 9445602264933327044768) (lf 132507192090855) (lf 11275427880)) (node (node (lf 999903581552459926) (lf 9445723842328297963546) (lf 999903581552459926) (lf 999903581552459926)) (lf 1080987069898670280) (lf 17181909236) (lf 123155772080156)) (node (node (lf 92919941079177) (lf 8781641079862801956934) (lf 92919941079177) (lf 92919941079177)) (lf 139103053766869) (lf 70926621089889) (lf 7895918115857467949080))) (node (node (node (lf 581639) (lf 8117261021547782684680) (lf 581639) (lf 581639)) (lf 8120705081) (lf 15906676901) (lf 3244363)) (node (node (lf 828750302635278472) (lf 96766418878476) (lf 828750302635278472) (lf 828750302635278472)) (lf 127008023044231) (lf 70926084202577) (lf 109961364463640)) (node (node (lf 123705863954585) (lf 122056528871456) (lf 123705863954585) (lf 123705863954585)) (lf 134155184283858) (lf 9372081034554964132026) (lf 131952670539816)) (node (node (lf 3288703013) (lf 122059750096976) (lf 3288703013) (lf 3288703013)) (lf 105784551419033653416149022) (lf 9482770506746634698944) (lf 900806797361922076))) (node (node (node (lf 7379454317793297612932) (lf 8191147077034557440008) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 16778772667) (lf 909419) (lf 3318163)) (node (node (lf 1946378253) (lf 120955675049996) (lf 1946378253) (lf 1946378253)) (lf 1925327) (lf 132507057660081) (lf 1035922481624170540)) (node (node (lf 1351717) (lf 140749300564016) (lf 1351717) (lf 1351717)) (lf 8120967253) (lf 1153060609204256988) (lf 13423345728)) (node (node (lf 1062946280693858444) (lf 130856782774366) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 6510338141) (lf 3293453) (lf 8265105207707556298792)))) (node (node (node (node (lf 1106053) (lf 9298276011418640646208) (lf 1106053) (lf 1106053)) (lf 11216124826914795126824) (lf 141302345490641) (lf 3309861)) (node (node (lf 10403111059) (lf 9445723832432693313544) (lf 10403111059) (lf 10403111059)) (lf 11806492703664705568800) (lf 132507057823917) (lf 3187075)) (node (node (lf 4228128799) (lf 8781442897289941483546) (lf 4228128799) (lf 4228128799)) (lf 16040714439) (lf 16980582645) (lf 125354526933016)) (node (node (lf 11342766243) (lf 1704016) (lf 11342766243) (lf 11342766243)) (lf 9224371956933029675162) (lf 70927023841377) (lf 136355548954736))) (node (node (node (lf 2483134469) (lf 9372063014101892137072) (lf 2483134469) (lf 2483134469)) (lf 1396149973103722518) (lf 15772475619) (lf 3391803)) (node (node (lf 14429642887) (lf 8707556834106585333772) (lf 14429642887) (lf 14429642887)) (lf 15302557896) (lf 140203773485287) (lf 12483387450)) (node (node (lf 53328528793629) (lf 129752707727386) (lf 53328528793629) (lf 53328528793629)) (lf 131956429430984) (lf 17181909176) (lf 138548935098396)) (node (node (lf 101716168319113) (lf 8781650087062056714310) (lf 101716168319113) (lf 101716168319113)) (lf 139103322218653) (lf 141304359002353) (lf 9150359763266782461976))) (node (node (node (lf 13355901063) (lf 8781343808202534502408) (lf 13355901063) (lf 13355901063)) (lf 12416622761) (lf 1612349146651181094) (lf 3211601)) (node (node (lf 10404368998033204142098) (lf 120955675049996) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1035945575462789254) (lf 70926084186161) (lf 109961632899100)) (node (node (lf 123708011454621) (lf 8707655926492527198244) (lf 123708011454621) (lf 123708011454621)) (lf 118211661586583) (lf 14020102025499227619420) (lf 116559775957036)) (node (node (lf 7315234853) (lf 130855843250256) (lf 7315234853) (lf 7315234853)) (lf 123710025162911) (lf 3318163) (lf 6420223629252828135454))) (node (node (node (lf 1269899) (lf 108860778528776) (lf 1269899) (lf 1269899)) (lf 4228341791) (lf 16040943843) (lf 3178861)) (node (node (lf 6241394717) (lf 122055186694156) (lf 6241394717) (lf 6241394717)) (lf 128657491869834) (lf 1153054011731607728) (lf 1144019867797536832)) (node (node (lf 95119098552483) (lf 8707755012281399296048) (lf 95119098552483) (lf 95119098552483)) (lf 1549291054145634328) (lf 141304358985967) (lf 138551351017536)) (node (node (lf 1433647) (lf 130857722298476) (lf 1433647) (lf 1433647)) (lf 8657838175) (lf 3244303) (lf 963880282963492908)))) (node (node (node (node (lf 1138823) (lf 1117015866312949856) (lf 1138823) (lf 1138823)) (lf 132503030849709) (lf 123709890896033) (lf 3260715)) (node (node (lf 10182981059645553180690) (lf 129751499767816) (lf 10182981059645553180690) (lf 10182981059645553180690)) (lf 106115288670369) (lf 1080994218402152620) (lf 3416479)) (node (node (lf 105014166282395) (lf 130852219371546) (lf 105014166282395) (lf 105014166282395)) (lf 184724396580942) (lf 16980549861) (lf 86871887822876)) (node (node (lf 11745419427) (lf 1949806) (lf 11745419427) (lf 11745419427)) (lf 12839492374438441861204) (lf 70927023808577) (lf 139654620758136))) (node (node (node (lf 1122437) (lf 7305541231908302716936) (lf 1122437) (lf 1122437)) (lf 1564839) (lf 1876069) (lf 3522881)) (node (node (lf 204809) (lf 8191075021639542636556) (lf 204809) (lf 204809)) (lf 15302557828) (lf 8855513644349823500462) (lf 15033524320)) (node (node (lf 35736342732825) (lf 9445804907121590779930) (lf 35736342732825) (lf 35736342732825)) (lf 14698602707) (lf 16980599019) (lf 117658348077086)) (node (node (lf 828755251310133384) (lf 140750776959046) (lf 828755251310133384) (lf 828755251310133384)) (lf 1135030266232520860) (lf 141304358772929) (lf 1008916277895102488))) (node (node (node (lf 1188963496369373188) (lf 6493992579054663139336) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 12953526425) (lf 131407143297191) (lf 3227993)) (node (node (lf 8043492070650799079562) (lf 108861046964236) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 114912455614601) (lf 141303419363565) (lf 864777999202385950)) (node (node (lf 1008911880453079196) (lf 130852890460196) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 118211594469526) (lf 141304224719085) (lf 136350985551916)) (node (node (lf 59926672416781) (lf 8781650099156684619868) (lf 59926672416781) (lf 59926672416781)) (lf 140202699579551) (lf 3227913) (lf 9150539910550412492830))) (node (node (node (lf 147337511141389) (lf 8117459179931387346952) (lf 147337511141389) (lf 147337511141389)) (lf 12953575599) (lf 68727060930667) (lf 3342701)) (node (node (lf 121506840682651) (lf 130851279847436) (lf 121506840682651) (lf 121506840682651)) (lf 7449747535) (lf 2007267) (lf 1135043454868357240)) (node (node (lf 125905692598437) (lf 8781587024572645507120) (lf 125905692598437) (lf 125905692598437)) (lf 8255152219) (lf 141304358756543) (lf 16644636792)) (node (lf 909359) (lf 6510321745) (lf 3195157) (lf 9150539918246993887276))))) (node (node (node (node (node (lf 548869) (lf 1117002671636545600) (lf 548869) (lf 548869)) (lf 1071961176731410598) (lf 8657838161) (lf 3195163)) (node (node (lf 148437157003270) (lf 9445624753240890982408) (lf 148437157003270) (lf 148437157003270)) (lf 17114325179) (lf 132507057873125) (lf 3342703)) (node (node (lf 120957017759898) (lf 87971265249306) (lf 120957017759898) (lf 120957017759898)) (lf 7449862223) (lf 137455329886418) (lf 92369177608216)) (node (node (lf 8412490009117514285188) (lf 129754184122416) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 16846135515) (lf 1153061709118554302) (lf 139652339056726))) (node (node (node (lf 1335443) (lf 9150593983432754987092) (lf 1335443) (lf 1335443)) (lf 1080961229026328744) (lf 1153045214564941984) (lf 3260721)) (node (node (lf 10671562903) (lf 9445804897225986129928) (lf 10671562903) (lf 10671562903)) (lf 1153027620231119024) (lf 62129856897071) (lf 10201686040)) (node (node (lf 999887088878043286) (lf 120956614574106) (lf 999887088878043286) (lf 999887088878043286)) (lf 132505178595529) (lf 16443416757) (lf 105563585773596)) (node (node (lf 26940786647049) (lf 8191345269503022563398) (lf 26940786647049) (lf 26940786647049)) (lf 123709890978005) (lf 70926889590881) (lf 6346391613663047041048))) (node (node (node (lf 73735) (lf 8781280757807751200776) (lf 73735) (lf 73735)) (lf 3825639465) (lf 15369789605) (lf 3260743)) (node (node (lf 87971199107208) (lf 8707601870102859120652) (lf 87971199107208) (lf 87971199107208)) (lf 127008023060679) (lf 70926084202605) (lf 702645114081869848)) (node (node (lf 88521357631641) (lf 108862389141536) (lf 88521357631641) (lf 88521357631641)) (lf 761941) (lf 17114816699) (lf 102265856147496)) (node (node (lf 1342130966965370924) (lf 120960238452816) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 69825498701855) (lf 9482770506747171700960) (lf 8265105198911463276568))) (node (node (node (lf 756688309476966532) (lf 7305703361494888349704) (lf 756688309476966532) (lf 756688309476966532)) (lf 1531963) (lf 1925227) (lf 3342685)) (node (node (lf 2214830107) (lf 8707800028486463782924) (lf 2214830107) (lf 2214830107)) (lf 876635) (lf 132507191877809) (lf 783720902490964012)) (node (node (lf 11208532131) (lf 8781641061171104284708) (lf 11208532131) (lf 11208532131)) (lf 8120967255) (lf 1153060609606975708) (lf 116560715481146)) (node (node (lf 130303739076749) (lf 8781713149551467921500) (lf 130303739076749) (lf 130303739076749)) (lf 9371954918370892693662) (lf 3195149) (lf 7896161319033439420456)))) (node (node (node (node (lf 548883) (lf 9150666030031676768320) (lf 548883) (lf 548883)) (lf 62125695688745) (lf 123710025212113) (lf 3244321)) (node (node (lf 1216014783430770694) (lf 120955406614536) (lf 1216014783430770694) (lf 1216014783430770694)) (lf 1581121) (lf 130307900350637) (lf 3408249)) (node (node (lf 1302559) (lf 8117360110635189665818) (lf 1302559) (lf 1302559)) (lf 14966989007) (lf 8121131061) (lf 13423018008)) (node (node (lf 3154452519) (lf 120959567364166) (lf 3154452519) (lf 3154452519)) (lf 14967070875) (lf 2105473) (lf 138553498501216))) (node (node (node (lf 73733) (lf 9372026976508780085344) (lf 73733) (lf 73733)) (lf 12349513892) (lf 15504023779) (lf 3424567)) (node (node (lf 14429642899) (lf 7305604284502109274124) (lf 14429642899) (lf 14429642899)) (lf 1153027619828400288) (lf 132507192090799) (lf 11543863340)) (node (node (lf 1318945) (lf 122056126218266) (lf 1318945) (lf 1318945)) (lf 123159329751240) (lf 140754200461496) (lf 125354795368476)) (node (node (lf 97318121824393) (lf 9445723866517553774662) (lf 97318121824393) (lf 97318121824393)) (lf 121510733455517) (lf 70926621089857) (lf 9150296712871999160344))) (node (node (node (lf 10134560903) (lf 8191047997842755108872) (lf 10134560903) (lf 10134560903)) (lf 3825541145) (lf 16443547813) (lf 3260747)) (node (node (lf 101165808427144) (lf 8707655913298387664908) (lf 101165808427144) (lf 101165808427144)) (lf 1035945575865450695) (lf 70926084202545) (lf 1008889888743620632)) (node (node (lf 123708011454623) (lf 9445804910420125663264) (lf 123708011454623) (lf 123708011454623)) (lf 1761367) (lf 2072701) (lf 136350717116456)) (node (node (lf 3288702989) (lf 8781650092559614853200) (lf 3288702989) (lf 3288702989)) (lf 123710025195735) (lf 9482770504547611443392) (lf 8264852999531353325596))) (node (node (node (lf 900812294652502150) (lf 96766150443016) (lf 900812294652502150) (lf 900812294652502150)) (lf 137451705688218) (lf 16040960235) (lf 3424613)) (node (node (lf 6241361947) (lf 8707854071681992327180) (lf 6241361947) (lf 6241361947)) (lf 1695883) (lf 141303419117745) (lf 1008911878976176192)) (node (node (lf 55528894308389) (lf 7674737344151785357360) (lf 55528894308389) (lf 55528894308389)) (lf 6510256153) (lf 2089087) (lf 123158187999296)) (node (node (lf 129754184654988) (lf 140752387571806) (lf 129754184654988) (lf 129754184654988)) (lf 70925010329693) (lf 3326221) (lf 9150548923247225389096)))) (node (node (node (node (lf 1138821) (lf 9372062987713613070400) (lf 1138821) (lf 1138821)) (lf 11216124835161333678124) (lf 123710025113761) (lf 3375401)) (node (node (lf 14161240211) (lf 122054918258696) (lf 14161240211) (lf 14161240211)) (lf 106115691323553) (lf 139104396091565) (lf 3219847)) (node (node (lf 6375612447) (lf 108861986488346) (lf 6375612447) (lf 6375612447)) (lf 16040845519) (lf 16712114405) (lf 131951596797976)) (node (node (lf 11745435815) (lf 1802332) (lf 11745435815) (lf 11745435815)) (lf 1810525) (lf 70927023841345) (lf 138554572243056))) (node (node (node (lf 303109) (lf 9372081028500401651824) (lf 303109) (lf 303109)) (lf 1564857) (lf 15504007331) (lf 3522875)) (node (node (lf 1253401) (lf 8781343810401557757964) (lf 1253401) (lf 1253401)) (lf 14228717700) (lf 140203773485231) (lf 12886040640)) (node (node (lf 35736342749209) (lf 130852219371546) (lf 35736342749209) (lf 35736342749209)) (lf 14430150867) (lf 8523849851) (lf 139648446742556)) (node (node (lf 101716705222793) (lf 9445732873716808532038) (lf 101716705222793) (lf 101716705222793)) (lf 139103053717661) (lf 141304359002337) (lf 900815593186639896))) (node (node (node (lf 13356032135) (lf 9445426594857286320136) (lf 13356032135) (lf 13356032135)) (lf 12416622745) (lf 1612345298024710182) (lf 3244369)) (node (node (lf 120407194837147) (lf 1146892) (lf 120407194837147) (lf 120407194837147)) (lf 1035945575865442438) (lf 62129722499121) (lf 954848892238331932)) (node (node (lf 123708011454617) (lf 108862657576996) (lf 123708011454617) (lf 123708011454617)) (lf 122609976533143) (lf 141304224768237) (lf 117659287601196)) (node (node (lf 7315234829) (lf 140751448047696) (lf 7315234829) (lf 7315234829)) (lf 140202833862815) (lf 3326211) (lf 7822176178857304195102))) (node (node (node (lf 1155085) (lf 120955406614536) (lf 1155085) (lf 1155085)) (lf 4228243487) (lf 16846282987) (lf 3195245)) (node (node (lf 51129505521677) (lf 8707863078881247084556) (lf 51129505521677) (lf 51129505521677)) (lf 1695823) (lf 1153054011597390000) (lf 123158725222496)) (node (node (lf 125905424130211) (lf 8781541988576371720240) (lf 125905424130211) (lf 125905424130211)) (lf 12691900407449786155032) (lf 141304358985951) (lf 139650862661696)) (node (node (lf 401455) (lf 140753327095916) (lf 401455) (lf 401455)) (lf 6510338081) (lf 3260687) (lf 1008916279237279788)))) (node (node (node (node (lf 1204359) (lf 1135030264822464608) (lf 1204359) (lf 1204359)) (lf 106114751766697) (lf 141302345474209) (lf 3309867)) (node (node (lf 10182981059645553180676) (lf 130851011411976) (lf 10182981059645553180676) (lf 10182981059645553180676)) (lf 141300197695665) (lf 1135039063399415980) (lf 3441021)) (node (node (lf 122606352326811) (lf 8707755000186771390490) (lf 122606352326811) (lf 122606352326811)) (lf 184725470322766) (lf 16980549845) (lf 92369446043676)) (node (node (lf 15503515811) (lf 2097280) (lf 15503515811) (lf 15503515811)) (lf 12839366271999406669852) (lf 70927023743073) (lf 139654889193596))) (node (node (node (lf 11074117765) (lf 8117197971152999383048) (lf 11074117765) (lf 11074117765)) (lf 1564823) (lf 1603340847750594596) (lf 3547567)) (node (node (lf 2214797321) (lf 87970325725196) (lf 2214797321) (lf 2214797321)) (lf 1630279) (lf 9372026984762365821102) (lf 16107266160)) (node (node (lf 53330676293657) (lf 96767761055776) (lf 53330676293657) (lf 53330676293657)) (lf 14430134419) (lf 16980599003) (lf 123155906297886)) (node (node (lf 828759099802173576) (lf 8781713137456840015942) (lf 828759099802173576) (lf 828759099802173576)) (lf 1135028616763703452) (lf 141304224751841) (lf 1117002668952191000))) (node (node (node (lf 1188972292462395396) (lf 90169080578056) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 16711688377) (lf 130857387704518) (lf 3277145)) (node (node (lf 8043618172539944263818) (lf 8707754992490189996044) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 14027399305) (lf 132507192107217) (lf 109961767116830)) (node (node (lf 1008911880453079192) (lf 8191246171619522560036) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 122060220711062) (lf 141304224653533) (lf 105564793733166)) (node (node (lf 59926403915789) (lf 9445732885811436437596) (lf 59926403915789) (lf 59926403915789)) (lf 9371954918371161194702) (lf 3260681) (lf 8412724190796216795166))) (node (node (node (lf 1206988891270258692) (lf 8191246156226359771144) (lf 1206988891270258692) (lf 1206988891270258692)) (lf 12953575583) (lf 13429734148749317144620) (lf 3162479)) (node (node (lf 121506572230797) (lf 140746884644876) (lf 121506572230797) (lf 121506572230797)) (lf 663631) (lf 2007251) (lf 1144050654123114616)) (node (node (lf 125905424130181) (lf 120958090969136) (lf 125905424130181) (lf 125905424130181)) (lf 6241869851) (lf 140204578824415) (lf 17047289982)) (node (lf 131404458762415) (lf 8657838173) (lf 3227925) (lf 9150593961442522431532))))))
set_option maxRecDepth 524288 in
private def p18878 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ec2f386970bb601721ebc65105d10f5603d83b5863a04fe2f786390cb504f6142826a82731a342ee41358d82169c35e412984fa08040d084b8824b04e43618129025e0aac09a8129025e16e409286ba826b04e43618135025204bc2e0863b0d5504d6094812f151604f43548135026215cc35e86a70822097431a413d951604a409c813d025e049436185b9055504f609481390dfe1b0a092c2f305de0f9409283de82771a5c33b4129825204ec09e812f00ea0bcc09382ef07be02cc54486bd0d6e04fc06486a6827b04e4361813d027601d4097812707aa2a2409483b512da16fc36085c30d4d0ed62c7853114dd04f654b813b825204e4097807500e604f41da83d70de604ec36e43d792da04e4362859d026e1b0436586c2876b04f44b6812905e60bbc1f28a8b0dc21b742d186e4827b04a417982ef0d4a04bc03a80730d7604cc208810482531b3c09c812f027a0f5c09486c30b6e0ed2094c12f027a0f5c09c81290b6e105454586e2825304e4361896d0d9604a453686c082772a2c1da840f0ae604143694129827204bc03a83dd0b6a16ec37986fb02761b4409486e28d9f04f409783d7026e1ada1eec12f07ba0f5c09c86c3151e0ed609783b508550f764b6840b07ba1bba365c2650a611a961f286ba824b01d413f80b302491a8e35186ef14e21b3a351c6a314e61b2a351c13f14c104f61ee86b6827304f435e86a30d4a04e435346a58d761a8c09e812f0d491aee0978075024e2a3209cc12f00ea04e4355827f024a02cc1b486ba8d4b09740648025002e007417780ab0f911a8e09e812f0d7a1adc351813f15121a9c29bc0a7019104f629b813d0d6d14de29b812f055518d6156823f0191170e1b586ba8a6f04f429b86b68ae701d40398a91115603dc48745378b7a163c2e1812f00ea01cc35586c5022e2a2c13c8537082215cc352869d0c6a042434586a90d6a2a6606882688b8704f40978075024e0f5454c86bb0d6e09fc2e181250d82029c1b586a6953304bc09e863b0d6d2a2603a8a7d847608dc092463b80ea29f209ec63b151204bc03a80730d562a5c353813d02121aa254bc075025e2a560538125152708dc0644a9181d203ac465463b95120a3c097807500e6043c0828132852718ec1494a8f86561ae2544ca89151e10444b681370b521fa43604a8f95122a363558a8b80ea045c0888910951304bc03a83d7024e10444b685970d892a1e131852e950b0e0408c80d4950705541554a818bca1a543028a7f8126035253ec27f055a08ec0924a7b9412179253cc5190a5929de19b835c94eb191434685f48c7b18f431f86a087bb04bc03a8025002e007417786a3024e0f7414681250f921af409f86a68d471aac09d86bc826f1aac09b86a68c671a8c3194a7382761b22538c137027e1b82368c6fb027e1b4245ec28904010ed61da81338d5204cc35548a980ea01cc45e8119115129be35b86c10b3a1b1252dc2630a61140e28185668c5b0a2c25e46178a3a296a0d4c1a9046a18b430b4a6d8d6e16bc35f4a6b8a761612099c1330d6d1bfe1da81550dfd29a612985210461299e2d286c287af01d41eb812694cb01cc11181ef00e6009400b8223092a06240f446918d261a42531c51d0acd298609c86dc8d1701d43454a5f8a76159252ec2530461296e24985648c5718ac3474129814e0a340924127824e08fc0944a598282179c52bc6970c19295629085668d1709ec13546738d1619ca4aac51b04b214ba467c42f08c518ee31d862b8d3a18aa37fc07500e6041237ec1d303aa233a378c6fd0dfe165c37847b592aa075c46042058a76161a101c203047a08123d8c7b506da1ec20d1c1670345180634186008adb0e2406e45698ada13ec2b44a538a8209c2528c0ab149f0cdc1ad4a4d8a3a15ac525c50108a120d628f856a855f067c21b8460819f13ec281834c818f033c11d80c685570abc11b82aa9067098c28c8532837b08dc11e81bc901f203c41985971069292608080410105291e13081be948b0334091824285330a7c14c8242810b01cc0f3803f0109290e12d81bf148308f41534a3f84be14d23f8c04105711fbe039804101091fb613185348fd7078404241c18af2105425f82f107bd066e0cd8464837706ec11c81c08f97098c29947c9814e02941f087c585e600a23e1c7c30f8a1f241b087ca8fd3099429a47e784ca14ca3e3c7c70fde1fc41b087ea8f8f1f1c3f683630fd11f1e1b3836d0fcd1f0e3e087c706c61f0a3e0c36706da1f0251ec1a1147710bc2304a398a2e14b251bc2150bce1a5c3124a3580e6021230cc6950c3128ce07283be8ccb17ac30fc6830cc917562ea861e946313b419946158cda1852517c38b0a0d28b626f846f0939186e34b861a945707ec0454a2981162816502861a944f0e3c17a41f988da07e40e245318a2a14c2512c2610371190634a86409447132c23f4a2188d611fa316c6a30c59287e0d9806a943b02e40a04a1b8c321a542f24a19809a022a50bc4df142b0c441984a138116284617281c4941f1794506c6950be1282e060824294131a543024a078c0e281634b85f2940719ec33685ec94030c5c260426f8336090a0bfc2870a8e09ba0bbc17702fe00a24ffc26101560d744fd80cb0626014c03282d293fb066c23049fb81560d6a0bdc42d08a905d60ba817b0051) (ReplayFast.packedGroup 6 0xf45a54a458abe126a35dc5ed0bca17545068a448d370b6c22686508183138418a846f00a600f416d8b4b056e01ac16880c30182294435d858303fe12fa0d7c053007a0b6c5a58651056e01ac22181af08c21a6a5b1c9d10be62b6403e4b6184aa149c1184b5f83ca1fba586c043089a0af22c6c53b0b1919ce1858b0c846b19cc11a4b5d89c212725adc03914692cce1858b3296b3149c2e14b5786f60e7a505c0c314152d061bd8b4096ab17bc03c469b8d360b525a9c3cd0cd719ac3234b518892128428f82bc969f147c2b34b4d89420edc15e41e1807e07840404b4b85b6014c0344b498af20f7a058c09301de0352056c0ad016200a25a3ca0d0111182630485f70111120e2a78482968b154426a84849687058c0e24b4187da0e7a59fc317144d2cf615b8b3b8a461142349c2f10d252ce62a884d509012cde52882d0802307440fb80110be6022a008c61b08d607dc008862e8baf11ac0b185d707ad28a62ec86410581071e0fb8a29038d2cd602080829667011c5154b318b1a1722597c2a302bd2cb60fe81c4810f07dc0434b2b854613941154b2985ce0e82593c447089e141a592c5790b992c8e2bd8b21818206da57bc03d00a62bda58fc0f900f92c761a383a49637011c02e418f852e063a58cc02d00f12c5e1a88a88802300440e24b15808e0222589c1dd0dfd2c460ee8b04961f0c541684b0d808e2c2e0fe808a9613011c0454b078be62b64582c03300f5071e23581f7038d2c0e2a3828704d92c060fd8a1895ff04645428afd80120222552c46903f612aa54ec41307060c5c1f241b7835e06dc1214a89809a0b0252fc043030d2916045800b038927fe50689d183ee28624d0ca0d0fd7011c3e0c1f701151b9618b8a5e8d3b029c522469b866e27fa34bc2f9063d070618b81c08d2b0c4454445bf862e16fa349c3170dc91a3618b8a9c8d07073437e467f80e61faa337c3730f810b0e15882c285830ac4160465f93420be4552463f862e274231bc63f0c6d174e34985d28c731a4c33745d78c72175a310c6390c41180e31c86028bf718e42fd462f8d2e18ba009c6970025197634e869a8c9f1a0c32f464d8d1a1972322c68d0c89192e34a867e85d3193c17446318c9a0ba2317c64b05d108d631882348ba718bc11a40138ba6004a2ebc5d700252bee03a812695f303ec0414a19860a28622f8c33f0be115b603a856c81bf01d406f40db80ea036a070c07501c1038e03a80e281bb01d406e408180e60202041c073010519ae341866a95ef0b6c0354af5817a06a6016804700ba06a42ed4af380860d2c578c44f05792bbe18a82f495870e1c5614ae9818606dc033468586a20ba4160864b0d2e190a336c66d0d0918ee17082b88bcf11ac0eb863a853b15c425541a98d2e179a0c7c29d15d1028602682b10bb617cc321805d00be022404582c1014209dc0c781a88bcf179c5764ae9809e2ba2576c1d700f52bae14b81ff04552ba602882428e0301cc380424f88d212aa0d4c6f300ba093c0d44ae7862e0f82545c3170706104c1f04071805e01c2080c07302022a2a572c36500b92b8e05e865b00ba178e31c85e295c301e42f386970bb601c605e805c80df01bc00a807095bf106c1994add817e10040a2418d80922b3a0c2c18d00360612561c3850a0d26864d083010606273a52bc4d71371181e34b86068c232b0c308466194ae19824a0c941117622b407588d49283250407480f7123125064a080f1120d2b6e2ed8ad98d2e179a56bc02f159d2b5602182b895a715142c44ad18bce1a5c2ed8acf817e01723b7c7770ede166c3b94ac995922642338c6930ce12b360ae815b04ba0a9a565c3370a0d2b2617c8994958f00840c14ac5887a11fa561c6830bbd2b061a3839e957f298432a46778cee1a5c32a45bf882a16fa55ec25d15770a9411f80ca8bfb1a5c2fe4ab9847e0a9255bc34b06922a9a55ac04305792ace1dc834b15630d245544aaf8176026a556c3df01660d72555c033005e20f22ffc68d0bfd181630286950c15184e31c861295530bd4553c47708ea141a4d0caa5134a0c1c4d04aa585fa0bec4da4aa383a2120252fc38313a2297c1f24aa180ea0bd254fc41d065d29260398a488dcb10643724a9d8b060f9254dc03b018606d40384a97883a2a4616f832e951f082c10181f70ea52a362bc84be8a8315041364a8b8072020a544c4210b7d2a06210833294e700bc02e45ef8c7217ba538c2e314fd29b6341861094c31a5c3304a0387060f924e8c3830af210441f249cb881a0c923e4c40706491c0608080828dff00b403d46fb8c52196237ac2e50db91bce016805e8de303a454086a48c131a0c30446ef89ca12fa372c57907c91b8e01e806c8dc3014c16d82d28dbb1b4403d46d385360a8412146d194061202314c66d0c511b3e32d8667063a1b2e171839e8d8b1b1436583f307fa277a365c6c513960fb44e846c587ea101c1ff89c48d7709bc12182d305aa0654177831300520cfc1ad46a5806603cc03c467b80d601a413080c88ca300f415c463b806601fc501847e87cf19b433d42bb80860aea066c26101990f8e1f382eb07c518d617682f107c117c6057835a8bbb098c0df45c384ae08c209ec075027916fe27183328b771bc42dd86f30b221bd22ddc59d0b521c022dac05d0ae717c434a85d887bb)) (q (ReplayFast.packedGroup 6 0xc7a5c3c04d141a19045c3808a97db2c5c0268bed0c9132961bf80eb01a9328e203831c98af0b6415a4a898c8228340268a8901120d3c62b4ca1881e0cba64fc1dd00f5322e1488c8a993b110c2248c9b95860ee264cc2d9056d325e03482d10cf702ac33d4c9587422d565aa86669927025c1a14c91882a13a41964c8f8a3e0d32600c383082230021cfc39f00f932360168c1a95b700cc03c813f0d2d1ffe0238ada8ff7010415e43718ffe0dc43fd4c8b88160512644c31d03962fda643c3b500f132160238070990709741544c818e661ca41b1872a9837011c17f8c1b00b92eee00a8bba98ff0bf4268831e98fb011c1eec02d07b931ee399836d0e5931e617c8c7788120c7263ac02703110fee1fd831c98e72eec0334c71807a0af2637c34f18db0c145444c6b85fe0c7258ac11916292fce1ae8bf306b531a60f18c3298cf011c60b805e825b075c4cd40a985f60fcc18e40a7814e04b2052c0a9014a00a2632c2ff0115318e17f85b5808e16d40454aff941228341848afe98c31374619481b808e013441e4819815e00a23abc7590eae0d9c3ae47bf9032206c3de83670f7d206e1b583691039206640c87bb06e6206a191c3f305f60c8a62fc2ff063d076e0ee81db11852f7e1788a8589ba126a414c50f17bd209e3198698904b013402388669047011c02f47c380aa0b4a0d7c1af0cdf281c54243658f8619bc411836906ca209a411c82506de20a2337c3710cde0dac4114c5d8622138c1964c5b868e199262cc4d706412d1e0238b470bc91bbe2bc86ee98af043c1f0466581f2310c1cfc665073d315632a8c52858701341614c5387fa0c72538c0e714e12f5601c8bd48da31b4403f4c5181fa15b2627c38f023e0f82058c37f016131361a38b40989704fc1904c4988d60722623c655188b2b64621c03301f201e2620c049058130fe2c58585046e13ec2974c3d871e037a29fc53d0a7e0bd261dc5cf0b9a14543e54c39883a0cca61bc4d70d2d30d617f831f1812022a619c46f093d30c629d8588985f0e0c616c31705e930ae01a81df00f528062bc8a00985311bc24d4c2781fa0e241dd4c2588222d225cecb9d0ca9308e2f786ce984300b460fc0f700f1302e0168c0a983b0be4204818d1837300c18e4c19827201c25a4c3171691305e5a385d881a7186c56c846b03ae18bc03e807b01a600140e44c158c3e0e725c6c4a3093a14f45c64c1394d206121b0c03301da024c03c85e50bd219042ff82c106c20da404d42e996820dec1744c0b80f62b646058655063930461dc8c0f88e611c41a58c0d8692141a605c0490bca17a4320813918152b8e0178ae2981701741b482c0981317ec32d45d781260dfc2eb4c0788060c72602c6530635300e2f1865a802702440094adb805a2b6a600c55f077105c60b1817097ff191432b4bfd957e0e925fdc13b08fd2fe634b8bf7827e01ea311ca0d0c4510ce219842f00520b5416983130be12fa60058be897eb0c4c5284bf386260b4a0e3c1d1060a071a5bfc46f097d0f5e2fd83d694530b843f84227806228a20d2c1a5044d0c0e1818b7e97e30e341c58bce833b06740b54bef809a0c1404446318c8a18c25f6c5fb17512f2e05f8bca97d70c54554408d83f602325f4c46b03a207125f3c46b03891506070854101b92f9601c8bd894570c2c5154be38aa210141d24be1941a2f725efc2490a552f760fe8a1897b70ef41dd851f0a7a141a2a3c09317810a1e2a382870b0d0a161c4812b050a03825ecc0ff01052f5e32e855297ab079451a46478c9e191a5e9c0cf08f12ece08b83f117652f461c98391179f110c224850685d3187c1744bcd96ae2ea42fd8666959f2cb45028a1894e300bc0238acf0bb617643038a0d14e10d861b082c09797011c5da467f81fe2cd221bc0410cfd067e0cf843702d52f26059835e944711a45114bc78a3a1142301c6030ccd2f1619f835c96af0fc45ab4a29831a0124180835114512f0e1c183b89783044c1c080d495b703cc56d8ace977f010c1c98391164e0af25decb8f05e918161bf811101aa18140a04ad1808e2b42304c37f0222182406a4bbb804206225dccaa7167d2abe1a38aae976f28140464bb5822e0fdc5d9cba91763050453685f6975f00ec0344ba986122ea25d6c0c70e0529c60888a7101112eae049809a9753045c0444ba7818e1c3a507c04d060a04440748089141e01e25d2c46f167f01d459f4541850a15025d1c44d16b92e8605f8b1a973f176c5cecad90d49284e0fb816314252e6e01c80828103079c01f8080973311bc5774b978c0217aa5cac1d900f52e4e28d8230835f0c2408c808c818303040d74b91883e0ef25c7c473171b11c42834b8b812603b45424b898306061c2258230970f0b0c0fa845309792e1601e844d03c606cc15e8185030e149c0108067018608c2331c6450cc52e0e1a882c09703074c596c46d02c62cb25bfc46d0c5d2df62b9805a96d30c245b44b7b804e061a5bcc44d15a9096612c823096ef0b0c53a8a1896eb2b645b9c1cf00f52dc61c8850696d7011c016830b16d52dbe2b08ac305e929fe0768a7e96db0124570c02d01f22b8256dcadb00f12d7623781e316b92dae0fe8b09017a16d25b4c119011119ce0e986ff0bca283433949ff93fe179231dc043089a18ea5b3c23d03712d961a887789697) (q (ReplayFast.packedGroup 6 0x2b8c18e4b8d971a15842514483887a120c1dc4d8f8c16050221ac43508c1117e0cd845f055e061a602c40318090f0612b83c09b0b13ac6c24d8d857e18ea6c5c54f074936262af8d189b0f01c46018cf09b0b157c2514d83958610441dc85cd069215dc2834d81981e126a6bfc3b7093535f620684cd064918c6158837b0c6233ba6bdc61b000a2f9a658c035196202a263cc6a515b2195463c4d7981f22c7c6bacd750bd535de218847909f6114263bcc7700f535ae0b7824898ef2b646b54b9d973a31da6bac61f1899246607689189ae7074c4ac450389fe140a6b8c26d01c5312e625807a92b7075c4ad448d891a0ee212ec25d019132960d881ab04852bf60888afd194933d602982dd19e935be17c831c9adb157c20f8d18841308e41044d55861e103c6aa4209846e08226b5c65518ed35a65688078834b0bfc0d24d678612305a4adc1d312b535960e9885e834b208c0d28b089ac7045c5f74d3588a634d26b0c281097d357e0878bee9abb286425382c2812f038404b8506964b03cc03f49cb88222c923b7c4d31395168e2b7876f0b3a168c3c64d5b872a0bd26acc2a309de08a21d1c61f07450b5602982d49aaf10741de4c17808e305a61cc311187135561c18a889aa7134c6a7431b880e134c18d4d51858e0d926a7c2ff17ed35362778d469a9707f435dc6bb00f535261c980e29a8f108419a4d3780f617b42f285d5141a34da6a2c5f50c8a2c5a69bcd370115350e11c80ca9a83106c62e42c180920b025e1c40f178534fe07680789a7b03a40a04a038826280a368c0f90aa21b4269dc2910289341e26a8d06946f28dc64f4d3984a6090a69bc00b17cd2dc605e80ef0135148620983830d190f065ac82310a420f02061c03b01862dc233bc67709092f063038bc08b8b1714155462794da189a2c5c2810b1534d60fa84ba9a67117416b4d3182d210ea551c46b154534be2bf854c9a5b15e420885ce8df7000c6524215863e1bec10a4d2b848208e406441b5836a06b412143cd86a20f32694c46b03aa2d0a693c4c91311349626889f4944307445104661828a19841d24d23812a038a1e6c11307020f32312c13b0c49348607f838901bd347e13f82a496f700645bd4d1d85e2127a4aec1d312b92fde5fb831e9a3703e44a54b5781ee2d5a68cc49b05e20ee25b8c1b500cd0e4e1c98b70860f312c03c429d860e0a7268bc42302b9182607586088c0b03ac3024a13839a284a5dbc1fd176d09362d4824c97db0c145f64aa585f2301a0e3c04d038d18ae2658aa4849309243154cd79472335a2bec4190af92c5e1828b169a2b13bc56f41c189c60702260c27f09810b0e18282c299230c3c6484d1380820ada543c0ab14ed145e28b8a869a230bb424f479f8f3a1ddc2d4879e9a1f0e245774d0d80a60b7450f4d0b861e105c5184d09871203f41de4d078522085a682c40918d518b631684b899b700ec66d4d03823a0a5c0ae4d01861a0b7454f49fd885e27f2300c6010bbe01c21ddc38308260eea590c2db0ca106de16f865080d3106c196404f809e01a4590806a809f01440278a0b036e01ba67fc0090c1a17f404d4cfd87ee0d4418083cc99f7103c1994a1f8076287a67cc2ff18a533de2048cb899eb0c3416841eb83d61fba64bc03900a60c3416e8c9697d30c4c17a4ae58ca6283432a861b03ee2fa43e042c195ca0b021d4c3a905e90fee17d83fa99e7011c5d4454781ce151a0f3c1e709412eae0738baa8e2b0dcc38a4aa986920e9c5544cf185fa132418f4c0b85f2302a0d2c1f5034933be0248906983330642f44c2387fa310c07c83471845315656c8c5499db0b64186833099d713b41984ce9807a0b6c15b4ce7834e073402380311426017a672c02d1741338e17f8c069427176450685db0c36284a508c1f714221f02670c30f066533760798bca997b107419a4c83808e33045154b83866e0d624b6c4e705be28524a1c30f197913060a58c828977130417684ba8c5733743158828920f0c045c1463d815603222aac9070232250a2a9c5390aa914ae03a807312811436286825184a214aa14ac2130b5e25b2126c24d0a1614e414a863d0aa5337e03a826b04e208dc27d853299bb143c1164cdb8366061a66cc5150a59334e03a8cd285070a0c25f4cd7804a005c4aa87ed03112d1e5a38b188baf00dc2eb4bb786162edc5964cb5861632d2634c4e118d1096628d82588d4704bc57d86a2970f0c145c34c3989ce30e266ac1d307a9334e141826a96c7073c5b14abb84ba054455d4cd18812134419247e78a321f9a103c1a1040d15f62be812307c9333e11f835a999b1fa43f6806e99972a24329424b842a092c10b4cc980662dca5cac03517292dd65ba8654998f26843294cc580f62b6432a8c7e99870e0c187840f07c9330660c85f4962b0c2458a46238f82188c10a4cbf88060c8250ec0f5143932f620b832e997707dc10a422f84ae08ba65cc0bb028132d665a808a996f146c2e14c17982e017256bc04715ad29ce0238a72900f168c4034cb58bf219b4255468780420abc16946218c421a1a659c30d05ba014c169445f885e117a50dc1d31702286c58f4cb18caa2b64657c1d300f52c2e2ec8a0d161532b604a811b01b9115e6258c42885b0644216845699570bf4264832095130c145444ca9881202fc60d4ca785fa) (ReplayFast.packedGroup 6 0x194031806101920a5c66d8a0b043605e40d18dc300521b5c36d83630db114ae0f08151020610dc11741e184ae03241178df116b2052c0a88bbf01bd03166f8825701ca37dc29581e1045e08c40628df915da149414b8ca51231078607281e08a5703940f0852b02ae03941e088ac9bf3095c1e08b7b82ae032248cc0db16f608ba456c8ad01f224626fbcb59045e060455a41e183c208ba646c407191937d61858cfd88d233f23c2c8d70e7f03e44cb42bb845e2d642e1852505750f263c8878507921cfa6f9c2d505a20c54157452b91ae246c0748944853314ac36a4167850234e2062c4c102960a640b380c499b7095c0658a0b02ce336a6f8c25704f608c427d826c9b870b1c1ae40c584ae08c4062852519b506560cc819496e300bc1a38b709b1f00fc0414cf395121762483c381120d2bfe0738ad182222bfc6c7406b9b8601aa406c2d919320ecc1974635805a2b421f8c11707e20dec40644b7822e0fc467985f714da2872145c2f107d218d425b828b082a161a6b3c47705e9356e1718c5a891b303c24687fa99ff045c5da8cff179929ee5ff899886c30d8453d4c59822e359a5a4c30518da2ddc1a782f116912ff66aa85d895cb0e241af45158a5a28e428a849a87430bfc5728c58801f0bfc08886090112003c2f98a0d0ca60e825ebc11701192f065f78c6d078a0c725decad901a506560ca80289497150c2c2482989be0cb2335c40317fa301a287c50f10522f5c34743cd92b225fc0d3888e8603045c498411387ee0e040898301079a19ac3348009178118c627d8a4a8a0b0c04318443982d6141428084391ab524be08b8111125d0d7e18682f4859b17c401482cd016a0d7a308cbf1177903ae07586050222000c0a08611174111f617f847c9adf2fbc6048d6e985b11bc6164d8b868a362a626c4bf097206842314b8b84fe0a9a503cb8b140e2c52331c663189920de60787fa904f2a241788b869027045c5e6480f881e0c3c19645d7809a175a070c33b067203823dac82704d111961638465048229da2c6c28b0b191bf617582ed0a9916c637e87b48b2716c42c9880f106e204a4adc99b12b60754461406b80a60b6c01e8b4b00d629444fe82d487f70fec6048ba894ff00f453f4def807a0b6c029806c9bb721e469fc1a712b1164e2b78592901716744054d27806634fa46ac31111a9349626b8d249a1f135c693427380ea343a126c27304990c0e15883028c570c2c3154cfb888a376a5e2c30f19f514860918520815f02bc5e240a1860a02825edc2f117b537b62a182f4835f024c07781ae95a32b446104ac187fa2b026f5c0fb166937a6291834c9bcf00bc1fe80bd183537962ec8070980b0be46028b009bc72c0c1f14de1808e07f46324b77809a15e418b84bf097207d42298b7697ff0bfc5ff4ce1882e33826efc41513311bbe18b86ee92d7075c0e7896a942300040028a109bbb073c5fb4b3799d20b6c18a8b371695376e0b48dad88b236b2601c31f18062c6a228c50508a1375e2a88dd69bb30cd424a87f09baf0ffc3c74dd58c5a08026e9c4b90c5a2b4a6e8c291133d2e062f685d51701373e28284fd0699373618682d9153d0236185808c9aeb0ecc6894cfd83ae352a5e3c493178d32e61ad823f04d915b605980e2812b015404a82d1016615b2527c2cf0f86293a643c237040129d60eb8d78902b29d463640218232203200dc021003601aa408c79f0b27164c40788371021164e2cc85a10b26205241bc5af0b3a20da408c5990b22204241bc5a9106d202e2c8859b10152f361fb8cb8976703d45d940b1823202c45038bee96af310c07c8d748bc7012467786490bc601c2333cb5701ee2f3433380010bde307a53fcb2105b6014c2198b5294f703b46434907806629fc53d8d3e8cd7241c3358cfc9b970c9432b813919092dd60198b75064137261f980bd19192ffe1f9831d17fe2c5a5c8c55f1721371e01e8651056e148c6e2c43108a134de0ee81f71a6d2fa61c7807517d130162688a0d1809370e1898dc180a60b4c4fe806a842f18a410b4db98be6190c32a8db89b7f0b7c4a14dbd802a015c51d82b89b770b7c6504db99aba317a650c30f194136de08f8c509b6b139c67646af83d21aba6d9cae5063d2ade55b8c2e9b6312e425f81a104fa080262ec41518b918960e881f7167218946834aa986962aa25a9cb21167633a246ac4df066520c6016807e902f04445f7480d86120d445a98c6c901311340db45b1901a16c440485a1106116c62cf85b1102d20362d785ad0b322032456c8d501de22b26d7c5910ee936b6238843a9a8709046a14d3b979e2c8268dc4d114563186604832495db2bb468d88be95db03d407988ec94bf113452f474d8abe31823a4c0f100f110162028d3a867f0cfc057809884231d343a482110e89034e0eb8b04800f2b64576800701a5035630380d49b5731fc268865517ee186c6d4c00503f12c2617f8b089b4f0c5c5464da598122f726d1c46f185d368663f8d9f8caa367630d8d9b839a2cb26ccc1f718c700bc05e8c629b2f03ec5cd4cbf85c632fa67bc44d03d130de17f8ae5186d28265028d288c5f07dc385447d9412194c67143a194c20bfc20180eb06fe32fc317847d07412bf60738cf6941328345048afc9b2b02e43824c878066321a1dac3b51631364e0178ca89b23)))) (q (q (ReplayFast.packedGroup 6 0x2d1618b82f900f60f542f283eb104d2d0e0e78daa87b70f6c5694749827e1d2234fcad90c361a7a30cc6190c822d0c69a82c28cdf19bc5b4438197ba30246784021870200820fcc65514c22d12005c6550ca6186c50681f9001628aa616c9d1184b28343298cf8983b11bc26e8b76982b039404142718a9609c230ecd9b0c3a187c5a24c0383fa318a59ec3850692324a596c38318492b2e22684a2957f072c295c1fd0a562cb23b7c0fd077d19de0c3818502d2149c283429f87d613ac2af844308922b0c1dc8349179e0a7c332c3f313310a7e6c1829f0aee14cc2e34659967a19422cbc5231595120667a8cb3036e16f44fe8a511bdd115e1bf86f085cb115c1718664813f1544269809f068a165c24082e505ce0c8455f839c8b2f19e41f3861f0cb232fc1ce409f89a61fec21e86770edd02762cb859d0f35000e04f80030139182602683050c12000c5074ad395a637b42c4468585620dec3424bfb836e288c2de4bf3861a0b641688dbd059d2fc608c8c16832f065c25e4b679b4a33e255cc23b157100461bf8010940b096c502817d16cd2fa6687898697cf08ec12081be9233014c6f94829862220a22dec2df12310f462de83d088bb0c5422e40d180e60342050c02d01412dde1828b768da300cc3684bbf9bb21fba557c0f5155d2e5e08c890889f309ec27c4b9384fa3582102c28d0409290611c8a40845b09141164b7b860a00125b8ca0d0c8235722dac02d0b692c1e0e78b070f812d4e26889f88ff30e346b346478c8e0dd23fbc03d071619446f482b68feb1fdc3fa83670ff1197603a83891731048632e812114ed2d161bf80ef15811cae23783110e552b3e5808c0918fd046e08d8d2286bb0d6c5f4835c95330dfc64a4a8d8342233c25c42af8f060ae20c4c2af1476062251bc30906f600422a9c4cb03ba154c0fd8001146d1ff61db8b4e8f630a3c262821304210dbe3d8836f06e61ff2511cdcf167528261db8834940b096c10f82a4918f0e0c1de43d187a2144a27cc253054d110653e8d1e834312e40d084be838b113424e400583ba07dc69b846b000a00040e28a050f8110fe21f84f908811a0e11e812a81a308bc0688683118d246601e82b6918b0bac19746dd85fe312a1fcc2fb07f21364190443388d61b72179cce906920d2c590805305b600f417983870866141a40cc4d703ba2fda402ca3914f20af23efc7df16e51f8e03d87df95b2195405443dd83ba0f723eec1d71a9d1f662708c3281db03b448d47d795862ac23e9c74d133d1ed62688ddc8f0f08ec11b812a8f072fc4616478184a6096c0c4450989ae14223b5c1a700621b8a3b4c23d046e06fa3b3c46f09be14523b0c2ff01123024671475d806230723aac1fd03aa2b3a33ec46905fe075c0fe86bb000a00042958be68bdf077451186750cfa28342f78a2b0002327a035c03d00d51d0e6078a448e83033c3fd46fd871a15dc37e83e481ab2c5408c8381012603542f9473d861e0e2c17a445d80ae1174169472b89be12fa394c51f0deb0ce41a646e3808e208c2b98a2a87df0dec5a2855107de305433c46d789ae2fe2064c3fd07a9029605280c88d97011c6c346a1836e10bc5a9469f839e36a45b9469994a20b5a348c31709ba2a32347c71f0e62084c393452f84be14ba289c28115a508b6289822c832b00f40ca86e28cbb0e341ef40b5816a20620ccc33717e505d60cc81748c6f0c3416e832c8c0b024c302463383be0e7a312c37f18b5188e0498b708c23011c57045d78c1a182c5308a0d0d9602222e2c04703fa30d22d8cbfb0d01169e0fd87608aa707ec18586228a730b643f8452b940a319228dc0330dea34da288cb9b15220b7c6ba450d85620c142eb450b892a1fba284c2ff1b650f26203898a873707dc50489d087331124308436d87b22b4a13ac78d0f1e16443c84269890e3712065c0cb039e074c4a9425785021622128c46b0c4908be0e885b0818b00cc06241a385fe300a0abc75d06da1d52068c1cf0b61032e46581cd1189031607c8c43172e027a030c257018a018411781ad019501865348257172603440d18df10ed6095c03080c5047a0a940ab8df106da1da20d1c0d104ae0184062823d054a055c1e482a70b1e052c0d1839b0a2214e42a9869f0d321a4431982310a4a0944134836d0fb214343ef426980c2095c062823d054a052c3a0425184ea2a620d1c25700c2031411e82a502ae1e3c0d180d196b21e0c12b8061018a08f4152815716b21e041e4825700c2031411e82a70b1e0a940a58df116b20e6412887dd100a09d4068853904d218dc35082310a12154a128c3c90732095c03080c5047a0a9c2c782a5029637c45ac850b0a36163c1cc850b04a21a3c32e85530ecd146e3eb87e304ea034429c87b50aa50f2665b8061018a095c11e82a502a2055c5ac872d07921ca21e0c7350e6e164439940c5818a01845ac83c10556055c0a8872912aa31ea1e4c36d0e650f0e2d385950fa50f0612b86d301910aee1c483b883c3055c2e2416786ce1caa062c25716f6039469c827f02ce37c412b823109fe078461e89fb018a26620f0c0e5078208bc6c788ac83470db43cd40c5879203143a183c30e7905e64cf899907f22652062c3c5078e1e1a031c057062a34ca030c2570196078412b823109fe0264292851b057614ac11780c516b2) (ReplayFast.packedGroup 6 0x1e61fd852500662b6c03c8b710bc90fee1fd85471335115607984548a8f000c2e98455970a25121fdc3fb0a8e261a1fdc99d08aa25a4001844d085601341fd8945133e136434b8653141a19045f78c6d021e0d3c5458a7a88ab25a4292873f08a9174e63c85248b8f03b45b14547809a149417c8b0687f704bc1fd8dd10556266435b8da288ab2d8c2924453870601d45dc8ab7192510ae26e861888132bcc02182bd1a6230320c9c4dd03250f161a48b0c8737316c31d42c3803231d2150c0030632363213bc55f083e0a8c2e6857b007a064c0274247821e35220c9c55f0c32107c22484430566326a0bdc63f165a043c1a7881517dd05ce07e839a82e30be42f986430caa2f020b2c55f083e3474608849e81930d245e785750b8e1734150853281470c5c41340038006235c4ac842b03a60f1423d80350192082c17c807b07aa2fdc2f685e515b2185450686411b720b0c6368a1917de064c0518277080e136c34486710ba605ec22a816502e2091c0b943c583a6032460581d3006a0be403d83d517ee17942628a0d0c822fbc6368b71078a102444f8b45112d102601a82f907aa01ec2f28a0d17de190463683c50586114c0878a1903ea2fdc5b884c507d626745a284bb13d6134c4f78b2b16462cba09dc0ed060d024e049813a819303244b443d785f231da1decb830ef10326292895903b200d406484d117f103262928959172a2b6432a81d9006a0f5c17c80c913c62fe42a38ca307aa34944f689f907d610242af8383128a0ef407e8937009a0d82064c1d9006a0322309cd9d0be517e601a8c648a8f0be461a43d78a4a256402682f90a8e0f5c4c38bff08de260c59f83611225151e4ac803503be151c5ff8bf91896260a2a3c95903be00d436b45258006235a287ca07122510ae63c89448823099c62440d181a207b4374440d88de1a42201c6931b4d0f5e4ff8b94842f17e40fb821683cf2ffc44c4003800619fc0f3439b9b6e104c08f8c3d015e378a1c0c02f18b1000e03b82bf000637ac0f3c1e7070210dc097839a83cf079c4b44381870225120f3c91b07ae135c1c0894505f20c7c32d86130caa181c23d820b03ce151c4cc80e7063202ec2048afd028a043c01b84110c7e13cc3c543d787ae02144cd43d787020e6e03b839a870329240f342e189b21f220f3c99703ce246a0fcc5250ff5079e17c81f918a507560fc831e82c7041c041413b809a19ba04fc267038d020618b87f8801f0aac01b876c8007000c4a2809f010204ec0b18ba311f611ac026800f07ae22cc47a838f062e0c6467c8653141a19045448a19058610ac0fa845309ca28020b1cc2d119904ee001809f11da020621b813b128a020420183a112d104ee04084370a1225fa040c94502760be40408c070ca628344e881628277278402683fb13b62e9460e892713ca04442068d6e810311bc040844d161a19ac0f3409f813e25144cb8403133a3694655409f80060be44a2809f11da143c47e409f928a027c09d89f5180a058e21b89868277100c18c8081089a2c3407283450d9e17ec5ee89d114522f544c4409f928a27844f1804d16f20b845ea816312fd000e17c894500060e6c1c08409013e0c7432a8653027628344ac875d10862fb440b8bef11ea22cc0878383062e2a2403a8b3f0c7e2aa423388ff18e207542698ac4813f23ec5f688f5174a027c459438187361bbc1c088fc8ddf0e6c001894511f62fb4204804d11fa346c4ac88f5119a1bbc47f8c010abe13ac6078abf093d1bbe6d28d7c8737000c4a2839b0dde2fb44cc46ef928a0e0c18b8d050ca62834320881717de31b4087834f07d22c0c690891a85c30c64170461988de291204fc09f1a0911f610581ea873726740268959157e1fba0b1c4091a35027e6048816806f37444b44003928a000c04f8619154a00dc0b181c997da23d20b1c04d001e058c459838f062e25640e481f5073615e4377846709ca075423e439b863210ac6658cf88393309450c416392b20c64026800f080607b411781630eb233e4212842b15821d820b1c39b115500de4a28619154a000c04f8c61009a003c5b38b87071e33e40b181d508d61d8432a810f0bfa186c0e48267006d31861c088c8970f1d5423583d711f12d9e3aa88b69583194c2bc810f062e0e3c3208c6f07d100de01b80e2954b000c04f88ec8c33000c04f88fa86fb02bc071409f928a265c4cd895906fa075423583d70806027c30c89691332267c2bc84e508f918663aa899c806f024401b8aae88fb33e430c865287af0be4158837b07ae358a1bec4030741000e4a2800306fa2a945ea8b6708fa23f2552c94506fa000c5af884300922a943298ac111fa11bc27083fb170e0c5c47a4ac19b4a2a92335c0e5068a31ea287cda5180d0df60018b5f11d90de65ee88928007000c1be837888fb2fb423e88f5174a22ca1bec94517da11f44cc8ba512350de60018945081225fc5f689db174a307449389e5102e13646304003928a325417c8945180e194c506800317ba2622001c2f9180e196c30986570c9a19542fe8a61080611ec07a834701762b04001866b06f210141be850e992b25644f1897f1b3e3342517c317145e0bd263dc54f0cd531961fe8cd498b700f40d9867783c62c342268349181e12842ad8676989713145a240c985f2032261ac3f307a9)) (q (ReplayFast.packedGroup 6 0x79c1ca835b09f6033c0d741e789fe0cf419c81af8a5a1f1a09ec08902de010402b80731732079c09e419f8b22267a051c91312fe06bc4c14057803e0224098816f008211bc0398b99062a028c22481bb033e015c15082cb0dea344a0cfc315027a151429f84b9034212fc0cf8201059a08dc13e8b0f0a660acc2e484230b26262c0d387c683cf142c3a0413d862a04f20b7c01f0262079c0dd84dd011201cc5cc8391071e1fbc24a87fb0d8a108c1a6852702dd079e044831508de01cc0f38b9882df1d943a5816f0f1104c65af8089932a256400f83410112220411d8089026108ee11d8089003e0b84658889707f2368a170c0350476022400f84e105c235943f1889685c311bc6d1838306860ee40118cd30892110c0b3855b1a5d022604488d682af02f463e40898192055c11d808905c20fe60e986ae85c30c5423782f51b460e1c1c28983172a2f3c56c842b0caa0b844f740898112055e17d803102ad02264cc84e101110ee61a18da300460c542378b7f097a15fc22c844902cd0d0e6d18025004611bc24d85610ab636b40b3c3830a0e0d4c1a4834281130e0c18a8da308de35cc37f85e515b2283432a82ff008e317c6358b0901120fac0fa810f081a12f41f08515058e059c37c423b932e308c11d43758f1616943c6423b91da379c098c01f108504260ec8d78803f007c06480730072042416d82ae821311bc0398aef17aa014c67482db067208ec587401f8192042400f8da305b61ae200fc01f0192042432e812706ea0ee40298ce905b60bcc1a48b0f173227ec36f81310d990ee632e82f307f22e621bac3b906ea0324084865d003e03b46d1865d07f30b6c08186d487730dd406481090cba007c484894d08a6241a1bac01f11750c7e05d837482130ee400f80c9062a11bc59082db063e04243c143b98192014c59b431f82e62c8213bc40101761812121c0370e4d007e00f81010ba6032209ec31f072a0cf403140c986822642060c61f1639007e26b801f05b6014c18a8ce90dc20bcc587865d06922e640608d3b0ab611bc0f48c330962153409e826b153a333a00fc4d70682007c06489a2832700cc0e78d4e819300f406488dd12b2074c0c98da3082607a43758407133d064e01a81d300f62b6432a89bd13620fe44b940c9885613740c9841f0abe112406482b6803f135c1a089a309c200f446e801f1b46104c35e86bf04ee201436081678b5a267a00fc2ff003d055e0e98c34803f256401e84e104ee2014237803503a6055c1a5834917060ee424d855b075a1ff41d883d50a0e007c07681670e65007e6568d030a82007c0138ae90876116c12143b989c200f41598bcf009e08f40ff8581119e12ea0abc03518e211242218ac307aa0fac1dc849902ad135e2e984d6847711745288def037208ec1ad45d3964233a416d8053161e110c2b9c0cf0b2d135e26b83411345135e1a089a90682135c2b9895911ba2e9401a85d305fe31545ca45d392161d2467c457389ae15cc1a085d312a2257c05481cf0caa2b643298a0d0c3617e6508807a8ba70bfc2fc4573868223722a3c2db16962bdc22e8a2489af0d0426b80c11345135e1a080c109ae26a2292c10b115a1aa20e1c46f05ea1e0c0e144d78682030461188dc83870e2c0e182bc893b14fc52a445594da2f32229c117172d0e6e026839a8873335c37c40cd97ce03321fdc1230d190f5e0408a2e873735145b44379806a283a1b0c663162d034e2378b51093a128426e80d28683000c4ca4217842e1f020cec19d0f890c7e1ca8439068200a214ccb4f161904260848298863714ec2db856684271ab435f82130d6d0be62db8c308543375425e41e7872205cc3fd81c3991e126a0b9c07517a20bd20b8cddb12d101e603c88888147028c3fd40d38a7e159a051c729093501e669f897a809334fc4664013847a233c31640038542000c2928049025a1bfa001c31f0026000c02680790a4a0be415f83fb19e22ffc5ce8361113625140b988548027004c1cd800300f233c467c88928027000c03c85250caa194c56c8a0d18860de2001c5250006034c17c8013063a0fac34b84c500f2179456c80a302e2225a009c3d70007000c18d8ba300f211544488af30a4a004c2f985f515b219146938c6d10a60d3c22981e680270be40e1831d07d6000c18d8ba300f21154448804d14322fbc08780130c8605c46368899069e0e0c57341c380060c6c5d1807908aa224402686550ca6283450c8bef021e004e56c80790a4a0ac401986a5160a349c4a281c310a6004c6284455984614921ebc3d70ca90fee32a831f07af2ef4292439b80f20be41cd8655063a0a841fe8890873701e429282a1188a224218dc07906362b6432a8697063e135c437431f80f20a8444e431b8636149458281d70a490c6e03c85250542332443842a180f20a82050c573143101262928049000605b417c85e50bd22b6450681390caa2864379831f041e028203cc39b00f211ec29280f3128a04b418d8b0487370f5c03c847b0a4a04b403e831b8bca283450c81f515b21954001839b036601e429282f90cfa2ffc18d8697063a13141f5822b054627e405189ee87af251429280790066075c1eb439b92d230dc03cc99b00060c6415f8079073625a456783fa80f3000c292807908aa01e41fd852505f200cc07c87b512fd) (q (ReplayFast.packedGroup 6 0x1d34225817d01b1032600f805500c6018467d80e30cba2e6457d86ab0d6e00dc2aa406380aa007c67d831508de078c5ae8c690e9a018c225855b16de16242968a6f0fa50186030801f0192034c02a846f16ba10ac18a80db0ab6125c12b8db081b7015400f8af3019211bc02a849b003e2d7421580611486034c67d8ac314ba29945cc4061803e032406980550cba2d74215812f00c21da408d856114a6036a08dc061046e0154064842b0a6a007c5ae876901a604bc57980df803e015432e8cfb1586036c5cc817f19a616ec35886ad0d6e08344c54061803e03240698055085604bc67d80df0fda0184071caf31585018632e826b08f62e6436086b50d6e0934361899f092e30c403040df803e032406980550cba09ac5ae842b025e2bcc06dc01f00aa33ec23d8ac30a5a2e6436086b50d5a1adc14a824d0d7e125c36140d3803e01542378b5d085633ec18a84a101a62dbc00b8025030e1da461881be813333ec1298ac31732005c04c40d995862e64109896881af0dc43d9406d80a61174505806c814f029c06b85ab0b5e1e6a06bc7730b4a1dd2069c9550fda0612066c1350d85028e05180b90f3216543cb40b98b5a167c3ce40a386ea1e3a02ac01f010a007c2268054813b26544b4899f02f213640e1882b0b2220ba02bc0e3023604740da40558146007c02b805502520c541004061827a01842d785a10f3901863ca859d0f31015604e810b00aa015c03087ed0ed2290c094831508de2cfc066409d80aa015c03087ed148604a423d899f013a2c0c05c88ad0486067205cc7ed0ed2290c18a80b9187a0336569809d133d02e600f846f09421da45218315173203641ed899f02ea177404e40a78f2e1e542d4877080c301540948057062a007c06680df014e1fa406980b91576052c0f08acd047e0a0413d806101ae0b0c06d40b980ae029c3f480b9021603342378b3f00aa007c053805701be054c0918b591619048e18a8bbb02c607fc25886988173029c02a805701be04bc23d80b9115a1fa4354819d04e22e6205cc05500ae037c2378b3f1a2e01d45cc8055062a015c06f811d07b6015402b80df014e05343f48130814f033400f80a70172125c60940b9814e007c02b80b90a5e146458640b980aa015c05380b9021601d4541846f17322cfc2898057024502e6053801f00aa015c06f814702b602e42928b9907a228fc06b40b981720e3c2114147803e015402b80cd01be09fc0a782a704a6097c0c28bbb14ca2e640b7813181ae047c091c99f02f209d206bc8ad033d029e02a805701be048c06b815f021611bc05340d7862a042c03a846f01ad04a603a85248247015402b80df02c2056409188ad023e108a091c0570d522e641e9842281bf0aac576810d0e4e00dc4a240d3892e12740c240cd80ae033408582191851033602b8315003e30a43c286a9040102e606e80df09f20b0a053cb3f0845015e02b80a38d36007a04bcab904b9015e05c84dd00aa0c54237805704c21da40694057894a11ec00f816d00aa163c26e80b9019a0c542378057053608ec2dc813080af129423d801f02da01542c784dd017203342378cfb00ae042c0a9814700ea025c2ae81e6812f13745ef85d10b9a09642bd8575058635c202bc4a508f6007c0b680550b1e137405c80cd19f60c54237823b0aba155c2e182c300ae028c0ae8123012e029c29283d681470c540a685b70832036c25f88ad03ea1a3c05140cd95da04343978abd019a1cc434784db0d1218e421f40b9803e1a6c05c40d781ae0bd205cc23b0172042c03a855d062a11bc00f8cfb07260bd205cc0b90476137402a831508de04a40b0815b0b72068445e84be825302e411d84dd062a11bc2db85c1034212fc0ac8055117902e611d84dd0b1e015418a801f02da11bc576810d0e0602e43b480d304c6095439982490e4502e626e8731062a11bc38f80b90d1e083c2dc81290e4102e643780b9127d08ee2378a848433007c18a8075040314fc14c409788de15742ab839300ae025a0ffc07519f611bc29481e787262bba0f2c33f0051070e4ca896902f2136441641bf948629bc4cf409d8f3e02746d78772835f056c5c58160833f1ccc39a819f0e6d067639287330e6a09343934197871a34ba0b7c31509620db416b416b8e6a0f0c3964163933e168c3cf413d8ee21dcc2cc87768263068410084be81a72f9c06981be82470a3414484be81a709bc0cb40c9889a007a031c31500c502b61c980dc813300940c140898db61b641b586c680c7007c0f184e103fe2dfc140822880ab2e8c00fc995068226444ac801f10f2022402a8ce700c611bc13980731b46244c4c1804719822c52031c07317320c546d1846f09c207943ec874d16de11646e9405f8a9609b202ac9590192007c02a887880af2c0c141826c80ab02240398b99026205bc02a838b062a007c23780410f060abc0b181bb0ff6034c0e1834d1b9e146409e806302d605c403184dd092e01cc5cc8271071600c418a846f08f6048c02b820100be0f8c26180ad059602643e2405f898a072c097831509620b5c022805f0bc204e43148657064a0f2410c87470ea209343a7413d862a0b2416383d9067e06742614123898a00c41f583250cae04e441140578246160c1f14055803e04c4044805709ba05c40b78073173206ec09e80550846) (ReplayFast.packedGroup 6 0x536046814d0aa2271a0a6c14d011906fe3f489550fda28e4639414d89aa0534472411b83d606fc466808d03fe00cc08d8d5283ff25ec0dfc08d09aa06fa0a3c0f90aa22c7c36885eb05ce0e8a046c99f12d202344ca814702ea000c100801f040607fc3b181fb1325080600184190202295c3c583fd0a1226aa0a3c995011a051c00f82011316000c5a9820711c6241418982db0dc22c840fd8a3d1001081e0ca89f8840326540a3801f01ae070c0a3801f01ae265400188d3132a051c00f800303fe0804653865515b2310c58281cb02ca263a100c003137507fe26889ba828f265404681ff13160804001897506260b6c3708147025226342be820717d207f4400420183fe265404688cd1316070c0a380331a1e1f720ffc99b0a1226520f3c34707fa0b920f2c2d10d0e07920f0c30b08d2075c0198d4a82ff120c15e414788320b6c0a3845d141604a41fd41478af2014c20c82db1bde2c3c22e8c3b06ae1b4a046c14702ea25a4046801f132a051c080817f03b7000c4c7417f810a365c4ce800312ae187448b4147811a007c06b8147032e23940a3c08d02fe076c0f081471315078600f80d70006007c32f81e1136a26dc0b28033039633120f0c003137a26ec019841f0abe0fcc26883071a1203b20edc17f011a000c0ed80291361076e001802916ae26a20bfc17f011a275c0a3c41f0abe05940a38c0f19ee29120bfc17f139900a601e82db19d22c840298449069a0cdc01482ef05a106560fd830b08da073c34f86bb0be606520e2c1191219070e0018972811b02344b441b596420b6c01e8a7f0cb20bbc21786e0809718a43368a0d009501b60da806c837f07cc0ed875a832b0004515408d811a06544ca815f800626e2046c08d02ea057a0cec0bd0176216a0afc15f132a06541f982fb113a331c18e408d833a06fc0ca899502be023447d8ce906920b6c328852305e6064c69289f717d6107c1f981ef12d61baa0dfc19511f626540ca815f113a00b43ef41af96ae27820cfc1cf0bf106764ca819511f6308c4f04197800623720cac15f132a0fcc1d0402980a60cec19b8919005106460e78cba82a714ec0a94189807a344c6e78658830b13fc228418181f2179a0bacce916421fbc57b817500d505fe5ab89c6811b0b6c3288ce9011a01aa0bac17d0a8d05be1d98b3482d7011c51b41678f0e14da0afc98313d614244e6415b885e2cea0acc05314a20cfc0bb8dee811b00f402982db169619ec587404b83ba132c23481fb061617bc2a98a2b0c562c04046824b09520644216804b04f208d20a9c56b106a2bc20a6c1dd0a35052e6ad8004828f327468c40d7964201ac67440b98892126a053c0b90ae213342c7801f014e29ac3cc40a7803e13342c780d70f32162c05340d7987e1e62069c95d11b102e600f899c814703cc07a88f080cf03b447880ef116d01962368d9b0c4212aa02ac05501a625ea031c36f01ad009e4cf802700ca019c031801f14d602e41d88b0c80cb009c0338063003e0192031c0a314b6018a051c03b0932145c29889550145034e26789d480cf009c069855b00ce007c1018a6b00861134586814706920edc1d880b913162e34248814b14d2290452181890811052e02b81611a86291a069c0270a06323c586406780ce030e0f1844d161a0d245c64067804e2c340f181c50a7a2d3a032ca6b00cd015e10880570f62034a02bc771041a1d8a013c027089a2c341a48af3171e126a013c01f00ca162c0138147084602e402b40a3958e030a04ec1e31595019e21180b880cb009c00f8147089a126c525881100af26f400189d680ab13642668988804f021400f814b0b1628fc01381e308460272013c0a30076014c00f814b147e34442518d1d1b82030c2118027036627f403282a705ae09ec2f880570215009e251844b088a00ec00f858b00aa019c0138151098202b40a6899e8147007c0a58a3f1596072c0f1858b051e028c4c589ef13ae27e445082fb09a2011c10b40a381461e141e0414f8f8a00a4345854c829b22b40b5405f80be2a84135414b9596078c00f8203028e029c4c589d713f213440fd8762828f29e458640a382aa028a05cc14701721e542cd8798828f1e443c685990f1504f61758dd2826b34fc44f4131843e2812094c3830fed048e1c4876e823b1d9c00f411b88f608ba071c2f109190146028819480d70acc03540df8d4232ca06dc2ed051503660a9806e81a7083c3af40658556096c03281ae819313f428085668133156c2044063807625542988bbb04ca019a00fc341003e2642030c77f00c2202c40340619042207c2c8881c806f0d641b2401f803e1a6c01b4055818600ec5c44037806e01540308da30132009400b8023003e33ec23780630d16065c0b3844b08561e041558521054d00de02a806100c600dc26e89ca806f015400f8af3013201540308da30d6e00dc00f8063004a008c32e8cfb08de059c0cb826b0ed214b406f8a5e80c701540308da30046007c67d856100c5026602a80611b46008c00f8cfb16ba31a422580638ab6059a030c01f00aa0184031809919f60c540b6846f0192163c26e842b0e9a2e4c225818115860a945cc825f0d82092435940c9803e015403080630556026618a846f09c2078c5ae8b930e9a112c15481b10131018e0318055003e33ec06484dd0856))))) (q (q (q (ReplayFast.packedGroup 6 0x2e0c3bd877906d20d9c38787e70ef907560e181d51086373446e80bd005e2c6c2ec85e303b507560e18d0103a9076e6aa88f483ab23742de8dbb05be2e0c5b288f4838704ec0e181cd800625220e1ca490363000c47241ad961601c20d5c31307060bd20d2cdbf0901014e039830d0072014c16e8d9703c9068e2778a80833314e45f980411932065e6e7857283130c34020880d1669023e18585f30d02023c127810f0ade280a0bcc20507bd05de5cd85bd05be0ecc5df416185be062209dc003138d002e0fd898a8007002c00182db007a0c640b0802300a604ec0bb8179161d00260048aae82f319ec5d741778276002c0b0854682cb044469e41618276000c0058319003e014c16d8a1f036905764cc80f3102502ae1a3831e814b33a45908def088e023616d803d02ba029431e80ab0472118404640a580a60b541688a3b05de02920aec68717ea246209dc13b0007000c4c8413b81ae002a052c239014901ae16d87f100d6344a013c2db00a60c4c16883530fe237a4689400b804e14240054135819e0d3423c833905e901962fd87ea8017000c005815d1101002e0bb815d027605e418c801f004e082c0428203001604d40fb81608017021442f802703f60c6400f82ff02ca065c0e68065176e002c1e38324832f225c020807306260e0c17a8a35091e20da0c9c48b0ea505e618c801f02ba0bfc0b2817910862d0c013413b827602140ae8319003e0594013819310c604d417f81cd03ee08520c9c0271b42256209dc15d0632007c013816502f20bf409d8b43107d04ee18c801f02ca05e409d884282f3009c0c98846827704ec013417782ba22720b2c02709a2227a0b0c027041602140dd874482bb3664013413b988e31fa096c28f0451042e0fe8988804f25a443c802702ee265c085843712b1042e524803119522512077c233069607e206ac1110601009e01380d50632007c05e812d18f9035601380d51b2622fa06ac0d5038602f407740d581aa0c6400f88fa81ab0bfc01780bd18c6305c0d181f5021e134c06a88fe81fb082429940a986a2191a053c5f10ada0d6a013c177004e03f4053810b180604ec4fa81e3089a3614054802d1952253c05e8c8c8277034c0ab410b8132318a07ecaf5014d02a6209804303c62c3422686770186303c5a68225035606c40ae869d02c1029e60188fc804f009c0cb80a70006372436589b4814f065c0538003063226cc4da863b0ce6257a053c3f3032e0bfc0538dca804f05dc0138af501f9029e262802d01520fcc05340fd85fe011c07e84c911f20fcc6c840fd81fa011c571832281fb1b2c47c40a787aa072c0854027804e265c05380fd1335048e60c81d48217195c09c8653141a00b40d240fd898a0bfc07e84c5021503f601680fd1912157c07e849f1a3a303c1df80e50769029e47d84c5014e157c04e80470246072c461852b11b1048e26280a70abe059424f8d1d0246303c5194123928a2f2c47a40a7898a0c6447a80a711fd02660fe89e2804f266c0cc8997004e0c6404c817901fb0fac275829f148a303c6c44099805a0bfc09d4027804e0c6404c817907d6157c275829f1b020aea04cc38900ea0bfc18c83210caa2b6437f81cb035a0f145798b79089a361421481e701321e2a013c2ff0632009c0ed817909d60a7c3a18d6c804f0c6407e8389172205e407e8389172201d417f83190642195456c86ff039606b45bc844d004e048c04cc48905ea0b1404c412382460d2c1a481e7971e12820ccc665064a194c506819883b700b409d41d581da2c620b2c4eb02c9070e1f988f4835b00b436e85c501a506666f088fc81bb17c41ad839101b905de6f3887882eb2b6430386fb183d0026004808a828f075c0a34173818e02ec381414f8892053a02fc26d0a92017a0a7cb8f02e504fe29f8a09149a1fea085c319133e029c4cc40ef805e306a06ac4e5080501ee133824680db03bc06a4055806a2e04657402392d201ec011807b00da00a42798054811b0b6c02982d5033233a2036c07b00aa007c0468175036a046c03681ef05b62bdc09f88ad02161f4209fc2db00a62c3c2f8807502ee2c82011c2db0ca233a40358ce906920d2c1798053007a015418a808d0dc2107c256845909622fac2838023004a15642a6814f19be172a036c2db00a62c3c18a8357025215f4036407b80aa1314046807b09e626540d681010abe107c684800311a6245c693813f18bd06b602a8995098a0bfc001898f03aa079c48b8d9711a501ee03d8995035a04040cb41ad932a01ec02a84c5003e2b2400181971b2e14244d581d5123d057e2fd8d5e80f7007c4ca803300f5053624582f480f70bfc40c899a80db00ec036404b83ba012c03d411b83a2266a046c4f7003e13d2025c5ed0096179202ac11b003e035c02a8973000625ec02ac11b003e023402a820303ee1d8a08dc11b130e046c046815f02ea053447d84d905fe101c5ba415f829a046c0af414d93a6046e08d8175029a070c4bd414d82360404046858f0ad205d426a89950f2e15440ed411b823605340ff8ce916420b6c0298b4b15ee01ac0d68b0f14a2148450541ff840207fc0e1420192f607fe4ca820101190536046814d03fe15444bf41ff811a163c10384d30f2e07fc0a681c3040f25ec0a6c08d029a080620383a083ff33a428f80cf0ac5) (ReplayFast.packedGroup 6 0x1c101808f03162c345bc844d061e105c02184a515e60e0c1e28b8f05ea00940c3810b092e1ac4066800a811f1294101888f061e2bcc1c183c5171e023c17a410b8936156c0bc84650811023e43781fb0d61001e2528417061e13c419682d9044e36fc090818b1906011c252830b1316244c4c3810b000e131c0474121911e0e0c437804b038a2272025c0330095017e6df805f089a2c3427487430316223a02fc943028e1294101830f082e010c16c818b070615f44b581ef00be117c0908ab517860eec21e84470a9e1564072847910620bd42f685e50dce1bb41f38d5503f6129c242897482430e0c5798043056604820a3c9431b7e0c3c20b804305b2223c0a38af3070610f42be81ef156a017c090c349030e00940b482f50a0e15642a181210df9062e641897e82a71e4c38a8788828f21bc2f7889c81fb086446b816f03160e5c252814701fa054c58684ed013a033c5a7418994f228e455a41538316051c2528253031218440cd40fd84a6108415184ef01fa2ad40a988330a32098207ec44f01f906261cb84a505be06dc2de8809143e353422784471472033c00e818f0b0a158c09a8d4d0312087619481e39022267a0c4cd4d0311051e1cb84a5082e0c3c6df8d0b19c2096426284ef044e051c21e861101da179c44e4147956a0d1430888a1028e22720cdc25d110103f621082a309de03f46ac817d0455054e0218421054613bc19982ed04ce173c2e8819b03c6054a0cdc25f0b9e1744115853b033610220c5c21d061607f411d8878830f061c5b0818a84cf108415184ef04be356210ec1b305be16f425281a5036e113c21e8a9b1b7e2e0c00d88091a9a010c11881830396099c0fe89e1137227dc4f5841d197a0d441fa821d1005099e6a6846903fa267c4cc84c70b620a72127c02303f108ce47f88b3068e0ffc2a8824e844f047c1c7822682df05bc02ac05512b105be0b788be839b13a4670416f91ae06540b782230466073446b897f04ce0154308885c84cf25fc25281a505be2fec131898b07fe260c2b8897306f60c2c1a883cb060619a2131c4e91a8d093e1bf86230c060e720e6c2231b7e08cc0e6824f00aa36fc308819510b9093e6df8263049e09966df884284c723046418838839b05bc46b81cd0ce6223a0e6c95310c200b40e6423391ae088c0b7823284c308ac07ec0fd04bf173c2c685d084bb0134185889d04ba225a0adc30d05b2326415c815b149d09762348684846708cc50d895884b703e41b0423392b219cc119888e847702f42da4233894a2fec6df82df036e16f401e84ed1a9a3334067804f0b0a0a5c4f28a63102102a642188f511ba33bc1a380bd07da02a2113cc4f04760f92111c16f0362256450d813a8097219c025888283e7260c4b9839b122505be1cb805302de25643398878839b34fc371416f872e014c0b78959094a07cc0e6893f011a07ec4a38613143107ce0e980230b7a088c6dd8b83036e0b7c20e8335007a07cc24a84e9100a1d5a0f9c1f303a61294547896884473404011416f928a0864680841d094a0b7c0db85bd1b7605bc6a68ccd066a2e0c1db87bf09da05443188585031301844cf416f883a0b7c0db88c5066a35346ab86170a022f1a0b1c311003d02d602988d7006300c409784a502c605bc21b80b5031208066418878831310dc437882512e62fb40c4807082ef0fdc5684163825e129421b816303f608645f28dbb125e049c101873882c710dc4b4403182c604bc2528177040202d44ac8031046621e2100c1bb094a01e410181fd0e8900c64378973017e00c41138b1b03132ff44c1417783d605dc10c416396be058c0b7818912b2266c3aa899082df01045ec81f914e208020b1c4a50073086401c8a35173636ec16f85bd036e05bc1db8631066a13bc1118a3902c509660218bf305b232641a98de915a9095618682d3149e005464c40c389da030a129c30d05b22b540218bf31932111c19b835b048211843e141c983922372126c117049902ce278841b061e0e0c16f8ad50b7a0d24593857701660f7a127c76b1199093608888b084970b64407424985b22e9a034c4ef00d1091e3dd8bc90f51090e16c8ca084770a1c1be4235881e231a119c047166602fc01881a716f902ce53b80b3198505be0b78d1282f305e41f0422f9aaa3792114cd4516010716265846903f601345808cb50bea15bc3228c6f07bd000e00181c480f3000c03c42258006276210fc00313a908660018994842f000c47442158006239a109c00313a50846001897c841f000c4e2420d8006273a104c0031115081e00189c8840b000c4bc4201800624820ffc003124507e6001888883cf000c4e641d5800626920e1c003134506ae001896e81ff000c43440998006258a045c00312c9014e07f894b01fe1294029888f061602f401780471636176450680990115014e07f81c3094a06ac6cb80531352249c1cd8dbf13b506ae47680ff8386075407f41638b0a058a07fc1e7031222fa05ac30d00e614e40208bf305b232642918687069202d41ad840f0356203c2438269086213c45938bdb0aee156407f8cc314fa110429985ca83cf079c4a38859009a178c0388bfd1299079e45f8b9b192e16f41d981da835b011c18581ac811b32cc6748b2113fa10bc0468dee83ab29240ea41e5883a076e2de8dbb05be)) (q (ReplayFast.packedGroup 6 0x2440a08447004a25fa0a0c1b70b7a148c188807517f60e245584091818a024204dc00d0432000c2de809b018a01540a0814980aa000c6dd89ec828301d44ee80f70139026e10c82df00ea000c02a8dc7013a27b2048c39717f5003610c814902c208643ff80c50176015400684e710dd003635285e50c8217b41f38043062201d400682d9111e2bcc1c482f508ce11d4048840f03ae00940bf409190fe2a9c636834f1679003635285eb14da17a42ff85ed0baa03cc019804315aa0adc196844f088e0d141f5809b02820244006810f1a92075c2084161800603143ff889301e61a9402a85e51136057416c8d551109057656a880f087a13142f341498176031c03b81d703e21c2209dc2d918fa22146aa889a826f000c4f1412f94b201f208ac0030c6a227a07dc0030c22226a07bcdcf17a5032e61588631842259a062c16d016f03dc20080bb0d4a0d1c06285eb14da187c0a2814117c60e94122822d022a0a4a052c003043d023608881750c1a059201ac1ff141e0752018c0bb035100261cb810c8007000c0048944801703cc5b140098012129410c800b05be080c2d3800912d1002e00581ad006a00c444740358006031c0d68009094a100409d81fb0176000405b80d9099e228410184150f7100061a380f501762ecc00080b28017235c0ca808d001608640048035061e049409d81b705be202409482f5090e203c052803301e62f842f28c43019601fa052c97114362542046c00b0432002401a81ad094a2fcc1a9808d03f60b641878bf3014a33b419783cf05ea080c0e78192811b0c3c0928399036e21ba01ac8d7094a0864005808d0b7a2024240834501f604bc58089590be600d40ec8ad9164904be01980f3016626c207dc219011a16f41a28009006603cc4c180b3817633fa046c4a50006002410c800b018e023405980b717ae17dc536815c816706b4004886d17da219a046c30d05b233b419784e902c6109c0b084490886121c51d8ac306be08e411e8afb026e0ab435b400b8016065446b400b8012049410c8003094a04bc005830f01f60b7c09482f51b8e02340a480b3101d0526004897e8017235c10c8009094a03ec2408033017603cc005804d176a260a07dc8d7001206b407d412f8012049410c84a5072e04bc187813b036e16f45fd844f088e04d209dc1ad001221ba097c219035a002409785bd068a23343338982825f20ec5ab886c81f7078443840c3847e2a4a05bc1ad112d029610186b0813b0c3c5134079802a054202ac0f30d4a045c22a85ea8013015405b80790292002407d80c3113901e60a48055001201e409780a5016e0b64447888101ee10040f08bdd113a17cc58684ed013a29846c540b7829200240fc40a580aa0524004807916f2078444e400980aa03ec0048d0d036601e409782df1012287c0378045016e26e45ee85f315b2029462189e0814b36ec0b889ea8013029403c812f061607f40198c430bca17a450685ff001102960d980790006129409d80a518b607f40e18213143237d40eb8d7b0be5015602a8078830f17ac536816482fb220c0ce8899009a05c60798bb482df05bc4288a0f110105be16f8dbb125e049c39d41698066283a0b0c2d9056a0ae460783a7002e0d7a0a8c2d91932065c15c414996d601e2097c003128903ee0f08079835a01e206cc7170e1e0cac38940b5821a2bb438140999bbe267a03cc079086e235a03cc079043221e41cb805311ad01e646b80b5027621dc029cbd502c1000e09781510005001e5aa8b40800704bc06c8007094a05c4101800300b206ec4b481fb031d000e06c8003010a061a001c879000604bc0b780d9094a2d6c5cd8053072e05a40db85bd05be12542478499019e2efc13185150b0a05540f1400381b2000c04281b0800705f40b8812f0446014c0b4804101320fb40fe84a50406008c03c81bb0fc2008c0dd80790106063c07d814900061f5204cc0990ed608120bec24f02e304bc0b84007810a001a0b8c171086e001a0b8c0d9025e2d7c0b74053825e014c0a8c077000d03664cd84a50432061c097807700a60e5c0cc846901b205a443c89990a0a2642080c41d065903664cd812f030e01dc029821916b62e6c080817108d2072c072821902d212940db85bd05be2fec21e844f02fa0d140678a9b01b214cc2b5806f066a054426284f108fe172c33a86790ade192c30f862b1682260a0b8c43702c105a609784a502d2061c03b80530312086420b8d0b010a07340dd818b03f6080c0b8418f9a7e1d120b8c99f02e20ffc3f0418b831208646858968831306240b482008313061c10c830f082e25a40d1899b025e01dc02983970ad2375c4cf4187825e001a0bcc437004505a66df8218827f01cc09f40ab880202aa01dc03b037d058e16c8254827b0bc409e414782c62dfa090c72b003d042e516801e81fb20a400f40cd91aa007a047ca17003d017e26f801e809701d407688a900e6039c08b88b0804b0d2c3eb400782de235c10c80fd000d002e1858cfd12e9001e252800704a6002c4048025009608a464188808097320c44b400b894a094c101800b00960092005c4a504a60b7c0f2800b0b4e261c53a8982809712941298c83009608a444b402590de25cc2f18982801706dc21e897f0bde2782003cdbf000e18440ca886e800f36fc252805f0312) (q (ReplayFast.packedGroup 6 0xfdc57f40a78432025406380bb001a1a9c053809501d2031c05d80cb0712049c06a87048197025406380bb001a1a9c10c831105ea07dc07480950432034406380bb0e1612bc06580f302ca05f2065c0cb108900e633f8ab715661fec28e80730102103c37280390ac903a605d8095043203a406380ef001a01cc61780c703ee1c2c2578bc481df19fc09380bb01dd029e5e280a7185d03a604a800d018e03a2077c92f0e0903a605d820b03a207bc38440d199da12b40b140a7895e18ba04ac2190622144410c8311017600341058095036e16f416f8349156e029c07b857f164e034204ac21901d202ec006809501de044c5f688f502d224c2089c0bb11be26cc48f80f302ed03be16f85bd036e0c4403a838905ea03bc6e340958b7a0d140db8cf5036a02545288159024e035436440f7881e0e0c5568cc281df111c01240eb96f623d2074c2190622144410c8311017603a41c1840f014e06dc2de82df0a460d2455b8bb90d9a2a1c54a83e0814f103c65982dd014e18dc6178b3f09621b3454a8cc281d3003410c8311017603a40db82df0b7a3504291852d170603ac10581d103da1ba455487f481d7111c35c802481d30c446598cf505ba11642de802514a21b3206fc38f19e5037614885510cc1029e65984ad0c6d0256188807507120bd410582dd196602546a084ad0c6e046c0f78dd105560ecc3f9409585ba33d404a85f1050a0372029c00304222e6c5f280e5122a325c4bb8dbb0226261201cc4e3088229f42998d2c801b25a402980a7001a01cc01c838301be086421b830f081e2f1405d80c71a2a0bd402080ef0fde20146bb82210e26054c38687190e0e102c6b540df9b76086201cc00d014e014c01c80c70cfe049c0018b3501ca02fc5e58d95022224ca05fc00310f500e621b8038801b029c029800d015601a600182171b76211c063802f0006085c6dd8847017e103c1878ba10bb2355447082d90f7a01a4205890481b72fb447040ab800623e408b80bb01560e0442340ab91f2085c2de82df09022e0c4708351048e059c3ed40a7843225b402980a7018e139c1888333178a345421b8041166a36d44028bd90766049c3fd818506b224bc05d87af0f560d8c3d640a7814e25b405540cb805e085462c8ad711ee17644078d5505b2237a053c00d0362003405d80c700a6139c05380cb05b2203c093824d0f51032e0068053019620f453888ae8197032c5f6884114e222c2065cd550bb22b5c42140a789ce032c46e824b062201d41c482f508ee139c16c832d1552326462b8015008606141688cb9014d032e03a8389057e072418882f508ee103c55b817b1566159466c8af303e2256c03140b785be0c4450a80b71521014e0298968816b15e420a80ca80ef010429c8a231931014e03b800d00a60862059cbb117dd02ae00681b080a702ac21b80528157000c4b688fc80ef01dc4cd40998802211405f80eb116a01d40018901018e321406c80f5068e00042ed85df11ee2984536864f010202741d28a1d15ba02ac08785ab069e036c0e0890280ef086400680770622139c05980b5086e010406380830666039409f888f07d602fc0178bcb0e2e1c6c58d85df14da05142d58098816b003447680b3801a01dc2738311016a10dc02080c701060ccc072813f10f202fc5e580b30e35032e5bb8b4905e219240af83e4816b02ec06380b48167154404c407780ee023403984370082020c083809d01ee35dc3fd408d800623f203bc00300ee23c444989dd008230545e5407780060154020808301ca26645e5887a80ab000c47c84b7108d00c601980f3016500364cd8219011a0c440068031036e16f44b6812500aa01dc22380250222115c4bf407784320034046803100aa0444074896d024a0b7c2de831100ee35044c5840b1b8e30bc17a8127074e0ebc3e740778b7a0d144b680df0196100403b40cb92a60de44b8407781d218241bf863312a101564b681250b7a0d1416f80f30d4a01542f589110c3e317455b898b17c6243a018c219011a0034018811100ee05c4019805508ae283c436886b0486219a03bc219001a023401880cb0622139c0b88077065a0b64019816e8197139c0b8813b05b2032a09dc1110066115c507887c81970c44196807787d602ec0c386a4806300c40798165109100c603b84e700621a9402a85e5109e203c16c8d55109501de0638077020a25040b2884d08022d5c1a380bb0d4a1e9442785eb082a187c5f18856818b0cbc05bc4e3084d026e31a884e811b003410c808d05be026c0a4816d00ee000c0798105018a044406580b71301032e0d9871d152a01ba062c003016e24aa04dc219011a16f41a2800317f602ec01986a500aa17a42ff8bab1b7624ca046c2190006023405d80550196026c09780e9022203145a3889b02ba00cc16c8a0f110904be5cf81608197000c48a8a7110e5026e02a809b061e000c0a080e9022203145a388630d4a077c2f2812f0276102c03488a6818b0b8c378409b800624cc538889a811b01dc00180c7017604140468091925629c4449408d800603cc20080c5011a1e940658b570bd602441a3861f082a026a0bac92b112605c60748165805a35a20b0c00319ca21520a0c003126d026e5f1893c8123000c44d89dd126602fc200808c801b0864006809b062201d40db85bd12da) (ReplayFast.packedGroup 6 0xcdc044873c8053007c237809905be1b5439e40158002049c0058941020a002401480c7002a02ec3d04029803e0c4402f846f005225b40db82df10122a3400980fd05f207a461940318d52007c188846f05ea0f3c640402b8b7e007a00ac111022e093404d89248017002400f805f178a002400080150096031c00f831100be11bc093810300560aac0668ced02660bd41d483870016126a015c01f0622017c237811d009a156c0158017006e014408582bd00620ec43514051951a004c6184037803e0b6464c83b101f900ae00f831108de0bd41d4802b070a0eb401b404d88de017c24d844308922b0c1df82b3011d012e00f831100be2b7a018c05f04ae086c0a3402b803e0c4402f846f05ea0ea409e83ad1aa203f200ac00908de007c188805f00020b7c2de80fd101e0ecc1d381270029002e0058a8c802b0bd436a804b0dbd002e2c4813d047a233a000c0090016000400180150056031c05d821916be0664018896900062b5c2ec8a0d13a2264a018c2030c5e21ca015c0150012002c000807517aa00a40528809036e16f416f8b5b0132112424784950932033c5df833b0e7a109c101802b0062014403781b90f9604c411b8b30806334ac512809700ad00ae0018981130a0fc44bb40158cfe002e00a800b071e0004018800901760864026802b01e604541878003112626b40168305031a2d8c2da85db0bb2177c4c081f515b22a2453684ed00fe0fac0a281cb025900ae000803100160e3c00a8219009a02ec00482d919220c3c5f9835317e60d3c00180f302a2053c0158c57068a278c2008c1f0bd217ac3268a6d0c3e0ddc0a283a50b521844453404d80120c3c00180bb018e23c4423840101460d1c017804d11c2063406c85db0bb2177c5308a8914da0e9420a8add0b562412026c30f0006096416c88c900b633ac468401580160e3c00180010062002403a80c70176086404e8015081e303c0598bc31802034c2488cd900c5005600180bb018e01a4101862f11a1002e00080310016015405d8015000603cc050804d176a03ec4ee401580620004005809f00120b641868bf302a20054169809505e20e445e8835d18ae09046e78460812b0c3416c8bf302a2005416985f100ea0d7c2388435048208f41ad812b09fe025202ac00300aa23c2005c001006202ac05d800b014201340798bb5133102ce2268b0d16f2303c07982f5064e35fc38140a1800622144da8aab18b1002e00480010062027c16c8b79001611cc18680030176031c5f98c0f056e0ad400a899901a62f3c24782d3022e0d543d386830869027e00182170412337410640318012000403a8031014a06dc16f830f013a121c19840318002000c04f80a10b7a0d1401889ec8143000c1068bed01ae075204fc0010006085c47c848101b5003664780b9069900060068009174a0002006c00908de007c03a831105ea0e245d280c5001902660db85bd08920d32004c00900062672000c001133102460488277126d019e1878067020a2eb454a81b70b7a0b7c29180cf02520d3419b83e907c210540618586810f049c03c870480f707dc39c40798222045c499405d81e6039c45b404584ee07fa01cc3050fd5003e41f8b7b10f9003606889da801701d45724009801a02ec01c80b7001208640058079080203d41a3800f018e1c442df804501ea0174202860f113a04e4539405d914a2704023802f00ba0c14065404580e60c5c16c85390a460d3419c83370e7a0b3c58784b5008a0fa408785d7010d01e610c800b00e6002405b8317007200340078891005e29c4494809d03ee01e44d580a10319002e10c8009016e0c5c01c80bb001a002c07a809f018e1a9c38185bf020a027403c807b080a026431a88a4813f03d40db85bd05be148c62e834d066e33d403d840513822d8c481407b8c1a182c56c8a0d1886274446f400b862e23bc079807b018e1a9c3818105013a01e4005407b836e16f46e780cf0b2e33d40054009816e00e405d800d0432002400780c700f6100407a83470b7e03744cf407b80f60c5c05d85bf013e0fac2058895135e00bc538818d01be24b204fc0d909aa279203dc04100e60c5c05d82d90a72326462e8523069a0ce419b873d059e2c3c51c84b5008a1efc1f483eb021e01ec043cdd1028501ee3058a0d010d003e10582df0b7e003a004c219016e00e405d800d00f6031c04f80f500121c0a03cc2d919da12b4167807905a5027e03d85bf0176092457680d480f706dc2de82df0a46373c62e834d06760cdc67a809f080202ec30280f504a2052c47188b9016601ec0e3409f81aa0394079894101c2027c46d40d5817607440fb80d51916189c68340d5935e2dec479405b808e00bc0d38a1300b502de05b899a801723bc00589aa816f02dc4cc40cb9342176205bc00d017600e405b80c70196035400080d10002010416c85391932148c1a68337161e01145d485f502722b5c43b40d58176032c06a80c501d2072444b8b6d136103a64d388eb111a01341ee40c5862233b416c80c481ab02ec06583f700021c4c21384e319da03465f689a88197109438983f70802083a05bc039016e0862056c1f70f6d029e07589b0812b04340564039801a082c04a80c704320c4407480a700e6032c1c1840f0071032e05d867f024e032c53883010e09032e05d889910a6)))) (q (q (ReplayFast.packedGroup 6 0x5c15889e301f211ac17440178012000c0028976802b0024046401380160864000800900060b7c6a68dbf0b7a06dc291803d1b9e033c5fd804f0ac6161450f8297003a04d40d9801b1a9a00ec54d82310306072c47e821d00c227a46bc89f280170864000841d001206940ed40098016004c00f83110002005c518801508de007c18880fd05b2017c24d8449001214ca00bc01f00be11bc21085148027002c066800b011e002c00f80010026008c00b8421082e1074188805f08de0b6402882bd0a3e0c6c0104023811e007c210805f082e11bc18882f5027a107416c80c9189a118c11e8c3080430324626401380160334009800b003e0004210805f133e1afc53386c08027002c237801f00be0c4400084170842126c6768a8d00262b4a00ac11d0aba007c188805f08de16cc29981210342321a005c00b133500466f580008017002c00082190022005401481ea802b00540058011000208645248077166a039400cc99906c2264200ac011001611f40008219002a00a44b44015801600440008219149201dc59a8311027e2fec0208af90d2a00643fd87f10e8229e400a833309ce25a200ac00107d60554195801510221624022897e8033002c0008219149200445fd8077166a0c4409f804115f21a540398a3903d6139c022833315a60fac0aa8811002b277c4968021135d004610c800b00021a5421b803f1b1e1c04072899712d2267c2a884d507fe0054551400d94920002005c00d0022086400580430001003600688fa8023086400580011b7e00340088019110621146df80290b8e21c2008c00b04320004007c2d912850036000800b043200640148049001a0044007802d0056008c0188b130bd204e42f2864103ba00b463e8025005a26f449c830518820b04078837f06d20e7a018cb7b1351008e011898a8057138c0158990801f08640058049000236fc0068029003200444378031001e0774076855107fe01f42f685eb07ce187c5948b38806300046df80290062012c4374031800236fc01888808023003402480010016086400c80291b7e206c46688dd11da22cc1828010801b000400582190032013400680368047244c011897e806f0134005800104320b6462e8049003200a46df8053000236fc014801905b20c5c20b832d098a00dc58885ed07ce18a40ee846b14420644368843d15aa0f3201bc1dd18ba03b403e80370bd9014e4c5884910d60ffc312404d8016000410c80491b7e210c00082d918ba006411988ec809300040058219003200d4024800d000200a46df886f16f621d2025cb7b110d0126000800b043200d46df881b009201c42ec8d5511b90126005821904ca0002021c0470032048a01bc5d507ce262c51081f71a5210f456a8864806b0864017cdcd0001006620b831700ea047c1c78c4f01020fec6b8803500320544057402989ce3382012c1dd09aa1544219402381e215441ff8a988017008c4f580250052008c47d81af00020c4420e800b140e24d2014c02313d6008c012802f062223ec0148037008621c458b86430c922b6430d85fb033d010e1a882df077a16f201bc00111062a5c5ab89aa80530004014889c805f25b444e40258426008e01b802f0046029c4c14023804a0c24002802f004a00dc0118b57000225fc0f980358622107400540238002008c0d585e301fd00be01b8025005e00044c181dd02ae00a444b402f805e2d5c012402f84320c2401b8025000a0004017831512fe1074005850e805f0004437802980463404014402591ea009401780a9005e00940d88037036e16f421e83451706233401a81d107dd00d616f80010d2a2d94471402f804a0e5c0d880370052210c0b588cc804b23d40d8803700020c240258843004a00bc46588db19de0194324402f83620c44000841d06120004005802f017a178c01a40258002012c42188ed0002107418882d90202002c6a08025037600bc024830918ce1f9408c83f51171009616c8d410622010c56a844719320d24012801d0dee10e416982d107ea0dcc25989fb015a262a025c31105be2a7c4764037806e012c026896d16ae184444b404d83ce00dc5ab804b836236d401b896d015101160de8aea806f000401b821912da30e457a888e806f00040d88c3911d9002e03a8c27001611d4012403597e222ba018c4e300570c4405a4029807a054467a4015818219e2000c001128900360238122801701d41c482f4801308e446782a080030004005800d0012000c04840098002002c018800d005201cc00480150002002c015800d801a0004083803100122f54039800b00a608645ad8203006a0c3c1c1814d178900d6000800b0006049c03c807a8063003400081028057000c05d80c7010d00a600181ff14e20822006cb35001900561878383081e038c17a400d8006002c014800100ba0054006802b04ee04ba015c00302e900a6000800b0006017400a802b05be00a402e80bb00ce1e8a015c003008a081a00ac173002a00240058001000606dc16f802b00ba00a2015c2350926203a014c00b0002000c09380790f99005600580010006085c02e80bb006600d406b8bac801b000c45b827711e1002e000800900162cd4083846f003e0c4403982f507560332005c0090002002c0828941002a00a4063802b023a003401880cc801b007c02f846f001a) (ReplayFast.packedGroup 4 0x1c0018001000a089452489e700822be449d80d71b7e26fc05889f0800f001c00280010082292457c800d008e002400180710bb617f4311891c801b002409b4007801a00040038dbf002d00360048003001a081c0098047002207fc00cc6010c45004600880048027001c00280410012000400187010412009c1038d9702f207540ff850d0115001e0048005001a001c00080130082020c0728af90031004e0208012800f00340048003040e08340038005000201b46f581fe801b00340024007800a0104000808301ca2be40018009000e1c0400cc019001f002400189dd135a024c4954007808201ac0098208800b0024001800500362404451800f137e001c5b689e6800f001400180090036228c00789bf003a011c1178006801f001c000800f003b0024001801b000a228c4f8801d0bc626fa00ec0030012006c4f88901003a2d5c4f3401d805e001a00dc01b15ea005200dc009000a02fa00bc009017d004e129815a800f000c0048217000a082457a8224800b002c10c85bd068a00046df80090006001448089e713e200cc07c8006800b08640db800b002610f400082df0012069400a80050842351c19784c505ee005c0c0800900062dec4c040058b7a000416f83451b7e00240d2800309e20cc417b801b000a261200dc0090006)) (q (ReplayFast.packedGroup 3 0x4244da400d801a0024001887b0002086416f800509da32f4685800919da001c00189e3001e096c4f6400f92c226d40e98d78801b086400280090006202444f4007800e01640028009000600545af80850376080c4c481f7031d001e001800910f6001c1cb80030002002410c8005034a06dc16f85bd1b7e098c53c80cf0b0a23f459a8d970fde2efc5a78155092a20444f989c3016224f2003c2190012000400180071b7e211c5248892800f000c00080090432001c006889311e22cd46cb80e5001d003652488fc800f035c6e68892800b00240008003000a01040038af9149224ec4f3800d1146011c00c400d8012) (q (ReplayFast.packedGroup 2 0x1764506800d0bc6355450c81f7130900362ed8ad90002001c005802d0012000c5b98976800b001c00580470012000c01a8ae113c500060058219000a0024000800309da33b468589930bc62662005c00d002e08640008dbf0012000c4f680030012001c10c8005101200040d28dbf0016278c12d897712c2) (ReplayFast.packedGroup 1 0xc004800b000a0004003804700e22b8400785d9001a26045068038801f000c004800b000a0004023821900e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18878 : (runProg 6 (evenMask 217) (s18878,get4 s18878 0) p18878).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h30 h36 h38 h44 h52 h71 h72 h74 h85 h94 h98 h102 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6517 u30 30) u52 52) u94 94) u116 116)
  have u89 := (R (R (R (R Z6518 u30 30) u52 52) u94 94) u116 116)
  have u59 := (R (R (R (R Z6519 u30 30) u52 52) u94 94) u116 116)
  have u123 := (R (R (R (R Z6520 u30 30) u52 52) u94 94) u116 116)
  have u7 := (R (R (R (R (R Z7124 u30 30) u52 52) u71 71) u94 94) u116 116)
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s18878 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5547 u36 36),(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z1195 u71 71) u85 85),(R u44 Z2448 44),Z3417⟩,⟨⟨(R Z294 u72 72),(R (R Z6852 u52 52) u116 116),(R Z294 u72 72),(R Z294 u72 72)⟩,(R u91 Z1586 91),(R Z2777 u38 38),Z3820⟩,⟨⟨Z712,Z7034,Z712,Z712⟩,(R u37 Z1969 37),(R u121 Z2939 121),Z4730⟩,⟨⟨Z927,Z7676,Z927,Z927⟩,(R u37 Z2291 37),Z3252,(R (R Z4869 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5773 u36 36),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1240,Z2481,Z3525⟩,⟨⟨(R u27 Z522 27),(R (R Z6880 u52 52) u116 116),(R u27 Z522 27),(R u27 Z522 27)⟩,Z1651,(R Z2804 u102 102),Z3879⟩,⟨⟨Z757,(R (R Z7373 u52 52) u116 116),Z757,Z757⟩,(R (R Z2035 u8 8) u38 38),(R u121 Z2979 121),(R (R Z4754 u8 8) u72 72)⟩,⟨⟨(R u91 Z980 91),Z7771,(R u91 Z980 91),(R u91 Z980 91)⟩,(R Z2353 u38 38),Z3273,Z4904⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z6726,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,(R u91 Z1390 91),(R (R Z2567 u34 34) u52 52),Z3642⟩,⟨⟨Z596,Z6947,Z596,Z596⟩,(R Z1787 u36 36),Z2857,(R (R Z4038 u8 8) u72 72)⟩,⟨⟨(R Z799 u8 8),(R (R Z7438 u30 30) u94 94),(R Z799 u8 8),(R Z799 u8 8)⟩,(R u121 Z2109 121),(R u121 Z3138 121),(R (R Z4781 u8 8) u72 72)⟩,⟨⟨(R Z1041 u116 116),Z7795,(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R Z2381 u102 102),Z3306,Z5021⟩⟩,⟨⟨⟨Z176,Z6800,Z176,Z176⟩,(R u91 Z1428 91),(R (R Z2642 u116 116) u123 123),Z3743⟩,⟨⟨Z669,Z7007,Z669,Z669⟩,(R (R Z1869 u108 108) u116 116),Z2889,Z4226⟩,⟨⟨(R Z829 u72 72),Z7537,(R Z829 u72 72),(R Z829 u72 72)⟩,(R u44 Z2224 44),Z3201,(R (R (R Z4816 u8 8) u36 36) u72 72)⟩,⟨⟨Z1133,(R (R Z7837 u52 52) u116 116),Z1133,Z1133⟩,Z2430,Z3357,Z5333⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5735,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1200 u71 71) u85 85),(R u44 Z2453 44),Z3446⟩,⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R Z6859 u52 52) u116 116),(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,(R u91 Z1596 91),Z2781,Z3828⟩,⟨⟨(R Z721 u94 94),(R (R Z7303 u52 52) u116 116),(R Z721 u94 94),(R Z721 u94 94)⟩,(R u37 (R u7 Z1973 7) 37),Z2946,(R (R Z4736 u8 8) u72 72)⟩,⟨⟨Z933,(R (R Z7683 u52 52) u116 116),Z933,Z933⟩,(R u101 Z2311 101),(R Z3260 u123 123),(R (R Z4883 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z5820,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,(R Z1251 u72 72),(R Z2486 u108 108),Z3550⟩,⟨⟨(R u91 Z546 91),Z6917,(R u91 Z546 91),(R u91 Z546 91)⟩,(R Z1655 u94 94),Z2829,(R (R Z3978 u8 8) u72 72)⟩,⟨⟨(R Z774 u71 71),Z7385,(R Z774 u71 71),(R Z774 u71 71)⟩,Z2045,Z2998,(R (R Z4759 u8 8) u72 72)⟩,⟨⟨(R Z1011 u52 52),(R (R Z7783 u52 52) u116 116),(R Z1011 u52 52),(R Z1011 u52 52)⟩,Z2358,Z3277,(R Z4927 u36 36)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6767,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u27 Z1398 27),(R u98 Z2584 98),Z3651⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z6957,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,Z1800,Z2862,Z4054⟩,⟨⟨Z807,(R (R Z7464 u52 52) u116 116),Z807,Z807⟩,(R u98 Z2148 98),(R u121 Z3149 121),(R (R Z4788 u8 8) u72 72)⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z7806,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,Z2401,Z3312,Z5033⟩⟩,⟨⟨⟨(R Z189 u72 72),Z6821,(R Z189 u72 72),(R Z189 u72 72)⟩,(R (R Z1470 u25 25) u30 30),(R u37 Z2703 37),Z3752⟩,⟨⟨Z673,Z7014,Z673,Z673⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),Z2899,(R Z4330 u36 36)⟩,⟨⟨(R u65 Z866 65),(R (R (R (R Z7639 u30 30) u52 52) u94 94) u116 116),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u44 Z2230 44),(R Z3208 u94 94),(R (R Z4842 u8 8) u72 72)⟩,⟨⟨(R (R Z1142 u85 85) u94 94),Z7842,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,Z2434,Z3375,Z5383⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5748,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1210,Z2464,Z3472⟩,⟨⟨Z406,Z6871,Z406,Z406⟩,Z1626,Z2788,Z3860⟩,⟨⟨(R u7 Z726 7),Z7338,(R u7 Z726 7),(R u7 Z726 7)⟩,(R u101 Z1987 101),(R u57 Z2952 57),(R (R Z4742 u8 8) u72 72)⟩,⟨⟨(R u27 Z945 27),(R (R (R (R Z7701 u30 30) u52 52) u94 94) u116 116),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u101 Z2320 101),Z3265,(R (R Z4888 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5851,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R Z1356 u74 74) u89 89) u94 94),(R u121 Z2519 121),Z3577⟩,⟨⟨(R u91 Z555 91),Z6927,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u37 (R u1 Z1672 1) 37),Z2837,(R (R Z3994 u8 8) u72 72)⟩,⟨⟨Z778,Z7389,Z778,Z778⟩,(R (R Z2060 u72 72) u102 102),(R (R Z3101 u108 108) u123 123),(R (R Z4764 u8 8) u72 72)⟩,⟨⟨Z1026,(R (R Z7787 u52 52) u116 116),Z1026,Z1026⟩,Z2367,Z3284,Z4957⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6775 u52 52) u116 116),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u27 Z1403 27),(R Z2589 u116 116),Z3670⟩,⟨⟨Z621,Z6980,Z621,Z621⟩,(R Z1813 u97 97),Z2869,Z4114⟩,⟨⟨Z815,Z7503,Z815,Z815⟩,(R u44 Z2175 44),Z3172,(R (R Z4797 u8 8) u72 72)⟩,⟨⟨(R u21 Z1099 21),Z7811,(R u21 Z1099 21),(R u21 Z1099 21)⟩,Z2411,Z3316,(R Z5092 u36 36)⟩⟩,⟨⟨⟨(R Z193 u72 72),Z6826,(R Z193 u72 72),(R Z193 u72 72)⟩,(R (R (R Z1498 u85 85) u89 89) u94 94),(R u101 Z2732 101),Z3787⟩,⟨⟨Z680,Z7025,Z680,Z680⟩,(R u101 Z1901 101),(R Z2907 u116 116),Z4542⟩,⟨⟨Z906,Z7654,Z906,Z906⟩,(R u44 Z2239 44),Z3219,(R (R Z4855 u8 8) u72 72)⟩,⟨⟨(R (R Z1146 u85 85) u94 94),Z7846,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,Z2439,Z3382,Z5400⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5761 u36 36),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1227 u8 8),Z2471,Z3517⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z6875,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,Z1641,Z2797,Z3873⟩,⟨⟨(R u7 Z739 7),(R (R Z7347 u30 30) u94 94),(R u7 Z739 7),(R u7 Z739 7)⟩,Z2011,(R u121 Z2975 121),(R (R Z4748 u8 8) u72 72)⟩,⟨⟨(R u91 Z970 91),(R (R (R (R Z7723 u30 30) u52 52) u94 94) u116 116),(R u91 Z970 91),(R u91 Z970 91)⟩,Z2345,Z3269,(R (R Z4900 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6717,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u91 Z1380 91),(R u121 Z2532 121),Z3613⟩,⟨⟨(R u10 Z576 10),Z6931,(R u10 Z576 10),(R u10 Z576 10)⟩,(R (R u98 (R Z1761 u97 97) 98) u102 102),Z2853,(R (R (R Z4010 u8 8) u36 36) u72 72)⟩,⟨⟨Z784,(R (R Z7394 u52 52) u116 116),Z784,Z784⟩,(R u121 Z2096 121),(R u57 Z3112 57),(R (R Z4770 u8 8) u72 72)⟩,⟨⟨(R Z1037 u116 116),(R (R Z7791 u52 52) u116 116),(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R Z2376 u102 102),Z3294,Z4972⟩⟩,⟨⟨⟨Z141,(R (R Z6789 u52 52) u116 116),Z141,Z141⟩,(R u91 Z1424 91),Z2632,Z3694⟩,⟨⟨Z657,(R (R Z6990 u30 30) u94 94),Z657,Z657⟩,(R u98 Z1845 98),Z2879,Z4158⟩,⟨⟨(R Z824 u72 72),(R (R (R (R Z7518 u30 30) u52 52) u94 94) u116 116),(R Z824 u72 72),(R Z824 u72 72)⟩,(R (R Z2217 u108 108) u123 123),Z3187,(R (R Z4806 u8 8) u72 72)⟩,⟨⟨Z1107,Z7815,Z1107,Z1107⟩,Z2420,Z3351,Z5201⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R (R Z6835 u30 30) u52 52) u94 94) u116 116),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,(R u27 Z1572 27),(R Z2748 u85 85),Z3814⟩,⟨⟨(R u10 Z689 10),Z7029,(R u10 Z689 10),(R u10 Z689 10)⟩,(R u37 Z1959 37),(R u57 Z2916 57),(R Z4578 u36 36)⟩,⟨⟨Z914,Z7662,Z914,Z914⟩,(R u44 (R Z2249 u36 36) 44),Z3245,(R (R (R Z4860 u8 8) u36 36) u72 72)⟩,⟨⟨(R u21 Z1152 21),(R (R Z7851 u52 52) u116 116),(R u21 Z1152 21),(R u21 Z1152 21)⟩,Z2443,Z3388,(R Z5470 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5559,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1197 u71 71) u85 85),Z2450,Z3420⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z6853,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,(R u91 Z1590 91),(R Z2778 u38 38),Z3823⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z7035,(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,(R u37 Z1970 37),(R u121 Z2940 121),(R (R Z4733 u8 8) u72 72)⟩,⟨⟨Z930,(R (R Z7678 u52 52) u116 116),Z930,Z930⟩,(R u101 Z2304 101),Z3257,(R (R Z4874 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5789,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1242,(R Z2482 u108 108),Z3545⟩,⟨⟨(R u27 Z531 27),Z6881,(R u27 Z531 27),(R u27 Z531 27)⟩,Z1652,(R Z2805 u102 102),Z3881⟩,⟨⟨Z760,Z7375,Z760,Z760⟩,(R (R Z2036 u8 8) u36 36),(R u121 Z2980 121),(R (R Z4755 u8 8) u72 72)⟩,⟨⟨Z985,(R (R Z7772 u52 52) u116 116),Z985,Z985⟩,(R Z2354 u38 38),Z3274,(R Z4911 u36 36)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z6727 u52 52) u116 116),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R u98 Z2573 98),Z3644⟩,⟨⟨Z608,(R (R Z6948 u30 30) u94 94),Z608,Z608⟩,(R Z1788 u36 36),Z2858,(R (R Z4042 u8 8) u72 72)⟩,⟨⟨(R Z802 u8 8),(R (R Z7439 u30 30) u94 94),(R Z802 u8 8),(R Z802 u8 8)⟩,(R Z2112 u97 97),(R u121 Z3142 121),(R (R Z4783 u8 8) u72 72)⟩,⟨⟨(R u21 Z1043 21),Z7796,(R u21 Z1043 21),(R u21 Z1043 21)⟩,Z2388,Z3309,Z5022⟩⟩,⟨⟨⟨Z182,Z6804,Z182,Z182⟩,(R u91 Z1429 91),(R (R Z2644 u116 116) u123 123),Z3745⟩,⟨⟨Z670,Z7008,Z670,Z670⟩,(R u37 Z1879 37),Z2893,Z4246⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z7541,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u44 Z2226 44),Z3205,(R (R Z4822 u8 8) u72 72)⟩,⟨⟨Z1134,(R (R Z7838 u52 52) u116 116),Z1134,Z1134⟩,Z2431,Z3359,Z5354⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5736,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1201,(R u44 Z2454 44),Z3469⟩,⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),Z6861,(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,(R u91 Z1597 91),Z2783,Z3830⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z7334,(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,(R u37 (R u7 Z1974 7) 37),(R u57 Z2947 57),(R (R Z4737 u8 8) u72 72)⟩,⟨⟨Z934,(R (R Z7684 u52 52) u116 116),Z934,Z934⟩,(R u101 Z2313 101),(R Z3262 u123 123),(R (R Z4885 u8 8) u72 72)⟩⟩,⟨⟨⟨Z35,Z5847,Z35,Z35⟩,(R Z1252 u72 72),(R Z2487 u108 108),Z3564⟩,⟨⟨(R u91 Z548 91),Z6920,(R u91 Z548 91),(R u91 Z548 91)⟩,(R Z1656 u94 94),Z2830,(R (R Z3982 u8 8) u72 72)⟩,⟨⟨(R Z775 u71 71),Z7386,(R Z775 u71 71),(R Z775 u71 71)⟩,Z2054,(R (R Z3074 u52 52) u59 59),(R (R Z4760 u8 8) u72 72)⟩,⟨⟨Z1016,Z7784,Z1016,Z1016⟩,Z2359,Z3279,Z4928⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6770,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u27 Z1399 27),Z2585,Z3663⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z6976,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,Z1801,Z2863,Z4078⟩,⟨⟨Z809,(R (R Z7475 u52 52) u116 116),Z809,Z809⟩,(R u98 Z2160 98),(R u121 Z3150 121),(R (R Z4792 u8 8) u72 72)⟩,⟨⟨Z1095,Z7807,Z1095,Z1095⟩,Z2403,Z3313,Z5039⟩⟩,⟨⟨⟨(R Z190 u72 72),Z6823,(R Z190 u72 72),(R Z190 u72 72)⟩,(R (R (R Z1494 u85 85) u89 89) u94 94),(R u37 (R u21 Z2710 21) 37),Z3754⟩,⟨⟨Z675,Z7022,Z675,Z675⟩,(R u101 Z1895 101),Z2900,Z4342⟩,⟨⟨(R (R Z878 u85 85) u89 89),(R (R Z7640 u30 30) u94 94),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,(R u44 Z2233 44),(R Z3209 u94 94),(R (R Z4846 u8 8) u72 72)⟩,⟨⟨(R (R Z1143 u85 85) u94 94),(R (R Z7843 u52 52) u116 116),(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,Z2435,Z3376,Z5387⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z5749,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1219,Z2465,Z3475⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z6872,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,(R Z1628 u30 30),Z2790,Z3861⟩,⟨⟨Z728,(R (R Z7339 u52 52) u116 116),Z728,Z728⟩,(R u101 Z1995 101),(R u57 Z2953 57),(R (R Z4744 u8 8) u72 72)⟩,⟨⟨(R u27 Z954 27),(R (R Z7703 u30 30) u94 94),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u101 Z2322 101),Z3266,(R (R Z4891 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z5869,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,(R (R (R Z1358 u74 74) u89 89) u94 94),(R u121 Z2523 121),Z3589⟩,⟨⟨(R u91 Z557 91),(R (R Z6928 u52 52) u116 116),(R u91 Z557 91),(R u91 Z557 91)⟩,(R u98 Z1752 98),Z2839,(R (R Z3998 u8 8) u72 72)⟩,⟨⟨Z780,Z7390,Z780,Z780⟩,(R (R Z2061 u72 72) u102 102),(R (R (R Z3102 u108 108) u116 116) u123 123),(R (R Z4765 u8 8) u72 72)⟩,⟨⟨Z1027,Z7788,Z1027,Z1027⟩,Z2368,Z3291,Z4959⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6776,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u91 Z1421 91),Z2594,Z3689⟩,⟨⟨Z628,(R (R Z6983 u30 30) u94 94),Z628,Z628⟩,(R Z1814 u97 97),Z2873,Z4146⟩,⟨⟨Z816,Z7506,Z816,Z816⟩,Z2207,(R Z3180 u30 30),(R (R Z4799 u8 8) u72 72)⟩,⟨⟨(R u21 Z1101 21),(R (R Z7812 u52 52) u116 116),(R u21 Z1101 21),(R u21 Z1101 21)⟩,Z2412,Z3319,Z5191⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z6827,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,(R u27 Z1554 27),(R u101 Z2734 101),Z3789⟩,⟨⟨(R u10 Z682 10),Z7026,(R u10 Z682 10),(R u10 Z682 10)⟩,(R u101 Z1902 101),(R Z2908 u116 116),Z4546⟩,⟨⟨Z908,(R (R Z7656 u52 52) u116 116),Z908,Z908⟩,(R u44 Z2242 44),(R Z3234 u59 59),(R (R Z4856 u8 8) u72 72)⟩,⟨⟨(R Z1147 u94 94),Z7848,(R Z1147 u94 94),(R Z1147 u94 94)⟩,(R u44 Z2440 44),Z3384,Z5455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5765 u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1229,Z2475,Z3519⟩,⟨⟨(R u10 Z481 10),Z6876,(R u10 Z481 10),(R u10 Z481 10)⟩,Z1642,(R Z2800 u102 102),Z3874⟩,⟨⟨Z751,(R (R (R (R Z7349 u30 30) u52 52) u94 94) u116 116),Z751,Z751⟩,(R (R Z2032 u36 36) u38 38),(R u121 Z2976 121),(R (R Z4749 u8 8) u72 72)⟩,⟨⟨(R u91 Z971 91),(R (R (R (R Z7727 u30 30) u52 52) u94 94) u116 116),(R u91 Z971 91),(R u91 Z971 91)⟩,Z2348,Z3270,(R (R Z4901 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6719,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u91 Z1381 91),(R Z2537 u97 97),Z3615⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R (R Z6935 u30 30) u94 94),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,(R u98 (R Z1762 u97 97) 98),Z2854,(R (R Z4018 u8 8) u72 72)⟩,⟨⟨Z787,Z7395,Z787,Z787⟩,(R u121 Z2100 121),(R u121 Z3132 121),(R (R (R Z4774 u8 8) u36 36) u72 72)⟩,⟨⟨(R Z1038 u116 116),(R (R Z7792 u52 52) u116 116),(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R Z2377 u102 102),Z3298,(R Z5013 u36 36)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z6790,(R Z162 u8 8),(R Z162 u8 8)⟩,(R u91 Z1425 91),Z2633,Z3696⟩,⟨⟨Z665,Z7003,Z665,Z665⟩,(R u98 Z1848 98),(R Z2881 u52 52),Z4178⟩,⟨⟨(R Z825 u72 72),(R (R Z7519 u30 30) u94 94),(R Z825 u72 72),(R Z825 u72 72)⟩,(R (R Z2219 u108 108) u123 123),Z3192,(R (R Z4809 u8 8) u72 72)⟩,⟨⟨Z1108,(R (R Z7833 u52 52) u116 116),Z1108,Z1108⟩,Z2424,Z3352,(R Z5269 u36 36)⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z6837 u30 30) u94 94),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,(R u91 Z1580 91),Z2753,Z3816⟩,⟨⟨Z699,(R (R Z7031 u52 52) u116 116),Z699,Z699⟩,(R u37 Z1960 37),(R u121 Z2931 121),Z4666⟩,⟨⟨Z921,(R (R Z7663 u52 52) u116 116),Z921,Z921⟩,(R u37 Z2278 37),Z3246,(R (R (R Z4861 u8 8) u36 36) u72 72)⟩,⟨(R u7 Z1158 7),Z2444,Z3390,Z5474⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5677,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z1198 u71 71) u85 85),Z2451,Z3441⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z6854,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,(R u91 Z1591 91),(R Z2779 u38 38),Z3824⟩,⟨⟨(R Z719 u74 74),Z7036,(R Z719 u74 74),(R Z719 u74 74)⟩,(R u37 (R u7 Z1971 7) 37),(R u121 Z2942 121),(R (R Z4734 u8 8) u72 72)⟩,⟨⟨Z931,Z7680,Z931,Z931⟩,(R u101 Z2307 101),(R Z3258 u123 123),(R (R Z4876 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5793,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1245,(R Z2483 u108 108),Z3546⟩,⟨⟨(R u91 Z541 91),Z6882,(R u91 Z541 91),(R u91 Z541 91)⟩,(R Z1653 u94 94),Z2806,Z3882⟩,⟨⟨(R Z771 u71 71),Z7383,(R Z771 u71 71),(R Z771 u71 71)⟩,(R (R (R Z2037 u8 8) u36 36) u38 38),(R u121 Z2981 121),(R (R Z4756 u8 8) u72 72)⟩,⟨⟨Z989,Z7774,Z989,Z989⟩,(R Z2355 u38 38),Z3275,Z4914⟩⟩,⟨⟨⟨Z88,Z6728,Z88,Z88⟩,(R u27 Z1395 27),Z2574,Z3645⟩,⟨⟨(R Z612 u74 74),Z6953,(R Z612 u74 74),(R Z612 u74 74)⟩,Z1797,Z2859,(R (R Z4046 u8 8) u72 72)⟩,⟨⟨(R Z803 u8 8),(R (R (R (R Z7440 u30 30) u52 52) u94 94) u116 116),(R Z803 u8 8),(R Z803 u8 8)⟩,Z2117,(R u121 Z3143 121),(R (R Z4785 u8 8) u72 72)⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z7803,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,Z2389,Z3310,Z5026⟩⟩,⟨⟨⟨Z187,Z6805,Z187,Z187⟩,(R u91 Z1430 91),(R (R Z2645 u116 116) u123 123),Z3746⟩,⟨⟨Z671,(R (R Z7012 u52 52) u116 116),Z671,Z671⟩,(R u37 Z1880 37),Z2894,Z4250⟩,⟨⟨(R u1 Z840 1),Z7544,(R u1 Z840 1),(R u1 Z840 1)⟩,(R u44 Z2227 44),(R Z3206 u94 94),(R (R Z4831 u8 8) u72 72)⟩,⟨⟨Z1137,(R (R Z7839 u52 52) u116 116),Z1137,Z1137⟩,Z2432,Z3372,(R Z5375 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5737,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1206,Z2455,Z3470⟩,⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),Z6869,(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,(R u91 Z1598 91),Z2784,Z3854⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z7335,(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,(R u101 Z1985 101),(R u57 Z2948 57),(R (R Z4738 u8 8) u72 72)⟩,⟨⟨Z935,Z7685,Z935,Z935⟩,(R u101 Z2316 101),(R Z3263 u123 123),(R (R Z4886 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5848,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1329 u25 25) u30 30),(R u57 Z2490 57),Z3572⟩,⟨⟨(R u91 Z550 91),(R (R Z6921 u30 30) u94 94),(R u91 Z550 91),(R u91 Z550 91)⟩,Z1657,Z2833,(R (R Z3986 u8 8) u72 72)⟩,⟨⟨(R Z776 u71 71),Z7387,(R Z776 u71 71),(R Z776 u71 71)⟩,(R Z2058 u102 102),(R (R (R Z3099 u108 108) u116 116) u123 123),(R (R Z4761 u8 8) u72 72)⟩,⟨⟨Z1018,Z7785,Z1018,Z1018⟩,Z2361,Z3281,Z4929⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6773,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u27 Z1401 27),(R u98 Z2586 98),Z3665⟩,⟨⟨(R Z616 u108 108),(R (R Z6978 u52 52) u116 116),(R Z616 u108 108),(R Z616 u108 108)⟩,Z1811,Z2867,(R Z4082 u36 36)⟩,⟨⟨Z810,(R (R Z7479 u52 52) u116 116),Z810,Z810⟩,(R (R Z2166 u74 74) u108 108),Z3155,(R (R Z4795 u8 8) u72 72)⟩,⟨⟨(R u21 Z1096 21),(R (R Z7808 u52 52) u116 116),(R u21 Z1096 21),(R u21 Z1096 21)⟩,Z2404,Z3314,(R Z5063 u36 36)⟩⟩,⟨⟨⟨Z191,Z6824,Z191,Z191⟩,(R (R (R Z1495 u85 85) u89 89) u94 94),(R u37 (R u21 Z2716 21) 37),Z3756⟩,⟨⟨(R u10 Z676 10),(R (R Z7023 u52 52) u116 116),(R u10 Z676 10),(R u10 Z676 10)⟩,(R u101 Z1896 101),Z2901,Z4350⟩,⟨⟨Z883,(R (R Z7642 u30 30) u94 94),Z883,Z883⟩,(R u44 Z2235 44),(R Z3210 u94 94),(R (R (R Z4849 u8 8) u36 36) u72 72)⟩,⟨⟨(R Z1144 u85 85),(R (R Z7844 u52 52) u116 116),(R Z1144 u85 85),(R Z1144 u85 85)⟩,(R u44 Z2436 44),Z3378,Z5390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5750,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1224 u8 8),Z2469,Z3495⟩,⟨⟨(R u65 Z443 65),Z6873,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1629 u30 30),Z2792,Z3866⟩,⟨⟨(R u7 Z732 7),Z7341,(R u7 Z732 7),(R u7 Z732 7)⟩,(R u101 Z1996 101),(R u121 Z2973 121),(R (R Z4745 u8 8) u72 72)⟩,⟨⟨(R u91 Z964 91),(R (R (R (R Z7708 u30 30) u52 52) u94 94) u116 116),(R u91 Z964 91),(R u91 Z964 91)⟩,Z2325,Z3267,(R (R Z4898 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5870,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R u121 Z2525 121),Z3591⟩,⟨⟨(R u91 Z558 91),Z6929,(R u91 Z558 91),(R u91 Z558 91)⟩,(R (R u98 (R Z1759 u97 97) 98) u102 102),Z2843,(R (R Z4002 u8 8) u72 72)⟩,⟨⟨Z781,(R (R Z7392 u52 52) u116 116),Z781,Z781⟩,(R (R Z2063 u72 72) u102 102),(R (R (R Z3103 u108 108) u116 116) u123 123),(R (R Z4766 u8 8) u72 72)⟩,⟨⟨Z1029,Z7789,Z1029,Z1029⟩,Z2371,Z3292,Z4963⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6777,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u91 Z1422 91),(R (R Z2616 u52 52) u59 59),Z3690⟩,⟨⟨(R Z640 u5 5),(R (R Z6986 u30 30) u94 94),(R Z640 u5 5),(R Z640 u5 5)⟩,(R Z1815 u97 97),Z2874,(R Z4150 u36 36)⟩,⟨⟨Z819,Z7509,Z819,Z819⟩,Z2211,(R Z3181 u30 30),(R (R Z4804 u8 8) u72 72)⟩,⟨⟨(R u21 Z1102 21),(R (R Z7813 u52 52) u116 116),(R u21 Z1102 21),(R u21 Z1102 21)⟩,Z2415,Z3326,Z5194⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z6830 u30 30) u94 94),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,(R u27 Z1565 27),(R u101 Z2738 101),Z3810⟩,⟨⟨(R u10 Z684 10),(R (R Z7027 u52 52) u116 116),(R u10 Z684 10),(R u10 Z684 10)⟩,(R (R u101 (R Z1904 u97 97) 101) u102 102),(R Z2910 u116 116),Z4550⟩,⟨⟨Z910,Z7657,Z910,Z910⟩,(R u44 (R Z2245 u36 36) 44),Z3239,(R (R Z4857 u8 8) u72 72)⟩,⟨⟨Z1148,(R (R Z7849 u52 52) u116 116),Z1148,Z1148⟩,(R u44 Z2441 44),Z3385,(R Z5465 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5771 u36 36),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1231,Z2476,Z3522⟩,⟨⟨(R u10 Z482 10),(R (R Z6878 u52 52) u116 116),(R u10 Z482 10),(R u10 Z482 10)⟩,Z1649,(R Z2802 u102 102),Z3875⟩,⟨⟨Z753,(R (R Z7351 u30 30) u94 94),Z753,Z753⟩,(R (R (R Z2033 u8 8) u36 36) u38 38),(R u121 Z2977 121),(R (R Z4751 u8 8) u72 72)⟩,⟨⟨(R u91 Z973 91),(R (R (R (R Z7728 u30 30) u52 52) u94 94) u116 116),(R u91 Z973 91),(R u91 Z973 91)⟩,(R Z2350 u38 38),Z3271,(R (R Z4902 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z6722,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,(R u91 Z1387 91),Z2541,Z3619⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z6941,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,(R (R u98 (R Z1763 u97 97) 98) u102 102),Z2855,(R (R Z4022 u8 8) u72 72)⟩,⟨⟨Z789,Z7397,Z789,Z789⟩,(R u121 Z2102 121),(R u121 Z3136 121),(R (R Z4776 u8 8) u72 72)⟩,⟨⟨(R Z1039 u116 116),(R (R Z7793 u52 52) u116 116),(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R Z2379 u102 102),Z3300,(R Z5014 u36 36)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z6794,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,(R u91 Z1426 91),Z2639,Z3727⟩,⟨⟨Z666,(R (R Z7005 u52 52) u116 116),Z666,Z666⟩,Z1851,Z2887,Z4210⟩,⟨⟨(R Z827 u72 72),(R (R Z7520 u30 30) u94 94),(R Z827 u72 72),(R Z827 u72 72)⟩,(R (R Z2220 u108 108) u123 123),Z3195,(R (R Z4810 u8 8) u72 72)⟩,⟨⟨Z1111,Z7835,Z1111,Z1111⟩,Z2427,Z3353,Z5282⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z6850,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,(R u91 Z1584 91),Z2755,Z3817⟩,⟨⟨Z701,(R (R Z7032 u52 52) u116 116),Z701,Z701⟩,(R u37 Z1961 37),(R u121 Z2932 121),Z4722⟩,⟨⟨Z922,Z7665,Z922,Z922⟩,(R u37 Z2284 37),Z3247,(R (R (R Z4865 u8 8) u36 36) u72 72)⟩,⟨(R u21 (R u7 Z1164 7) 21),(R u44 Z2446 44),Z3413,Z5478⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5714 u36 36),(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1199 u71 71),(R u44 Z2452 44),Z3443⟩,⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),Z6855,(R (R u7 (R Z321 u5 5) 7) u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,(R u91 Z1592 91),Z2780,Z3825⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R (R Z7296 u30 30) u94 94),(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,(R u37 Z1972 37),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z4735 u8 8) u72 72)⟩,⟨⟨Z932,(R (R Z7682 u52 52) u116 116),Z932,Z932⟩,(R u101 Z2310 101),(R Z3259 u123 123),(R (R Z4882 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5799,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1250 u72 72),(R Z2484 u108 108),Z3548⟩,⟨⟨(R u91 Z544 91),Z6883,(R u91 Z544 91),(R u91 Z544 91)⟩,(R Z1654 u94 94),Z2813,(R (R Z3974 u8 8) u72 72)⟩,⟨⟨(R Z772 u71 71),(R (R Z7384 u52 52) u116 116),(R Z772 u71 71),(R Z772 u71 71)⟩,Z2043,(R u121 Z2982 121),(R (R Z4757 u8 8) u72 72)⟩,⟨⟨Z1001,Z7782,Z1001,Z1001⟩,Z2356,Z3276,Z4922⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6729,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u27 Z1396 27),(R u98 Z2577 98),Z3647⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z6956,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,Z1799,Z2861,Z4050⟩,⟨⟨Z804,(R (R Z7457 u52 52) u116 116),Z804,Z804⟩,(R u44 (R u10 Z2130 10) 44),(R u121 Z3144 121),(R (R Z4787 u8 8) u72 72)⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R (R Z7804 u52 52) u116 116),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,Z2392,Z3311,Z5029⟩⟩,⟨⟨⟨(R Z188 u72 72),Z6820,(R Z188 u72 72),(R Z188 u72 72)⟩,Z1447,Z2700,Z3749⟩,⟨⟨(R u10 Z672 10),Z7013,(R u10 Z672 10),(R u10 Z672 10)⟩,(R u37 Z1885 37),Z2895,Z4314⟩,⟨⟨(R u65 Z859 65),Z7555,(R u65 Z859 65),(R u65 Z859 65)⟩,(R u44 Z2229 44),(R Z3207 u94 94),(R (R Z4840 u8 8) u72 72)⟩,⟨⟨Z1140,Z7840,Z1140,Z1140⟩,Z2433,Z3373,Z5382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5747,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1208,Z2463,Z3471⟩,⟨⟨(R u7 (R Z326 u5 5) 7),(R (R Z6870 u52 52) u116 116),(R u7 (R Z326 u5 5) 7),(R u7 (R Z326 u5 5) 7)⟩,Z1606,Z2786,Z3859⟩,⟨⟨Z724,Z7337,Z724,Z724⟩,(R u101 Z1986 101),(R u57 Z2950 57),(R (R (R Z4741 u8 8) u36 36) u72 72)⟩,⟨⟨(R u27 Z941 27),(R (R Z7699 u30 30) u94 94),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u101 Z2317 101),Z3264,(R (R Z4887 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z5849,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R (R (R Z1354 u74 74) u89 89) u94 94),(R u121 Z2516 121),Z3575⟩,⟨⟨(R u91 Z554 91),Z6923,(R u91 Z554 91),(R u91 Z554 91)⟩,(R Z1658 u94 94),Z2836,(R (R Z3990 u8 8) u72 72)⟩,⟨⟨Z777,(R (R Z7388 u52 52) u116 116),Z777,Z777⟩,(R (R Z2059 u72 72) u102 102),(R (R Z3100 u116 116) u123 123),(R (R Z4762 u8 8) u72 72)⟩,⟨⟨Z1021,Z7786,Z1021,Z1021⟩,Z2362,Z3282,Z4934⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6774,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u27 Z1402 27),(R u98 Z2587 98),Z3666⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z6979,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,(R Z1812 u97 97),Z2868,Z4094⟩,⟨⟨Z813,Z7488,Z813,Z813⟩,Z2170,Z3158,(R (R Z4796 u8 8) u72 72)⟩,⟨⟨(R u21 Z1098 21),Z7810,(R u21 Z1098 21),(R u21 Z1098 21)⟩,Z2409,Z3315,Z5066⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z6825 u52 52) u116 116),(R Z192 u72 72),(R Z192 u72 72)⟩,(R (R Z1496 u89 89) u94 94),(R u101 Z2729 101),Z3778⟩,⟨⟨(R u10 Z678 10),Z7024,(R u10 Z678 10),(R u10 Z678 10)⟩,(R u101 Z1897 101),Z2905,Z4526⟩,⟨⟨Z898,Z7652,Z898,Z898⟩,(R u44 Z2236 44),Z3211,(R (R Z4852 u8 8) u72 72)⟩,⟨⟨(R (R Z1145 u85 85) u94 94),(R (R Z7845 u52 52) u116 116),(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,Z2438,Z3380,Z5394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5751,(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z1225 u8 8),Z2470,Z3508⟩,⟨⟨(R u65 Z450 65),(R (R Z6874 u52 52) u116 116),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1640,Z2794,Z3868⟩,⟨⟨(R u7 Z733 7),(R (R Z7344 u30 30) u94 94),(R u7 Z733 7),(R u7 Z733 7)⟩,(R u101 Z1998 101),(R u121 Z2974 121),(R (R Z4747 u8 8) u72 72)⟩,⟨⟨(R u91 Z967 91),(R (R (R (R Z7719 u30 30) u52 52) u94 94) u116 116),(R u91 Z967 91),(R u91 Z967 91)⟩,Z2329,Z3268,(R (R Z4899 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z5871,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u91 Z1379 91),(R u121 Z2529 121),Z3596⟩,⟨⟨Z565,Z6930,Z565,Z565⟩,(R (R u98 (R Z1760 u97 97) 98) u102 102),Z2847,(R (R Z4006 u8 8) u72 72)⟩,⟨⟨Z783,(R (R Z7393 u52 52) u116 116),Z783,Z783⟩,(R u121 Z2093 121),(R u57 Z3106 57),(R (R Z4767 u8 8) u72 72)⟩,⟨⟨Z1032,Z7790,Z1032,Z1032⟩,Z2374,Z3293,(R Z4969 u36 36)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6778,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u91 Z1423 91),(R (R Z2618 u52 52) u59 59),Z3691⟩,⟨⟨Z648,(R (R (R (R Z6988 u30 30) u52 52) u94 94) u116 116),Z648,Z648⟩,(R Z1817 u97 97),Z2875,Z4154⟩,⟨⟨Z822,(R (R Z7513 u30 30) u94 94),Z822,Z822⟩,Z2214,Z3186,(R (R Z4805 u8 8) u72 72)⟩,⟨⟨(R u21 Z1105 21),(R (R Z7814 u52 52) u116 116),(R u21 Z1105 21),(R u21 Z1105 21)⟩,Z2418,Z3327,Z5199⟩⟩,⟨⟨⟨Z247,(R (R Z6833 u30 30) u94 94),Z247,Z247⟩,(R u27 Z1570 27),(R u101 Z2740 101),Z3811⟩,⟨⟨Z686,Z7028,Z686,Z686⟩,Z1958,(R Z2911 u116 116),(R Z4562 u36 36)⟩,⟨⟨Z913,Z7658,Z913,Z913⟩,(R u44 Z2246 44),Z3240,(R (R Z4858 u8 8) u72 72)⟩,⟨⟨(R u21 (R u7 Z1151 7) 21),(R (R Z7850 u52 52) u116 116),(R u21 (R u7 Z1151 7) 21),(R u21 (R u7 Z1151 7) 21)⟩,(R u44 Z2442 44),Z3386,(R Z5466 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5772 u36 36),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1238,Z2477,Z3524⟩,⟨⟨(R u10 Z485 10),(R (R Z6879 u52 52) u116 116),(R u10 Z485 10),(R u10 Z485 10)⟩,Z1650,(R Z2803 u102 102),Z3876⟩,⟨⟨Z754,Z7367,Z754,Z754⟩,(R (R (R Z2034 u8 8) u36 36) u38 38),(R u121 Z2978 121),(R (R Z4752 u8 8) u72 72)⟩,⟨⟨(R u91 Z977 91),(R (R (R (R Z7729 u30 30) u52 52) u94 94) u116 116),(R u91 Z977 91),(R u91 Z977 91)⟩,(R Z2351 u38 38),Z3272,(R (R Z4903 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6725,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u91 Z1388 91),(R (R Z2564 u34 34) u52 52),Z3620⟩,⟨⟨(R u44 Z583 44),(R (R Z6942 u52 52) u116 116),(R u44 Z583 44),(R u44 Z583 44)⟩,Z1765,Z2856,(R (R Z4034 u8 8) u72 72)⟩,⟨⟨Z796,(R (R Z7430 u52 52) u116 116),Z796,Z796⟩,(R u121 Z2106 121),(R u121 Z3137 121),(R (R Z4777 u8 8) u72 72)⟩,⟨⟨(R Z1040 u116 116),Z7794,(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R Z2380 u102 102),Z3302,(R Z5018 u36 36)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z6795 u30 30) u94 94),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,(R u91 Z1427 91),(R (R Z2641 u116 116) u123 123),Z3729⟩,⟨⟨Z668,Z7006,Z668,Z668⟩,(R u98 Z1857 98),Z2888,(R Z4214 u36 36)⟩,⟨⟨(R Z828 u72 72),Z7534,(R Z828 u72 72),(R Z828 u72 72)⟩,(R (R Z2221 u108 108) u123 123),Z3198,(R (R Z4815 u8 8) u72 72)⟩,⟨⟨Z1114,Z7836,Z1114,Z1114⟩,Z2429,Z3355,Z5292⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z6851,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,(R u91 Z1585 91),(R Z2776 u38 38),Z3818⟩,⟨⟨Z706,(R (R Z7033 u52 52) u116 116),Z706,Z706⟩,(R u37 (R u7 Z1962 7) 37),(R u121 Z2933 121),Z4726⟩,⟨⟨Z925,(R (R Z7674 u52 52) u116 116),Z925,Z925⟩,(R u37 Z2285 37),Z3251,(R (R (R Z4867 u8 8) u36 36) u72 72)⟩,⟨Z1183,(R u44 Z2447 44),Z3415,Z5491⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18878 ok18878)
