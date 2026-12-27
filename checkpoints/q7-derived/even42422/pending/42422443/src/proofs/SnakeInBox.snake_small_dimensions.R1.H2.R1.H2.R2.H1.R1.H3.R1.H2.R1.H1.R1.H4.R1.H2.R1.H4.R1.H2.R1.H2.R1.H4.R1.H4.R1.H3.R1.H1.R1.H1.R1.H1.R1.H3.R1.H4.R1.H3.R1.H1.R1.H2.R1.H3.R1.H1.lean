import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s21759 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138550948364346) (lf 57349) (lf 57349)) (node (lf 15503515783) (lf 8191048001141289992206) (lf 15503515783) (lf 15503515783)) (lf 16846119067) (lf 9408965512754617893054)) (node (node (lf 1171595) (lf 6641611585233067819048) (lf 1171595) (lf 1171595)) (node (lf 93696104730989123072213014) (lf 120957285662756) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 1053968771944571042) (lf 3277083)) (node (node (lf 10404224882845128286226) (lf 9150621013826612281444) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 139100906021045) (lf 1135039063399415980) (lf 3342701)) (node (node (lf 8191210140627843104918) (lf 7231844327605877866504) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 13490495625) (lf 2089207) (lf 109962437615656))) (node (node (node (lf 1204359) (lf 138554572243056) (lf 1204359) (lf 1204359)) (node (lf 1342130966965370924) (lf 130851414065166) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 139103053717661) (lf 70926889394241)) (node (node (lf 86871016292486) (lf 8486529186987256873000) (lf 86871016292486) (lf 86871016292486)) (node (lf 3825639449) (lf 140750642741316) (lf 3825639449) (lf 3825639449)) (lf 1099004218327990436) (lf 3326251)) (node (node (lf 51129505521691) (lf 990890333842407438) (lf 51129505521691) (lf 51129505521691)) (lf 9298023808193998979228) (lf 1144046262788374758) (lf 3539327)) (node (node (lf 88521357631641) (lf 9445615746041636225032) (lf 88521357631641) (lf 88521357631641)) (lf 16175079625) (lf 16980599019) (lf 1008923973604081750))) (node (node (node (lf 1155205) (lf 9150359765465805717532) (lf 1155205) (lf 1155205)) (node (lf 130303739076749) (lf 103364428267546) (lf 130303739076749) (lf 130303739076749)) (lf 1144037465621479638) (lf 141304224555201)) (node (node (lf 12147990681) (lf 9150593961442522431532) (lf 12147990681) (lf 12147990681)) (node (lf 1531963) (lf 9445732872617296904260) (lf 1531963) (lf 1531963)) (lf 8121098281) (lf 3227973)) (node (node (lf 10805813389) (lf 16577822828) (lf 10805813389) (lf 10805813389)) (lf 17114325151) (lf 2023669) (lf 15301959780)) (node (node (lf 1017911383462019235) (lf 8707556834106585333772) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 14295916741) (lf 139105067180253) (lf 94568469331996))) (node (node (node (lf 1171591) (lf 9150593952646429409308) (lf 1171591) (lf 1171591)) (node (lf 130854635823246) (lf 90170691190816) (lf 130854635823246) (lf 130854635823246)) (lf 141302345490653) (lf 3293449)) (node (node (lf 14429708439) (lf 9298185939426093072448) (lf 14429708439) (lf 14429708439)) (lf 33539064504365) (lf 13429788193594314408036) (lf 3277149)) (node (node (lf 52228882915343) (lf 8190984947447971807240) (lf 52228882915343) (lf 52228882915343)) (lf 1459221260487139394) (lf 8121131093) (lf 1134992877333479452)) (node (node (lf 125906229502117) (lf 140746884644876) (lf 125906229502117) (lf 125906229502117)) (lf 6510256153) (lf 9445872510601273245884) (lf 117659019165736)))) (node (node (node (node (lf 155655) (lf 131954281152576) (lf 155655) (lf 155655)) (node (lf 92919941079177) (lf 6936696425724523053070) (lf 92919941079177) (lf 92919941079177)) (lf 68725718605909) (lf 70927023841377)) (node (node (lf 147337511018500) (lf 900822191330246696) (lf 147337511018500) (lf 147337511018500)) (node (lf 1515671) (lf 140748495257636) (lf 1515671) (lf 1515671)) (lf 6778560549) (lf 3178785)) (node (node (lf 102815008792731) (lf 9372063014101892137072) (lf 102815008792731) (lf 102815008792731)) (lf 139101174472885) (lf 62129856897071) (lf 3408241)) (node (node (lf 1318945) (lf 103363220307976) (lf 1318945) (lf 1318945)) (lf 876623) (lf 1056889) (lf 1008908580441292858))) (node (node (node (lf 1335443) (lf 139654889193596) (lf 1335443) (lf 1335443)) (node (lf 4094009381) (lf 8781496933888400261134) (lf 4094009381) (lf 4094009381)) (lf 1135028616763703452) (lf 116061638510497148659695712)) (node (node (lf 1204243) (lf 9150620980841263448104) (lf 1204243) (lf 1204243)) (node (lf 8120639513) (lf 140752253354076) (lf 8120639513) (lf 8120639513)) (lf 16040911075) (lf 3424567)) (node (node (lf 33537319477261) (lf 12013748250) (lf 33537319477261) (lf 33537319477261)) (lf 8523358271) (lf 1974385) (lf 10470121500)) (node (node (lf 123705863954585) (lf 8781650052977196253192) (lf 123705863954585) (lf 123705863954585)) (lf 1966304) (lf 17114816731) (lf 1144037459983581280))) (node (node (node (lf 1613957) (lf 7084360458003596869660) (lf 1613957) (lf 1613957)) (node (lf 129753983254668) (lf 129752707727386) (lf 129753983254668) (lf 129753983254668)) (lf 1144036915530088606) (lf 9482770506747171569856)) (node (node (lf 954848893111255172) (lf 1035937877135769646) (lf 954848893111255172) (lf 954848893111255172)) (lf 138001528627387) (lf 7449976939) (lf 3162443)) (node (node (lf 121506840682637) (lf 17181335680) (lf 121506840682637) (lf 121506840682637)) (lf 11806492703664705568800) (lf 2007219) (lf 17046790270)) (node (node (lf 88253503491431971867082756) (lf 6936696424625011425292) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 16443416773) (lf 141304224719037) (lf 125354795368476))) (node (node (node (lf 9740061028098481635332) (lf 9150666010240467468316) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1532083) (lf 107762877497376) (lf 1532083) (lf 1532083)) (lf 141302345490593) (lf 3244301)) (node (node (lf 2214797321) (lf 1117015866312949856) (lf 2214797321) (lf 2214797321)) (lf 68723570860077) (lf 13429788193594314358828) (lf 3211615)) (node (node (lf 105014166282395) (lf 78074452492296) (lf 105014166282395) (lf 105014166282395)) (lf 125908377215173) (lf 16980582645) (lf 810734803673841694)) (node (node (lf 8412526037914533249156) (lf 8191237151226128269324) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1794139) (lf 115457138711704186634747966) (lf 131952670539816)))) (node (node (node (node (lf 548883) (lf 16644636792) (lf 548883) (lf 548883)) (node (lf 92919873962120) (lf 8781370833098833657870) (lf 92919873962120) (lf 92919873962120)) (lf 12839492374438441861148) (lf 70927023808577)) (node (node (lf 85771370446980) (lf 1026930677478359080) (lf 85771370446980) (lf 85771370446980)) (node (lf 1564839) (lf 122058407919676) (lf 1564839) (lf 1564839)) (lf 125909316706469) (lf 3195173)) (node (node (lf 6862900449933387776138) (lf 882803942382665736) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 103915996946589) (lf 110621361578709332299202606) (lf 3187075)) (node (node (lf 53328528793625) (lf 129751499767816) (lf 53328528793625) (lf 53328528793625)) (lf 1486246157188972610) (lf 1153058410315284664) (lf 109964048818240))) (node (node (node (lf 4630585349) (lf 6862900449926877265948) (lf 4630585349) (lf 4630585349)) (node (lf 7315365933) (lf 8191345238716696985614) (lf 7315365933) (lf 7315365933)) (lf 105785658228184424664121374) (lf 141304359002337)) (node (node (lf 1728659) (lf 6862999537914772619308) (lf 1728659) (lf 1728659)) (node (lf 16711622837) (lf 130857722298476) (lf 16711622837) (lf 16711622837)) (lf 8121016421) (lf 3350935)) (node (node (lf 10805813403) (lf 16577232932) (lf 10805813403) (lf 10805813403)) (lf 12953575599) (lf 8657969261) (lf 11678081070)) (node (node (lf 123708011454621) (lf 7231763265011608305676) (lf 123708011454621) (lf 123708011454621)) (lf 14698602707) (lf 2072701) (lf 1144050654123114616))) (node (node (node (lf 1543577607) (lf 7896071240443822080028) (lf 1543577607) (lf 1543577607)) (node (lf 4228243471) (lf 8191237158922709663770) (lf 4228243471) (lf 4228243471)) (lf 53332690051105) (lf 3252619)) (node (node (lf 954862087519273092) (lf 9371954891426951331886) (lf 954862087519273092) (lf 954862087519273092)) (lf 9224227824150620029082) (lf 16040960235) (lf 3293515)) (node (node (lf 14832607389) (lf 1112519962998456388) (lf 14832607389) (lf 14832607389)) (lf 869299194305118368) (lf 2056419) (lf 1008889888743620632)) (node (node (lf 99517413499043) (lf 8707601870102859120652) (lf 99517413499043) (lf 99517413499043)) (lf 14430134423) (lf 139104664527069) (lf 13423067166))) (node (node (node (lf 1188972293469052934) (lf 9372062967922403770396) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 11363716797751741530148) (lf 130852622024736) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 17248821409) (lf 3162383)) (node (node (lf 12416458905) (lf 1117019164847833190) (lf 12416458905) (lf 12416458905)) (lf 68723839311925) (lf 139104127639781) (lf 3342687)) (node (node (lf 122606352326799) (lf 6936669400828223897608) (lf 122606352326799) (lf 122606352326799)) (lf 15503909065) (lf 16980549861) (lf 954849991749959710)) (node (node (lf 11342766243) (lf 9445723834631716569100) (lf 11342766243) (lf 11342766243)) (lf 14967087323) (lf 141304358887647) (lf 13423198254)))) (node (node (node (node (lf 1138821) (lf 139653010145376) (lf 1138821) (lf 1138821)) (node (lf 7181033517) (lf 107761669537806) (lf 7181033517) (lf 7181033517)) (lf 139103322218715) (lf 70926889590881)) (node (node (lf 1216014782356905990) (lf 1135017068535447592) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 2023591) (lf 120959433146436) (lf 2023591) (lf 2023591)) (lf 134705543946405) (lf 3162411)) (node (node (lf 8043618172539877081226) (lf 9529876494) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 9298023808194401697964) (lf 132507192058031) (lf 3539325)) (node (node (lf 10625756950164884652056) (lf 8117414143935113560072) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 15705260170) (lf 8389615723) (lf 1116998270033264704))) (node (node (node (lf 9463472261) (lf 9150341751067296202780) (lf 9463472261) (lf 9463472261)) (node (lf 59926403915789) (lf 6936696432321592819738) (lf 59926403915789) (lf 59926403915789)) (lf 123710025162911) (lf 141304358904033)) (node (node (lf 12147957907) (lf 8412553061706957799468) (lf 12147957907) (lf 12147957907)) (node (lf 12416524441) (lf 8781641074365243818044) (lf 12416524441) (lf 12416524441)) (lf 8121016361) (lf 3522881)) (node (node (lf 12684861595) (lf 16577495108) (lf 12684861595) (lf 12684861595)) (lf 12819325087) (lf 17248952559) (lf 1638539)) (node (node (lf 1008911880453062808) (lf 6936669403027247153164) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 1744981) (lf 68726792364093) (lf 13423018008))) (node (node (node (lf 11208302727) (lf 1008916278163537948) (lf 11208302727) (lf 11208302727)) (node (lf 131404458745999) (lf 9445723842328297963546) (lf 131404458745999) (lf 131404458745999)) (lf 6510321697) (lf 3178761)) (node (node (lf 14429659287) (lf 1117002671636545600) (lf 14429659287) (lf 14429659287)) (lf 35738222026805) (lf 16846282987) (lf 3277145)) (node (node (lf 52229017165851) (lf 6051162634893771505672) (lf 52229017165851) (lf 52229017165851)) (lf 1153027620231119008) (lf 1859763) (lf 954848892238331932)) (node (node (lf 95119098552453) (lf 120955675049996) (lf 95119098552453) (lf 95119098552453)) (lf 5839167513) (lf 9445872513900345131196) (lf 138549069316126))) (node (node (node (lf 7379454317793297612932) (lf 1117002669354844190) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12685058213) (lf 8191237162221244547104) (lf 12685058213) (lf 12685058213)) (lf 15369789603) (lf 3293455)) (node (node (lf 17044376608787) (lf 9298240000213807661152) (lf 17044376608787) (lf 17044376608787)) (lf 95509714830349899919622172) (lf 139104396091565) (lf 3195245)) (node (node (lf 122606218076303) (lf 8781343808202534502408) (lf 122606218076303) (lf 122606218076303)) (lf 14362935430) (lf 16443547829) (lf 1080950781316562974)) (node (node (lf 11745419427) (lf 84671925010446) (lf 11745419427) (lf 11745419427)) (lf 14967070931) (lf 9445881521099734106334) (lf 102266661453876))))) (node (node (node (node (node (lf 155653) (lf 116561118134336) (lf 155653) (lf 155653)) (node (lf 1384489) (lf 8707556835206096961550) (lf 1384489) (lf 1384489)) (lf 9224371956933029675162) (lf 2105473)) (node (node (lf 1269899) (lf 8412499016312405999656) (lf 1269899) (lf 1269899)) (node (lf 1515699) (lf 122056797306916) (lf 1515699) (lf 1515699)) (lf 1876069) (lf 3293467)) (node (node (lf 10404368998033204142098) (lf 9150666049822886068324) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 139100906021037) (lf 1135037413930598572) (lf 3260783)) (node (node (lf 8191210140627843104910) (lf 8117288043145546956808) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1646729) (lf 2023655) (lf 837764098019508268))) (node (node (node (lf 1335431) (lf 139654083887216) (lf 1335431) (lf 1335431)) (node (lf 1342130966965354530) (lf 140747018862606) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 1135030266232520916) (lf 70926621089857)) (node (node (lf 95667109314694) (lf 8855464068462118993960) (lf 95667109314694) (lf 95667109314694)) (node (lf 8120639541) (lf 122060555403356) (lf 8120639541) (lf 8120639541)) (lf 9003074083391570215076) (lf 3440943)) (node (node (lf 33537051025421) (lf 1112510063769780238) (lf 33537051025421) (lf 33537051025421)) (lf 1564735) (lf 1080995317913796782) (lf 3178881)) (node (node (lf 106113677910173) (lf 8191345235418162102280) (lf 106113677910173) (lf 106113677910173)) (lf 16107962568) (lf 16980599003) (lf 1117010364661170262))) (node (node (node (lf 11074117765) (lf 6862972507520915324956) (lf 11074117765) (lf 11074117765)) (node (lf 130304812884109) (lf 107762474844186) (lf 130304812884109) (lf 130304812884109)) (lf 1008928926708973726) (lf 141303956250817)) (node (node (lf 14295474329) (lf 7822284274044454305838) (lf 14295474329) (lf 14295474329)) (node (lf 4094124059) (lf 9445804930211334963268) (lf 4094124059) (lf 4094124059)) (lf 1621361843396968488) (lf 3260741)) (node (node (lf 12684894365) (lf 15973376110) (lf 12684894365) (lf 12684894365)) (lf 70922862567457) (lf 2056437) (lf 16107266160)) (node (node (lf 1351717) (lf 8781343810401557757964) (lf 1351717) (lf 1351717)) (lf 134705007206597) (lf 139105067180221) (lf 95667980976156))) (node (node (node (lf 1237127) (lf 8486529180390187106332) (lf 1237127) (lf 1237127)) (node (lf 1071961176664227982) (lf 7231862355198526914592) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 123710025212065) (lf 3326217)) (node (node (lf 14429642887) (lf 9150666030031676768320) (lf 14429642887) (lf 14429642887)) (lf 33539064504349) (lf 13429734148749317144620) (lf 3293533)) (node (node (lf 86441664369572064459407374) (lf 8707493781512778776584) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 1459212463387459588) (lf 8121131061) (lf 756691608145297438)) (node (node (lf 6641602578041397330052) (lf 7231970430594467725324) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8120967193) (lf 2089087) (lf 123156577386536)))) (node (node (node (node (lf 286727) (lf 136352327729216) (lf 286727) (lf 286727)) (node (lf 101716168319113) (lf 7231844330904412749838) (lf 101716168319113) (lf 101716168319113)) (lf 68725987057693) (lf 70927023841345)) (node (node (lf 147337511141389) (lf 8412553059507934543912) (lf 147337511141389) (lf 147337511141389)) (node (lf 1564851) (lf 8781641061171104284708) (lf 1564851) (lf 1564851)) (lf 59930162274341) (lf 3211553)) (node (node (lf 120407194837147) (lf 9372081028500401651824) (lf 120407194837147) (lf 120407194837147)) (lf 106115557073053) (lf 69826572574767) (lf 3424627)) (node (node (lf 35736342749213) (lf 107761266884616) (lf 35736342749213) (lf 35736342749213)) (lf 745539) (lf 141303956283577) (lf 1080966174479351866))) (node (node (node (lf 729663413244969092) (lf 7084252369413516525592) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 3020201997) (lf 8191237152325639897102) (lf 3020201997) (lf 3020201997)) (lf 1135030266232471708) (lf 116061638501487749844697152)) (node (node (lf 5570256915) (lf 9150666016837537234984) (lf 5570256915) (lf 5570256915)) (node (lf 12953526453) (lf 129757271130206) (lf 12953526453) (lf 12953526453)) (lf 16040911015) (lf 3506487)) (node (node (lf 51129505521677) (lf 12013797408) (lf 51129505521677) (lf 51129505521677)) (lf 4228341807) (lf 7584211053) (lf 10604339230)) (node (node (lf 123708011454623) (lf 9445804897225986129928) (lf 123708011454623) (lf 123708011454623)) (lf 16107962568) (lf 17114816699) (lf 1117024658312331376))) (node (node (node (lf 13221798021) (lf 9297969746852769595420) (lf 13221798021) (lf 13221798021)) (node (lf 129754989961356) (lf 130852219371546) (lf 129754989961356) (lf 129754989961356)) (lf 1843297) (lf 9482770506746634698944)) (node (node (lf 954862087519273106) (lf 1117002670428586030) (lf 954862087519273106) (lf 954862087519273106)) (lf 138001394393243) (lf 893035) (lf 3195211)) (node (node (lf 121508719763613) (lf 17180917879) (lf 121508719763613) (lf 121508719763613)) (lf 106115557171361) (lf 2056439) (lf 711652313336627224)) (node (node (lf 88255274378863047984037892) (lf 8117288045344570212364) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1098999269653364932) (lf 141304224653533) (lf 136349911810076))) (node (node (node (lf 1188963496369373188) (lf 9298239962830412316700) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1466531) (lf 120957017227296) (lf 1466531) (lf 1466531)) (lf 17248821469) (lf 3260685)) (node (node (lf 10805780631) (lf 1080989268317175908) (lf 10805780631) (lf 10805780631)) (lf 68723570860061) (lf 132507057873125) (lf 3277151)) (node (node (lf 122606352326811) (lf 8781289765007005958152) (lf 122606352326811) (lf 122606352326811)) (lf 116561655931012) (lf 16712114405) (lf 837756401438113822)) (node (node (lf 8412526040113556504708) (lf 8781532961585907662860) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 6376104027) (lf 115457138711704186634616894) (lf 136350717116456)))) (node (node (node (node (lf 548899) (lf 17047289982) (lf 548899) (lf 548899)) (node (lf 101166412513416) (lf 90169483231246) (lf 101166412513416) (lf 101166412513416)) (lf 12839492372788973043740) (lf 70927023743041)) (node (node (lf 94567463469188) (lf 1035937876733116456) (lf 94567463469188) (lf 94567463469188)) (node (lf 1564823) (lf 129754989428796) (lf 1564823) (lf 1564823)) (lf 134706081079493) (lf 3227941)) (node (node (lf 8043492070650799079562) (lf 12013633548) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 139100905971885) (lf 132507192090855) (lf 3219847)) (node (node (lf 53330676293663) (lf 130851011411976) (lf 53330676293663) (lf 53330676293663)) (lf 1925339) (lf 136905708437688) (lf 963875882702389312))) (node (node (node (lf 2483134469) (lf 900812294920142876) (lf 2483134469) (lf 2483134469)) (node (lf 7315234829) (lf 8781641049076476379150) (lf 7315234829) (lf 7315234829)) (lf 123710025195735) (lf 141304359002305)) (node (node (lf 10403111059) (lf 7084360466799689891884) (lf 10403111059) (lf 10403111059)) (node (lf 12953526441) (lf 140753327095916) (lf 12953526441) (lf 12953526441)) (lf 6913040425) (lf 3375425)) (node (node (lf 103914654638235) (lf 12617932860) (lf 103914654638235) (lf 103914654638235)) (lf 12953575583) (lf 1657395039200723052) (lf 12080734260)) (node (node (lf 123708011454617) (lf 8707502790911056789516) (lf 123708011454617) (lf 123708011454617)) (lf 14430134419) (lf 70926889492573) (lf 1144052853146370172))) (node (node (node (lf 2617319431) (lf 8855301932278463594524) (lf 2617319431) (lf 2617319431)) (node (lf 7449468943) (lf 8781532969282489057306) (lf 7449468943) (lf 7449468943)) (lf 8657838175) (lf 3318163)) (node (node (lf 5838675991) (lf 8486529190285791756334) (lf 5838675991) (lf 5838675991)) (lf 1126003273486450842) (lf 15906726115) (lf 3342667)) (node (node (lf 8117414157133615939724) (lf 1071977669606621276) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1153027620231151800) (lf 2056403) (lf 1116976279800709144)) (node (node (lf 125905692565667) (lf 8781388846397831544844) (lf 125905692565667) (lf 125905692565667)) (lf 1108007568553951382) (lf 139104664527037) (lf 123155906297886))) (node (node (node (lf 1188972293469052932) (lf 9372080982320913285148) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 12685090997) (lf 140748226822176) (lf 12685090997) (lf 12685090997)) (lf 1153045214564941984) (lf 3211535)) (node (node (lf 12416393353) (lf 1117024662405972080) (lf 12416393353) (lf 12416393353)) (lf 35738221912093) (lf 139104127639725) (lf 3514795)) (node (node (lf 122608365609119) (lf 7231817306008113594376) (lf 122608365609119) (lf 122608365609119)) (lf 15503794311) (lf 16980549845) (lf 963857191004717086)) (node (node (lf 11745435815) (lf 8781650055176219508748) (lf 11745435815) (lf 11745435815)) (lf 14832853203) (lf 141304358756543) (lf 123156980039726)))) (node (node (node (node (lf 1204357) (lf 131956697071716) (lf 1204357) (lf 1204357)) (node (lf 7181017123) (lf 120955809267726) (lf 7181017123) (lf 7181017123)) (lf 123709890977949) (lf 70926889590849)) (node (node (lf 1216014783430647814) (lf 1144024267790204968) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 2023575) (lf 122058944790596) (lf 2023575) (lf 2023575)) (lf 1099008066820260036) (lf 3195179)) (node (node (lf 1286173) (lf 12013649934) (lf 1286173) (lf 1286173)) (lf 9298023808194401697948) (lf 140203907735727) (lf 3359103)) (node (node (lf 87046201075363972919820312) (lf 8781496930589865377800) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (lf 7449862223) (lf 8389615675) (lf 1135012668542779456))) (node (node (node (lf 1122437) (lf 6641602571436743295004) (lf 1122437) (lf 1122437)) (node (lf 59927477723149) (lf 8117288053041151606810) (lf 59927477723149) (lf 59927477723149)) (lf 140202833862815) (lf 141304358904001)) (node (node (lf 12147990675) (lf 8855274919476792344620) (lf 12147990675) (lf 12147990675)) (node (lf 16711622825) (lf 8191345268403510935620) (lf 16711622825) (lf 16711622825)) (lf 8121098341) (lf 3547567)) (node (node (lf 14832345243) (lf 14765416540) (lf 14832345243) (lf 14832345243)) (lf 17114325179) (lf 17248952557) (lf 14228217940)) (node (node (lf 303139) (lf 7231817308207136849932) (lf 303139) (lf 303139)) (lf 6241820741) (lf 114852675792889672658419772) (lf 123155503644696))) (node (node (node (lf 1122439) (lf 1035937875927810076) (lf 1122439) (lf 1122439)) (node (lf 104465350049934) (lf 8781650062872800903194) (lf 104465350049934) (lf 104465350049934)) (lf 70925010313249) (lf 3211529)) (node (node (lf 10671546515) (lf 8855446067257749012544) (lf 10671546515) (lf 10671546515)) (lf 35738222026797) (lf 1126030764565946594) (lf 3178845)) (node (node (lf 52229017165839) (lf 76974940848136) (lf 52229017165839) (lf 52229017165839)) (lf 1153027620096901280) (lf 1728691) (lf 963856091493089308)) (node (node (lf 125905692598437) (lf 122055186694156) (lf 125905692598437) (lf 125905692598437)) (lf 8120967255) (lf 9445872513900345000124) (lf 139648580960286))) (node (node (node (lf 900812294652502150) (lf 8412490009113151242280) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 16443220149) (lf 8781641058972081029152) (lf 16443220149) (lf 16443220149)) (lf 15772475619) (lf 3326223)) (node (node (lf 32437673631771) (lf 9372026976508780085344) (lf 32437673631771) (lf 32437673631771)) (lf 106115557187765) (lf 139104127590573) (lf 3244397)) (node (node (lf 122608365592731) (lf 6051252706886319079432) (lf 122608365592731) (lf 122608365592731)) (lf 15436677254) (lf 16443416757) (lf 1116979578335592478)) (node (node (lf 15503515811) (lf 6936669404126758780942) (lf 15503515811) (lf 15503515811)) (lf 16846151899) (lf 9445881521099734106302) (lf 105565196386356))))) (node (node (node (node (node (lf 286725) (lf 117660629778496) (lf 286725) (lf 286725)) (node (lf 2751766537) (lf 6051252710184853962766) (lf 2751766537) (lf 2751766537)) (lf 1810525) (lf 70927023841401)) (node (node (lf 1155085) (lf 900818892795314216) (lf 1155085) (lf 1155085)) (node (lf 1564857) (lf 129753378816036) (lf 1564857) (lf 1564857)) (lf 7315693637) (lf 3326235)) (node (node (lf 10404369013426501156891) (lf 9150666050922397696102) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 106115557138605) (lf 1135039063399366828) (lf 3285391)) (node (node (lf 8191210140627843072142) (lf 90169080578056) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 13490495625) (lf 2023639) (lf 109962840858670))) (node (node (node (lf 1204363) (lf 138555109113976) (lf 1204363) (lf 1204363)) (node (lf 1342130966965370914) (lf 7231970431693979353102) (lf 1342130966965370914) (lf 1342130966965370914)) (lf 1008927827197329564) (lf 70926620958785)) (node (node (lf 95668115988618) (lf 9150611973642008690728) (lf 95668115988618) (lf 95668115988618)) (node (lf 4362543129) (lf 129757136912476) (lf 4362543129) (lf 4362543129)) (lf 1099008066820014244) (lf 3391797)) (node (node (lf 51129237069837) (lf 1071955127135223822) (lf 51129237069837) (lf 51129237069837)) (lf 4362592315) (lf 1144046262788374702) (lf 3211649)) (node (node (lf 123705863954589) (lf 8781641045777941495816) (lf 123705863954589) (lf 123705863954589)) (lf 1835208) (lf 16980598971) (lf 1117015862219309152))) (node (node (node (lf 13221601413) (lf 7084333436405832597532) (lf 13221601413) (lf 13221601413)) (node (lf 103365704188044) (lf 120956614574106) (lf 103365704188044) (lf 103365704188044)) (lf 1144037465621479582) (lf 141303419248833)) (node (node (lf 14295670941) (lf 9298023799943902789678) (lf 14295670941) (lf 14295670941)) (node (lf 8254873627) (lf 8781650099156684619868) (lf 8254873627) (lf 8254873627)) (lf 1621361844068057128) (lf 3293509)) (node (node (lf 14832378013) (lf 16577839214) (lf 14832378013) (lf 14832378013)) (lf 11806492703664705601592) (lf 2007267) (lf 16644137080)) (node (node (lf 55528357437477) (lf 9445426597056309575692) (lf 55528357437477) (lf 55528357437477)) (lf 14832804037) (lf 141304224719085) (lf 116558702215196))) (node (node (node (lf 1368199) (lf 9150611967044938924060) (lf 1368199) (lf 1368199)) (node (lf 434227) (lf 8781388857392947822624) (lf 434227) (lf 434227)) (lf 17248821471) (lf 3178765)) (node (node (lf 7895918115861830975622) (lf 9298239982621621616704) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 68723570860085) (lf 13429788193594314407980) (lf 3342685)) (node (node (lf 88521357615255) (lf 8781280757807751200776) (lf 88521357615255) (lf 88521357615255)) (lf 1459221259480481796) (lf 8389566549) (lf 774706006654812190)) (node (node (lf 8412526040113757855906) (lf 8117414146134136815628) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1549291054145634328) (lf 70927023726687) (lf 125355600674856)))) (node (node (node (node (lf 548871) (lf 138551351017536) (lf 548871) (lf 548871)) (node (lf 828755251310133384) (lf 8117288046444081840142) (lf 828755251310133384) (lf 828755251310133384)) (lf 12839492374438441861204) (lf 70927023808625)) (node (node (lf 1206988891270258692) (lf 8412580081105698816040) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1466535) (lf 107764756545596) (lf 1466535) (lf 1466535)) (lf 130307497681093) (lf 3277089)) (node (node (lf 120407194820755) (lf 12013600776) (lf 120407194820755) (lf 120407194820755)) (lf 139101174472877) (lf 110620845065368920025317422) (lf 3252619)) (node (node (lf 53328528793629) (lf 120955406614536) (lf 53328528793629) (lf 53328528793629)) (lf 876611) (lf 140754200477940) (lf 1116994971498381370))) (node (node (node (lf 872488965) (lf 6862945483724127797272) (lf 872488965) (lf 872488965)) (node (lf 7315234853) (lf 8707745986390446866446) (lf 7315234853) (lf 7315234853)) (lf 1826911) (lf 141304359002361)) (node (node (lf 1237139) (lf 900815594528817196) (lf 1237139) (lf 1237139)) (node (lf 12416622761) (lf 130856782774366) (lf 12416622761) (lf 12416622761)) (lf 1108016365720846502) (lf 3178813)) (node (node (lf 51131384602653) (lf 16577200160) (lf 51131384602653) (lf 51131384602653)) (lf 8523341883) (lf 70926084202605) (lf 11275427880)) (node (node (lf 106113677893785) (lf 6051171644292049518604) (lf 106113677893785) (lf 106113677893785)) (lf 14430150867) (lf 16846250171) (lf 1135039056821846128))) (node (node (node (lf 1105927) (lf 7084387479601361141788) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 140747824168986) (lf 1433647) (lf 1433647)) (lf 6510338141) (lf 9482770504547611443392)) (node (node (lf 954862087250788484) (lf 9150593962542034059310) (lf 954862087250788484) (lf 954862087250788484)) (lf 855787295844221082) (lf 909419) (lf 3244363)) (node (node (lf 12684861581) (lf 17181892736) (lf 12684861581) (lf 12684861581)) (lf 141300197728417) (lf 2023635) (lf 864774700667502616)) (node (node (lf 95119098552483) (lf 90169349013516) (lf 95119098552483) (lf 95119098552483)) (lf 1761367) (lf 141304224653501) (lf 92369580261406))) (node (node (node (lf 1188972292462395396) (lf 9372026939125384740892) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1466515) (lf 122056528871456) (lf 1466515) (lf 1466515)) (lf 15101304993) (lf 3293453)) (node (node (lf 10268893321) (lf 1117018065336205412) (lf 10268893321) (lf 10268893321)) (lf 35738221977645) (lf 139104396091627) (lf 3293535)) (node (node (lf 88521357582479) (lf 9445372551661757775880) (lf 88521357582479) (lf 88521357582479)) (lf 125357748953220) (lf 16712114389) (lf 864777999202385950)) (node (node (lf 8412526040113757855876) (lf 8191345237617185357836) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 6241869851) (lf 115457138711701987074490430) (lf 125355869110316)))) (node (node (node (node (lf 9518817198302440767492) (lf 136354475212896) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 101166412497032) (lf 9445471634152094990350) (lf 101166412497032) (lf 101166412497032)) (lf 12839492374438441811996) (lf 70927023611969)) (node (node (lf 94568470126730) (lf 1080973873006903336) (lf 94568470126730) (lf 94568470126730)) (node (lf 2023615) (lf 130854501072956) (lf 2023615) (lf 2023615)) (lf 134706081079461) (lf 3309861)) (node (node (lf 8043618172539944263818) (lf 16577036300) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 139100905906333) (lf 140203907735787) (lf 3391869)) (node (node (lf 53330676293661) (lf 140746616209416) (lf 53330676293661) (lf 53330676293661)) (lf 1794187) (lf 140754200477880) (lf 1008911878976176192))) (node (node (node (lf 4630618117) (lf 8412471988117571960860) (lf 4630618117) (lf 4630618117)) (node (lf 33538124849165) (lf 9445732842930482954254) (lf 33538124849165) (lf 33538124849165)) (lf 140202833862875) (lf 141304358969569)) (node (node (lf 14161240211) (lf 7084387488397454164012) (lf 14161240211) (lf 14161240211)) (node (lf 12953526425) (lf 140753461313646) (lf 12953526425) (lf 12953526425)) (lf 8121098343) (lf 3408193)) (node (node (lf 121506840682651) (lf 16577429564) (lf 121506840682651) (lf 121506840682651)) (lf 17114341567) (lf 141303419363565) (lf 12483387450)) (node (node (lf 864779649745649816) (lf 5903651734897633214476) (lf 864779649745649816) (lf 864779649745649816)) (lf 14698569875) (lf 70926889492541) (lf 92369177608216))) (node (node (node (lf 9597689991) (lf 9150449837458353291292) (lf 9597689991) (lf 9597689991)) (node (lf 11142328850567594819598) (lf 8191345245313766752282) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 6510338081) (lf 3547567)) (node (node (lf 10268893331) (lf 9150611976940543574062) (lf 10268893331) (lf 10268893331)) (lf 1126004372998078618) (lf 16846266603) (lf 3178841)) (node (node (lf 1302559) (lf 1112519964609069148) (lf 1302559) (lf 1302559)) (lf 9445602264933595545760) (lf 2056371) (lf 1134990678310223896)) (node (node (lf 125906229436579) (lf 103363488743436) (lf 125906229436579) (lf 125906229436579)) (lf 6510272597) (lf 139104127525053) (lf 131951999451166))) (node (node (node (lf 900803497552822404) (lf 1026930676807270430) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12416622757) (lf 8117414157129253093408) (lf 12416622757) (lf 12416622757)) (lf 15504023779) (lf 3244303)) (node (node (lf 828750302635278472) (lf 1135043458961997944) (lf 828750302635278472) (lf 828750302635278472)) (lf 68723839311901) (lf 139104396091621) (lf 3309929)) (node (node (lf 87421577519247) (lf 8117261021547782684680) (lf 87421577519247) (lf 87421577519247)) (lf 15503908999) (lf 16980549813) (lf 1008893187278503966)) (node (node (lf 11342766215) (lf 9445732841830971326476) (lf 11342766215) (lf 11342766215)) (lf 16846135515) (lf 140204578824415) (lf 136351119769646)))) (node (node (node (node (lf 1335429) (lf 136354743648356) (lf 1335429) (lf 1335429)) (node (lf 1342104577880981538) (lf 122055320911886) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 139103322218709) (lf 70926889525345)) (node (node (lf 1216014783430770703) (lf 8265096200508301541416) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 9076653869361316282518) (lf 129755526299716) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 1099008066820260004) (lf 3260715)) (node (node (lf 18143888236557) (lf 9530433550) (lf 18143888236557) (lf 18143888236557)) (lf 9298023808194401632412) (lf 131407411994799) (lf 3383707)) (node (node (lf 10625756967207516225564) (lf 8191237149027105013768) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 6375989263) (lf 8523833403) (lf 1144019867797536832))) (node (node (node (lf 11074084997) (lf 6862963500321660567580) (lf 11074084997) (lf 11074084997)) (node (lf 103915460010125) (lf 90170288537626) (lf 103915460010125) (lf 103915460010125)) (lf 122610245099679) (lf 141304224751841)) (node (node (lf 14295474323) (lf 9297996777246626889772) (lf 14295474323) (lf 14295474323)) (node (lf 16711622809) (lf 8781641078763290329156) (lf 16711622809) (lf 16711622809)) (lf 7584129065) (lf 3178821)) (node (node (lf 103914386186381) (lf 16577691740) (lf 103914386186381) (lf 103914386186381)) (lf 12819226783) (lf 140753663541484) (lf 14362435670)) (node (node (lf 11208532131) (lf 8117261023746805940236) (lf 11208532131) (lf 11208532131)) (lf 121510330785989) (lf 141304224768237) (lf 131951596797976))) (node (node (node (lf 10134610055) (lf 1117002669220626460) (lf 10134610055) (lf 10134610055)) (node (lf 130854635823270) (lf 9445732849527552720922) (lf 130854635823270) (lf 130854635823270)) (lf 8657838113) (lf 3227913)) (node (node (lf 14429642899) (lf 9150593972437638709312) (lf 14429642899) (lf 14429642899)) (lf 35738222026781) (lf 1941613) (lf 3195229)) (node (node (lf 17044242358287) (lf 6936606350433440595976) (lf 17044242358287) (lf 17044242358287)) (lf 565315) (lf 9224480056518695862450) (lf 1008892084880957468)) (node (node (lf 125905424130181) (lf 129751768203276) (lf 125905424130181) (lf 125905424130181)) (lf 6510272537) (lf 9445872513899808129212) (lf 13423149096))) (node (node (node (lf 900812294652502148) (lf 8486276985408123666472) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 16443154597) (lf 103365099356196) (lf 16443154597) (lf 16443154597)) (lf 15504007331) (lf 3162395)) (node (node (lf 50029859676187) (lf 9298276029010826690656) (lf 50029859676187) (lf 50029859676187)) (lf 106115557187741) (lf 1135039063399416036) (lf 3260781)) (node (node (lf 7010483411371519295630) (lf 87970057289736) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 15436791942) (lf 1040503) (lf 1134993976845107230)) (node (node (lf 11745419399) (lf 7231817309306648477710) (lf 11745419399) (lf 11745419399)) (lf 14967070875) (lf 9445881521099733975230) (lf 138550545711156))))) (node (node (node (node (node (lf 548869) (lf 123158187999296) (lf 548869) (lf 548869)) (node (lf 3825541129) (lf 87970459942926) (lf 3825541129) (lf 3825541129)) (lf 68725987057755) (lf 70927023841393)) (node (node (lf 147336437276676) (lf 8412526037910170271784) (lf 147336437276676) (lf 147336437276676)) (node (lf 1515687) (lf 130852890460196) (lf 1515687) (lf 1515687)) (lf 7315693605) (lf 3490079)) (node (node (lf 10404369013426366930962) (lf 9298276037806919712880) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 106115557138589) (lf 1957999) (lf 3309935)) (node (node (lf 8191210140077751713934) (lf 8781388844198808289288) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 745551) (lf 2039929) (lf 864793392365174842))) (node (node (node (lf 1335435) (lf 139654620758136) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 8117414147233648443406) (lf 1417261) (lf 1417261)) (lf 1135030266232520860) (lf 70926084087873)) (node (node (lf 783713206178758790) (lf 8855473075661373751336) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8120705081) (lf 130856648556636) (lf 8120705081) (lf 8120705081)) (lf 1892455) (lf 3359031)) (node (node (lf 51131384569883) (lf 1112519959374577678) (lf 51131384569883) (lf 51131384569883)) (lf 4362592287) (lf 1144046262788341934) (lf 10201686040)) (node (node (lf 106113677910169) (lf 9445723832432693313544) (lf 106113677910169) (lf 106113677910169)) (lf 1966280) (lf 17114816747) (lf 1135030260728823904))) (node (node (node (lf 1351813) (lf 6862999529118679597084) (lf 1351813) (lf 1351813)) (node (lf 129754989961380) (lf 122056126218266) (lf 129754989961380) (lf 129754989961380)) (lf 1144037465621446814) (lf 9482770506747171700928)) (node (node (lf 810733705035399300) (lf 1026930677881012270) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 105016045559963) (lf 9445804944504986124382) (lf 105016045559963) (lf 105016045559963)) (lf 1925227) (lf 3342661)) (node (node (lf 103914654638221) (lf 17180917811) (lf 103914654638221) (lf 103914654638221)) (lf 96718788228421268288241696) (lf 2007251) (lf 16912572540)) (node (node (lf 55528894341157) (lf 87970325725196) (lf 55528894341157) (lf 55528894341157)) (lf 16443482325) (lf 141304224719069) (lf 117658213859356))) (node (node (node (lf 1122313) (lf 9150620974244193681436) (lf 1122313) (lf 1122313)) (node (lf 1482931) (lf 103364830920736) (lf 1482931) (lf 1482931)) (lf 15101321377) (lf 3195149)) (node (node (lf 1253401) (lf 9298276011418640646208) (lf 1253401) (lf 1253401)) (lf 33539064438813) (lf 13429788191944845590572) (lf 3162463)) (node (node (lf 88521357615247) (lf 5903597689503081414664) (lf 88521357615247) (lf 88521357615247)) (lf 11953940565910645915652) (lf 8389566517) (lf 783713205909569566)) (node (node (lf 8412490009117514285188) (lf 8781496932788888633356) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1549304248956256280) (lf 115457138711704186634747998) (lf 126455112319016)))) (node (node (node (node (lf 286739) (lf 139650862661696) (lf 286739) (lf 286739)) (node (lf 101166412513444) (lf 8707583856803861233678) (lf 101166412513444) (lf 101166412513444)) (lf 12839366271999406669852) (lf 70927023808609)) (node (node (lf 774704907278172292) (lf 1008916278968844328) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1466519) (lf 120958896275516) (lf 1466519) (lf 1466519)) (lf 130307497681061) (lf 3178789)) (node (node (lf 120409073901723) (lf 16577003528) (lf 120409073901723) (lf 120409073901723)) (lf 139101174472861) (lf 110621361578709332567638062) (lf 3449251)) (node (node (lf 35736342749209) (lf 122054918258696) (lf 35736342749209) (lf 35736342749209)) (lf 876635) (lf 1153058410315284664) (lf 1135009370007896122))) (node (node (node (lf 2483101701) (lf 1008916277895102488) (lf 2483101701) (lf 2483101701)) (node (lf 4094009357) (lf 8781532962685419290638) (lf 4094009357) (lf 4094009357)) (lf 105784551419033653416149022) (lf 141304359002353)) (node (node (lf 1269907) (lf 9297942734051098345516) (lf 1269907) (lf 1269907)) (node (lf 12416622745) (lf 140752387571806) (lf 12416622745) (lf 12416622745)) (lf 7584145509) (lf 3309885)) (node (node (lf 51131384569869) (lf 12013830180) (lf 51131384569869) (lf 51131384569869)) (lf 12953575611) (lf 8657969263) (lf 11543863340)) (node (node (lf 123705863938201) (lf 78074720927756) (lf 123705863938201) (lf 123705863938201)) (lf 14698586323) (lf 16846119099) (lf 1135043454868357240))) (node (node (node (lf 1006706695) (lf 9297996768450533867548) (lf 1006706695) (lf 1006706695)) (node (lf 3154436111) (lf 8117414153830718210074) (lf 3154436111) (lf 3154436111)) (lf 70925010329693) (lf 3162371)) (node (node (lf 954862087519223940) (lf 9298167915131978907694) (lf 954862087519223940) (lf 954862087519223940)) (lf 1126004373065261234) (lf 876643) (lf 3260747)) (node (node (lf 14832345229) (lf 1071964475467087940) (lf 14832345229) (lf 14832345229)) (lf 141300197695649) (lf 2023603) (lf 963853892469833752)) (node (node (lf 125905424130211) (lf 7231862344203410636812) (lf 125905424130211) (lf 125905424130211)) (lf 14967038163) (lf 141304224522429) (lf 105563719991326))) (node (node (node (lf 9740061028098481635332) (lf 9298275991627431346204) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11363716799950966136882) (lf 129753110380576) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 141302345474209) (lf 3326221)) (node (node (lf 10805780617) (lf 1080990367828803686) (lf 10805780617) (lf 10805780617)) (lf 35738221977629) (lf 132507057873069) (lf 3318163)) (node (node (lf 105014166282383) (lf 84671522357256) (lf 105014166282383) (lf 105014166282383)) (lf 125358554259588) (lf 16712114357) (lf 109961767116830)) (node (node (lf 1368103) (lf 8781641047976964751372) (lf 1368103) (lf 1368103)) (lf 6376087579) (lf 141304358985967) (lf 105564793733166)))) (node (node (node (node (lf 1106053) (lf 138553498501216) (lf 1106053) (lf 1106053)) (node (lf 3959808045) (lf 103363622961166) (lf 3959808045) (lf 3959808045)) (lf 123709890978005) (lf 70926889590897)) (node (node (lf 1171471) (lf 1117002670025932840) (lf 1171471) (lf 1171471)) (node (lf 1368215) (lf 140750105870396) (lf 1368215) (lf 1368215)) (lf 130307497435301) (lf 3326245)) (node (node (lf 8043618171440365453450) (lf 806232303759261710) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 7084401006900703232156) (lf 132507192090799) (lf 3416479)) (node (node (lf 53330676293657) (lf 7231970428395444469768) (lf 53330676293657) (lf 53330676293657)) (lf 1925259) (lf 8523849851) (lf 1080969473014235200))) (node (node (node (lf 4630814725) (lf 8486258964412544385052) (lf 4630814725) (lf 4630814725)) (node (lf 59927477723173) (lf 87971265249306) (lf 59927477723173) (lf 59927477723173)) (lf 123710025195679) (lf 141304358969537)) (node (node (lf 10537345171) (lf 8264979109117012951084) (lf 10537345171) (lf 10537345171)) (node (lf 16711688377) (lf 8117450201319434911804) (lf 16711688377) (lf 16711688377)) (lf 7584145449) (lf 3440961)) (node (node (lf 10537361549) (lf 13154803780) (lf 10537361549) (lf 10537361549)) (lf 12819325103) (lf 16175194349) (lf 12886040640)) (node (node (lf 1008911880453079196) (lf 84671790792716) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 981902380739747986) (lf 70926889361469) (lf 105563317338136))) (node (node (node (lf 10134560903) (lf 9298023790048298139676) (lf 10134560903) (lf 10134560903)) (node (lf 131403384938639) (lf 8781641055673546145818) (lf 131403384938639) (lf 131403384938639)) (lf 8657838173) (lf 3383707)) (node (node (lf 10671562903) (lf 7084387492795500675124) (lf 10671562903) (lf 10671562903)) (lf 1548349) (lf 16040943843) (lf 3227993)) (node (node (lf 18144022454287) (lf 5239505895649074839560) (lf 18144022454287) (lf 18144022454287)) (lf 1153027620231151776) (lf 1859795) (lf 711654512359882780)) (node (node (lf 99517413531813) (lf 107761535320076) (lf 99517413531813) (lf 99517413531813)) (lf 8120885333) (lf 9445872513900345131228) (lf 136350046027806))) (node (node (node (lf 900812293645844612) (lf 1080973872335814686) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 134702591025317) (lf 8781496943784004911136) (lf 134702591025317) (lf 134702591025317)) (lf 15772459235) (lf 3260687)) (node (node (lf 1269787) (lf 9150666047623862812768) (lf 1269787) (lf 1269787)) (lf 33538661785629) (lf 132507057823917) (lf 3178861)) (node (node (lf 105014032031887) (lf 8191047997842755108872) (lf 105014032031887) (lf 105014032031887)) (lf 15436792008) (lf 16443547861) (lf 1026907585788018718)) (node (node (lf 15503532199) (lf 9445804899425009385484) (lf 15503532199) (lf 15503532199)) (lf 14832853147) (lf 140204578824383) (lf 139649654702126)))) (node (node (node (node (lf 1138823) (lf 136355548954736) (lf 1138823) (lf 1138823)) (node (lf 1342130966160048162) (lf 129751902421006) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 139103322218653) (lf 70926889525313)) (node (node (lf 9961593105864873598982) (lf 8412724196293774934056) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 4362543157) (lf 130855037943876) (lf 4362543157) (lf 4362543157)) (lf 1062975421309026468) (lf 3309867)) (node (node (lf 33537319477275) (lf 16577052686) (lf 33537319477275) (lf 33537319477275)) (lf 9298010295745849426076) (lf 140203773452463) (lf 3441023)) (node (node (lf 10625756967207516209176) (lf 8781532959386884407304) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 7449731087) (lf 17114833147) (lf 136352864755832))) (node (node (node (lf 13221568645) (lf 7084324429206577840156) (lf 13221568645) (lf 13221568645)) (node (lf 130304812884133) (lf 8781388854094412939290) (lf 130304812884133) (lf 130304812884133)) (lf 140202699579551) (lf 141304224686273)) (node (node (lf 10537345157) (lf 1026930677746794540) (lf 10537345157) (lf 10537345157)) (node (lf 9150449853405299277976) (lf 8781650085962545086532) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 8120999977) (lf 3195205)) (node (node (lf 121508719730843) (lf 15839158380) (lf 121508719730843) (lf 121508719730843)) (lf 17114325167) (lf 111830139851395718072385586) (lf 15033524320)) (node (node (lf 15235063971) (lf 8191048000041778364428) (lf 15235063971) (lf 15235063971)) (lf 14832804051) (lf 141304224768189) (lf 86871887822876))) (node (node (node (lf 11208351879) (lf 1135017067730141212) (lf 11208351879) (lf 11208351879)) (node (lf 130853629116558) (lf 9445804907121590779930) (lf 130853629116558) (lf 130853629116558)) (lf 15101321437) (lf 3260681)) (node (node (lf 10671546503) (lf 9298167925027583557696) (lf 10671546503) (lf 10671546503)) (lf 68723839311931) (lf 68727060930605) (lf 3244381)) (node (node (lf 34636696870927) (lf 7231754255613330292744) (lf 34636696870927) (lf 34636696870927)) (lf 1613893) (lf 8389599349) (lf 1116978478823964700)) (node (node (lf 99517413499013) (lf 130851279847436) (lf 99517413499013) (lf 99517413499013)) (lf 8120885273) (lf 9335178535360133824700) (lf 116559507521576))) (node (node (node (lf 1155211) (lf 8855211866882985787432) (lf 1155211) (lf 1155211)) (node (lf 9002857885867424759972) (lf 107763145932836) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 15772442787) (lf 3195163)) (node (node (lf 50031738724379) (lf 8855473108646722584676) (lf 50031738724379) (lf 50031738724379)) (lf 103916399665325) (lf 1080994218402152620) (lf 3309933)) (node (node (lf 8191075032088930599054) (lf 6936696422425988169736) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1646789) (lf 2040055) (lf 1144001176099864606)) (node (node (lf 15503581351) (lf 8117261024846317568014) (lf 15503581351) (lf 15503581351)) (lf 14698569883) (lf 9445881518900173848766) (lf 105565599039546))))))
set_option maxRecDepth 524288 in
private def p21759 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1caa2cbc08106622d1a2afc76d08ca0a82285c34908ca137e150872a858b020c03f82c5136e04ac52243498312020c040817f08ca06245a2824f0b62034c15487b30f2e0e843c843118106020417ac289050a05f2154c08301020c42127c24f01a6182c1548189168a1d22154c24f01a6187c15484de849f0aa41278189010601fc040860308ca05fc19483490efe142c14f834505ae0bd40a98756853f020c040846502fe0a7c15382a50ed21dec3a5856f0949142e2cb857d01060624040846502fe0ca430186b30e3a1c6c2f4850704be1d9c28584df8ef20e843b743498652180c03f8b430c7218d43b587790ef6166c16f82a70abe0d1435c86bb0e3216ec26084bb09ba137c3b187770eca076c1244329864a0ca43b58b430efd0b1608e812113b10aa6150846501a6187c3a1825187421ce2127c45f049e0a8423582508543020c04082a1148e055c50e42a1810602040ac815b13f10946069860b0c361dfc3bd858115f6063a127c1890106020422f817e83430fbc0b0810282bf0a4c1ac415d96c60222069c0811446252c4a3808302ba1cac0d0815f0e6209441278253058a1ca40d28b4502fe1d2421684390bda1cf438d871f0e3a1c3c35986a903b21c9c069828105520a843a286b50e650766041808101ae03040be873306720ccc39a81d90e6d0b160ae872b0342020c526807f13c204740928a7308da2aa20f7c7130d7d057e0ae872b0342020c526807f13c2020419e825b052e05f40c381a508c62cec394415d810629340408a2302c22abc0ab8a7302ba057c4a5807f13c2251c16284631552049439481af03621c9c39b82a506921adc359870f0e3a1aa438d828103de093c398825f04b6141c19f85ed0e910b160418a4d0102288c0b08aaf02ae29cc0aa839516c211145a187350586050c54b41a18102020c0d082c50e6e0c461998359051205f2162cb5b0102288c0d08a730e52020c0bf842d129629341ca80d50e92110419480e102fa0ce419e87350e620b141618253042e179c54b872f0e360c4438e87330d6607620d0cb6103421cea5b5c9050cc91cee4a6873f0e4e0f8c1f087450e7615b42c64b6586ba00d45b2808696d30f8c3934b618e522d6e0418a4d00fe27841ca811b024604740928b5b152e29cc55485d5163210945b08ab315420ee41198b6786ba02245b2c36316c719bc35886c696c301fc4f08395006a2c645504b5f867a096c14b817c96bb2b4404e4b5b8106293403f89e1072a046c2138b3b824a2aa221fc081167503560c48083004e006400f808116b205fc21f834102fa035439f81970e4d2d6639581930e7d063e395818f0e4d2d5e0c9874a96ab063c0cb87748eab1e9c0cb875496a70cf412d418b8e52062c3954b518e6e1d1430887488b1f15fc2c74b4f8afe16425a6c1f304b52cf62a985da96730cfc29147b180fe2ce23cec7b1167a1e725a1c33b168509be132826e96971cdc3118742969316042cf85f88317062c39b4b2d883e06c4041807f16591eb63d6861b0c2e1e5a3d6c7ad0c461e6a5a3c359050e096a5a2c083010210ec0bf4b43810609a42d582d4968313e42ee479d8f3a18943d44b3f8ae2176a0c8c1910ed92cf630786110f292cee28d825e965f020c1348b2e967313e41254b3781ae0d040be418381ae0ccc0be417f82fe0a4c0c14b3583322cce33387130d152ca61a08b28966315d42ed478d85861e3232ac6550d712cbe19782cc9653020c04080e116511ad62bf856f0562163a352c6b50e2e1a92353c5ab0bf9195e32b86a705012cb618781529657155414e47b38f66187c303879c8f671e6c30987b2965310fc0c34b2784ce09fa592c22b045a2772591ca8504662732130c2330996139212fc25f052209822f0c3f7022517762f085430bb92c8613485a505a52c7e2c280d9075a0f4a58ec5710bbe2c6e2a8849c95f309a416644a58afe2be224fc58303f611f4256435b893e1514252435786b60a141ab48e391c6241c3058908963305141e28424962f0ae41094b1580862bca589c0f5028305045874b1181862c3e03f8041012105ce07a817305391bd615a81a701e9194e32986f4812701fc120804301252c365768b0b95de2c2637d86c18e1a1b02583c29106a52c16020814f01212c0e15b85948d4701141b6425584aa0a04351870f0d510aee2bf82ba960301fc022809285770aec2ca47b18f621e9430a8798842b085414985fe95ff150c2a983ca842b16041e985530bf10846108828704292bf615d859281ab035c06a8443072a00aa57dc2bd0b292be615e859295ef02040514af58ad61632579c07f01252bc6388869895df0d74242803106c9194604486690ca21b041b24aed890a138a575c66b15d31c143704ae786ba122c01b836495cb00bc102806c8d3f194c34f4ae389a20e62570c6c50d2b1bbc34a4adf87f2157256ec53709a213fa34dc7130d352b6e04d88ab91561a6a56cc49d0a6e12b256bc3fd0731077601981dd011116462b485908d231a44389865a95ab1a64388866495a714dc1d34ad18cca2b3e3888670920b1c4433e48ab8e2619ca349c6ff0dde19b20eec1cb0cd21c3434940bf816e02fc01541cf839e077401548a99156241425e88a8915712bc25988aa959b07dc2564acb81b20f4a564c06306f9076614f82d9068907360e681d90055) (ReplayFast.packedGroup 6 0x118c58c45ed8b4a0b3a0ecc1d90d3117ae22784108afb0e242be45e988e20a822f3c0ef00e917261c282fa8b7f11941d4459d85860be22cbc6b10cdd1656382868c8b271c4c36e459195d210422bec2c3044115861f884448abf0fc42f884610889142e096841089bf020c224c0af0bc110fe04080550141102e016808887c716142c0844087bb0a342ac84ac87b700b403643498e0a1a02194c5f108890c8e01f8078862316fc2e4855c861f16e411d812f09ca1a4c045430989ca0c1e17486e285ff09b4135802a85fb1a4c27242fb80920f141b542eb82da05bc14e42e98dde1bfa15cc2b901e90b3628a8398858b03741e942bd8b020cec35342b78b0217f213fc26905fe09fc166804703a20aa6057802a82fb020c134817c854314e41d4429f8f5a1e643d7861f0f5509be2bf859284a30264127c06b0ce207663888658834f118c2134197809e064604486670e26196c035418d8da60e420c1c46d084d05f619c82cc81f705f43a3818d036206cc0d581830e561ca4041807f003200940c8873501f626dc0638279060a28f4115872e8323006401281d8831b1d1c0c680d302fa0e540418019004a1cfc0cb86090c3a0adc3a4874316860cd421f873506a61cc412784270e52102c522821703221cbc0d38305018d093e18582170e5d076617d80c6835b1c3432e41978e8a186439f41958afe2c0a0c7c57f0b2906360be834d165e0e5c03f87470e6a060c0ca81a30e56065c17282e90e661cbc122824b03c213f43218745031e06320cbc72b069a060c1ca80830102290450b818f02c21d1454886370889065639f8747072a109c394840b05d62a3a0c7c34d03061cfc597873501f61ca40d68b68831b1d1c041807f14820b9417487330e5e09140eb81e10e5a12fc3a04183965e1cd404181b103561ca439582eb01f629020bec397010205f40c6818f0c8a060c12f83310327096c0ff8520830703040408a07072e14940c1418f8182020c51b80d305520d5c2cb818f06b20cbc0c8c72b0e621cd407d82170e520c2c397418f82fa063415b83490e8d06365a18335168a063c395417d818202045038083146e06340b08a6d02fa2d0c19a818f8182020c51b807f138e009c00c80810e6a0b0c07d8a670e520c2c183872f042e08ac3988a61169a078a0c6c0c10102281c041872b02fe0aa40c7817d0be2060e398825314e103060c18747031a03040c4830f03260d5a0c6c18d018206240ca81910327064c060863f075106560c98183072a0bf43b0419383061d1c0c680c1031219040c8c2a90e55063606081830312006401282a103221ca40c682c50e8e1cfc230841d06ae0c240674191854203040c18191031205f43a3830f0c660d5a0c8c0c103062cb43a3417d872a111431a84408183060c060874681ab1c4c37c40c181aa062406083110322064c0c4808301020e540bf844101c205f419c8323085a1cfc39b87490e6a06540cb857d0b3a1ca439385eb0e4219540ec41938c062d3c3ce419183061d1c0c880c101060624040817f08720c4406a819301a618f43a285e70e4d064e3018b4f16a1064606a874901820624041808101ae05f419c87350b3a15f40c1874706460a540bf842d0322034c2f584610e360b1438e87290d6607620c8c60303222d420c7c08301022d7a060c0d501821cdc0698183072a064c15084490e9218442c2818f0e8a06443a341938efe1df4308877b0afe06440c740c181aa0e54060844505422d643b640c18abe063c30181830312020c03f846508d60a84162829f0efa0ca43ab863d02a61dec06180c105ae1dc43b483450ac21a9413740d5831203545a285e881ab093c0c485e9168a060c06a863108ca0a843be40d583061d1c0698581032203545a5874481ab060c0c480830102035431786390f361e9c0c98755166e1df2127c18f0e6d035612880d308ba03543ca4191857a16420c1c24f07b6060c3ca80d507b6093c0c18795031206441d485b10106007c04087a909be182c18880d702fa034c14a82910a720f7432441838312093c0c883a9010602041f1863b0306137e1ed824f072a1dd422282a087c7064415a818906b20cd428543db87c6064412785b10312020c00f808107b605fc18880d702fa0a5414885f306661924325853907bb03d42c98545095a0e0c1bd43db8e56093c1ca82a1088a093c0c985ed0e6d064612784df07b62ca40c883dd0bdb18ec1d443dd87ba0f8e22e80d287bb093c39f43db89be093c0c485ed07b61d443d083dd0f2a0aa431b83df0f490f7612780d509bd0f6e26f85ed0312093c1ee874f01aa1d34154863707b61d4a1eec4df032e11741f183dd01a61e8c31b87928bdb093c1ca84430bd9137e1278189072a020c04084df088205fc2f6c2a10ee61dd41ee874a89bf17b41278189072a18d422284de8c6b020c040833301c205f22f6c24f0b6206241ca808300320094040819102fe0c4422085850bda19242c9856d0ade03322f6c58501a616543ce419183221e545aa8750832306445ab874c8323065c0c845e981aa1cda26fc189010602040bf84de8a17093c0c4839501a60aa422282a10eea18243bf42fd884e0b12127c2fd049e1cda1a4c7450c0a1d2217ec50b0312165c1ab834905fa0a822f3c3df0e790bf622f82c50e621ca418582fd0e5e085c39a43498692)) (q (ReplayFast.packedGroup 6 0x2f4624181dc979f0fbc5e6c39b0c9d2f2e5be808c97930cdc1674bc7877e2dea5e2c3d9033129d62288a74978704ec5e0c0af022d2efe1cc8117177b16b41674bbb87e2108a5dcc65b0cce1dd25dbc2330b2e02221dbc0b1079e0eda5dac28503012ece0ac83ef02052ec6266821e975f017402f829c8e9f05dc3a74bad96f60e6231fc3ed02ae040c31f81988e43013c39049b587da055c4da8102972f18dc5cb4bab82aa02625d4c15b08aa2e845d3c1990b2a19da5d2c659159e2e825d1c06505392e861ce815b01312e7e04c8ad1010d2e76129809c973717441e38428973313445cbc08315ad17b619c85ec96bf2d7c2ae4b9581d21de25c9c035090a2e465be8086971f08cc3284b8d807202425c5c2410086023a5c4c03b00e90ace159820e970f0e740b0809c970b031c2bd80c8970711bc2134b81894e0df25bfc08916fb2d8c1384b7b89aa2de6269855c96ef031c064857b164d2dd628083990b620fa42094b738b1214bc2624b7184561e7626681bb0f392dbe01280c896db1b243744b698aae0f4a5b0c04906d92cee1ce8b3a96bf02c41db4b5b84221f72068c4970e61032e068801b01952d6610c870a96af08ac0444767805a081451c876707b52d56246849306d21d342148b5189e20e625a6c22b08152d2e1ff855c968f13f42e8874d07312d1602381e70052032259dc16101312cde1158b2f88162cb63328b29959e1c3a58cc4970ee51afe33686650d3e2b3c35f4b058016026a581c381092e190a57ec66501192bee025849706dd2bd623a84ac8e1f0e7c3874ad595aa087a56cc0a100ba0a72566c3ad07a52b2e3bd86da94eb0fac207485187d62142527c6c71477165c0434a39891209c24f2c5730bb5272e02080ce939317c422049bd81b6037c01549b9959e02624dac3490cee026204fc09f1156087a474c1bb043d128e2ab84a290a31134207480786d61ece2bb849c8f5f016c01547ad843e1a840c647a9808a02423d3c3930a411e8e25e806c8f4304c43bb479d84a6087a3cdc0350f330eec1b14797837a00aa3cac3c10ab91e4e1c784108933124424c855c86530ff419447918be2192a3b4c0470ed11dfe12987070a191dee48283ed0ef6040a3bec90507da041c3bdc0110c9d1de6027806a8eef02bc0894775805a021a3b9c049078a0dba38bc03506c51c56265864e8e27013c04c471181d603c414e470f809e1c36129809a8e17013c04d47058b560cec16741a182c20684377c00901311b9e01480c68db3018405046bf8136002c10f417381ae05ca358c47515b119461ae86be86cf0d7432842158b0208521b1c35d06c50d961ae836686c30d741b0427186ba0d92132c26504e1112609884488bdb09a42f6453f8e1e14fa350c6b10d411a5e35886968d0b1ac4342467b8d6219ea364c7130d911b5e38b87148d5f1bbc35746d18e0a1b62367c70d0dad193e388864e802b1c4400a46cd8e221b9a29fc70b0a7d0e4636783908d971b341c846c98d960e42355c6d10721193e364839085031aac14040158c9e0052321c03f06d906563218194858b0ecc16245e1810617822bfc57f15f51dc62bf8af48edb15fc57e411581060452088c0830221045e04181168233020c08c40a78102029a2fcc5810bf10b5613482d485a709a416946018b0218022fdc5810bf5044e0418112812b01fc04a408f80fe023a2c6c57f0b1917fe2c085fe8ed7160c56644ad8b0612b20e0c26b0381029604080a481430204050409180fe02422a7c58515950f4e2c283d287bb153c1ee470387721092287c50f08621c0c375c7050dd51da614e80f104ea031a3b3c1ef0cb51d361fa874c8893020422447078dde1c1a3b2c04703cd194601a8239091619423b0c0570ec11d8e11980888ec3016414e4757846602323aacb0909c5198e358866280fb1624474407b80f6005c03e475388d60ea22bec5b9082107b60748459033d07961c3857c803b07b400e81e48147020402f825701451d461d784028e9f05d414e474d87e615723a5c00f020d1d262ee880c8e8f0c1c27347438d3e1a0a2efc64b0bbe1932346c1050cff1c4c33f465f8cbe1a323a0c24b03d91ca604083fd02f21ca239ec73d139226e409089e48e7b1cf408e812b149d1cf653a812514711cee32d86678e26199a398c04b06d91b8637087050d851cb61f8842487c30f84209472982260084050444982ce1122393c5a9056d1a662dc84e48c8b191434c42d184d20ce416847218cce1c4c32d871f81d201aa38ec71d0252047c09689bc8e3b1c74097812713691c764e5812314751c6e23282a08e33203c403860f10151bfe13482d08df309d40f1406981d201a236ec6dd020d1bd60208137015e033a379c02303cd1a1e379868687bf0f7c42846dd801e088a369c0050445167608f859c8cbf1c1432f46bf806a121432846bb88b2103a35cc0e900e11aa60ac86a788aa01ce074819880e301cc00080708d030eec5b2467d80fe2c121dec3c3077a18da338c0d70de919be349808c8cbb01241b74655877a18e2322c7110d7919060f9825c859f09a4167463f8cfa1c44344463b80aa2bda0d3c3f1034d18e61cc863789b2135c2ae457d8afa0b0c34e8349020918d61f88463028a109a319c275053918be23683a4865311a419446198a2e0e622fec5f10a49177e2b485de8be7) (q (ReplayFast.packedGroup 6 0xe9a5f5c39d17d5348e01f838106d52b86570827099a3056c1ce845107d63342690c0af0231347e0168b949a3b0e7404c4d1b87721c5a68cc45f0745345e1f58bcc9a2b132429584e298bb015421f8c5d0c75344e05781109a2301943cb473d88e20ea218ec5ff057a0cd418e471d8e3a1cf2687c3970102064c12f4d0d84f207aa685c33704b52c9e2ba8b269a13052c5dc4cbd8ad216323a5c33f0bfd1a9618d833705a90d1e352834684430cdc292421d95e22414110821d071e1d2a5b5c3ed197a2dac0454bb98b9e109a036c02d009e2ee4036456f89062e42158c56f056209ba0e4c1bb0391341e2ea85009a0b1b043654c5d867a01d403b8c5d01e607cc14e4d038b12115c40a4d018ada129267fc57f057601ea668ccd1085d33f633d86f099f70c2c1ab4cf98256022a67ac3f119e933de030837a99eb117c2224cf38376088a678c137011d22ce1ce88b299c3010c6704cef8c6e30da676c14d161d33ae09b8b0e99d3010c11e8af299cf0fb41618107001e3062672c177015e2efa671c0430121338611e808e99bf05540524cdd88ce0e923bec2c3099a1df266dcb850796032266cc0e9102215fc3dc46f3802e1bca011c023093e0dea66bc38300f533561c1805b06f5334e1d0881499a31bc433d8098999f094c4564ccd80822bca665c589102133261f681570209331e01c8af28fe3094c3f8470d8cb22b3c3864683828606e21c6c38b00220e3408382c30d061a7c11141078586049c0834165816605940894cc584f2078a661c1390e5133060a1834d064132fe10481bd03c532f6092810295d72bac0454cbb892a123c2ae450f81422bdc0aa824d0a1d0a8e0d286d884cb0a8c1324cb982b622c265bc4cb04620b0c1c886ab06921a7c083800f189102561218094996b0fb40908102996704b422883eb0af930664828af1020a08740aa8c1897d70fac3668acf08a22e840ad804d17d51d9e027876699630e4c2768428995f117c1d24cad8e3e196c33381ef010e0d8c381c11b0e0532ae1b186e1081932a636282e909c1329e0958bfe994b0eb4651c0e107a532860b386d8993f0dfc1b54c9d882228ee51d86e49937119429d83a298c331840464c99824a1a020b8c1710db11b7e36f8c978d820d8264acb6b010d304e1f884611825324e630808a9747018c5d14c9187e21102647c04506dd32360188b9499170b3c08b43558666060414483549913047462347cb80c20de23e3c293050a03d23e2c7cb0f8a0f5c3e34191809e00b40c84c878706016c03b4c85808e03344dcc02903d123c601f836e91af046c06548b382c21c4a41fc5d10b8e2aca41dc149012910760a880ca85ef10742b985d685e71264025836e85cf0bcc17b82e711ad0bbe17782dd10760b6441f42dd85de0b7417188b2912723c444b84b5112522c602789b900d90bbe41e88b105de22d211ac235190708cc11889d4846b08d44ee4c81806a0222127c04f049e026a63fc51906f5272e133826d139531f60a58c7b8b9e10aa0d0c905159e0e740d04c79890a09c229ac53518752e4601a8b9098ef03740154c7589520df211aca93046a2a12639c28304dd31c61c9853509f923c626084b711e12d9e01a8b6698df0e4c636c5830b021482635c04f00d931a6031837a98cf011c0634c05815a031a476c9af0ca22862475c047019603241338c049123224447688eb097e23ca476c4bd098223b2448c895112e12ec4484c658a720e8a631c179087d2fbe5f7866a98c32bac2074c5f867a097262ec0df01ae01d262dc035183d3166574841498af179421842fd85fa023262ac6e10825314e1c183a498a30eec627c3630dc2103a626c1670141312e0798273018d31262658222988f00d40434c458bfe17e414285430b1d310e28c85a383fe12b20fcc02b05fe07e414e42598b42168c1cc416f84b205bc052476d8c9a192c2b4876c981f00cc2438c0e988311b41d44c3f80c22bda61ec2cd0bf530ee26885009873167c15b45eb87d617aa0c6c16107de063404c4c3787e20e6261ac03304720222619c3410c0130c626884fc97c32f843bb4c2f8be21932616c39309fd30ae09a83f7084930a623089c8984f01040a7808e8f2b0f243ca4c2587fa308e09b8776984300b460fc12b010d26e64dc86588da704941f6840e81ff1a6c33384cb04661b24045808901fe1b4a60ec13102d61dda5bcc50509fe16845bc4bd790a20fac5eb4c1b8aae136a60cc24d0149305e0ab80988d2f1a5c3804c15840a08ac0ee4c138b96108a0e5c1bb0395304606a84e2981f138c3498088981b11d41bd4c0b88c2109a604c3fd03091e660188798980f1344292418d8cf60632602c0ad0539300e16785ad073130065b6842e97cf0eec5f346918d22072a570cae103952ffe0188bfd87762fee23e86e106c52fe61fd83f917b12fde1fd839897eb00dc245836497e70fb423e4bf18db611f25f7cae908f92fb623e86db0dbe2414360810300060d8a35dc0e90d752fae21783cd06f12fa6265821e97cf0d8c3708a7497cb0a5c12e4bc9884e10942b985a10ab916ae2d68bc8867716ac19d85fa97c705543894be18672045a5efcadb0f392f7632f819897b710041ff8bd9891a124c2ae4bd795d20e425eaca7517422f4e33d86e49753055c38946bb809e2ea223ec3bb0d7507ee0fd847d0381) (ReplayFast.packedGroup 6 0xee46a64165828a059265ac39f04a11bbe0ab86ef1969363e138836309060ee46c74e3580b60e0c1bc4a7b89060ee453d41fd83f207f414e4d85845e2a5a2b7c5051b0a15bc2134e33801204021c4c2c307112d7e5cd84290b822d7a1c4c38707121b726a6c3f1028a35322f5c5b70bd538c627983989c5f0e4c2144dfb899a37ea69bc083015e2f0c09d83f71a6d38b639080869c5716dc20a4d379a6e137a714c39f01d2094c1274e27873a09422b7c11b0add1cb622f872c9c4b055c65a4e238602033a710c6c70cc61c7a70fc5d50a0515362a683ca98af0e7c1f7816118ad38762ea8a7a9c370cd42924339867206126fdc0351bf53866133826b03c5385e1dc8bba9c2b055c38c4b4f840a072a2b6cb4f0b1e15b42144e1389be2f0c2f68d929c2306ec6244b339666021a38cc2c31892003c08046158bc61c643088615102904ce09981b49c1f136c1cc4e0d806a376e26484850a561d525e6c40307312ec65e68dda8c8b19145d8476982621da2705c4cb161905a62da81689b8b122c6e24e09873a193a1c8c39115d2104a703c53115d936ce6d982709c0b16c40c14e03899214ac2704251809e09422c0c5810a4d3806139829c99df09e46774d9d9be619ca3b4c0af0ed133be6778cc48a5b119c1d541698a5a36720b2c3f702ca0514023808307ee1e84057816896ff120c5bf4dff9bde16c46e24dfd899214ac5864dfb873e37e612986bf8d7e02226fbc471075537d62658dc495fb0494036421d8586048c10e8afc9be7199c0f787029be311ac6324def806a108c21383b902362d8a6f6c3f7027e109a6f5c03b18b937566c18061010200ec17f8c5c9a4309e46904d938276364a5ddc45f17752f166ea83d287ab0f545e24de9823a0662699c4511a651586231856098f7054463d4de7899214ac5764c79806a31e208ac135022936ee0568dba885705142154c95823a32545d94de5837e00aa6f1c3f702312ece08e8bb284c316c41304de180c20dec6efcc3f03fe0d426eec3bb18aa1e626edc6bd0f3137662648bce9baf02c41e54dcd89923732183c30709d137561d680c89ba7055436c4dd18142008406382ab0369373e13a80ca9b9b35f435e4dcb983a26da6e4c5b9024e10426e3c2c506f937161388b0909cd370e2648d169b830eb42a780c699df00a463345ff866a17fa319c0470c65171e2e38cee99cf049c6734c5998b21b0a169c5ad05a536fe255837c9b7b047c1618d7a9b7702bc0c04db98d8e198c35c4db7837e1202605c3f11815367626484e49b1f033c01481ea978304dc5e041e583ca363a079c0f31b3936d6001890519692fee1dd83ed02422fea5f2c29317c936ce36282e909d136c62ab849a839b1a6c5f440b7816e07326d7c26704d607a26d6c289041d36ae1368267019936a60018cb49b4f099c13585490ab2126c0f44da5807603b405680c893830a440c0420b89be2702104c20b04120a726d1c4df136d36861e3855c9b3f04e408b4d9d84ea319a072c0ed015a03926cdc15108492fb61dd83ed02422fb265bc3ed024e32da6ccc33704b91be601e820b0df1365e01481e28c67020409d84df015e033c0ba81770c6536561f68121081d364e1fb84289b230ba42734309996616e41844d8f823e32da690c0af0272319a08ac3f7022930061f584511801317e1fe8d2086a31b6462f8c3e86670ccc1a84d8d826e344a5e1c3f71785362e22d83430339362621e837c9b0f0fb409284109b0b0e4c2804d838b061614658c06106f929ee2828cb10a0529de53b812f14f52d8e0468b6306c5360624481bb15c12ec60dd8bb09aff04ac53a4d7d87de193a5e6c3eb099a2f326bdc3ef02b204126bcc26704d20c7a6bbc26d04d2045a6bac0db01ae319a6b9c3bb16cd35c60bc80a09adf0ee46494ce587ee33926b6c0af0272011c13c80ce969710045a54d6b82f2137a672c08109be04ec672416982d235a668887689acf16241f34ad98a86154425042eb85d62b6265cc58501c20a7206ec5d50296069a06cc0dd01b12b8601b8ae08efb049c3be418d873a06324dac121136918fe090863e863b2d2418e4b6b824a2daa173c39d19710b7617382dc981f08e46074cc980621c7a358c5830d61041e1f68106871b0484664401380260e32625c03b189528e601b8a389a9700bc51c4cbf88fe352a2b1c03d197d09962b1826498fb11bc63e432982d60ca23aac75504e13596022836a858b16141624d63899a088a414c827101e186c4144d6181ae06126afc383074d35761fb8135084d356e2ea8d44885f0fac2174d4b8b5a136a5f7cbef18b5336e2278c5687a3011c6a540d981b20f4466d4d598d7a1e6a59ccb390a4118be1c1862e9aaf00ec04180af004600aa6aac4750ed5354e1e28d518092327a6a7c3f11a9b118c2124cc5808e33126a5c2791a221c4463347038e2e1c0c6234d49808a023a26fc13b09bd351e1c286429a8b0fdc09f84289a8704cc16381690221350622f83a89a7f016c2f3c3830076179a69ec467075134ee1dd8850883310641cc46339a2218ca69cc04f174134de19c8bbe9a6b013438f4d3387d61042698c12b0d0130560dd8489182934be04183f7073134b60188233011219a43608aee974b013c5d2871e8e5304dc3944d2b86fe1a8a694c56d0b19349e21d82b6983b0ff460e4d2586fe)))) (q (q (ReplayFast.packedGroup 6 0x944511806102ea383c6728b9b16f6134c2ea83bf1cb22d7a267c159023a2cd4644432d828229ca152c4cd09963aec55a419d8b3205646bd84310332067419682df054a0d1435b84cf0a7d1d8e3b18ab29d872fac36d4ec1845a1e7275fcdf30cb5346e68d8c2a9d7b055421f8a229d771d8455942fd85fa2aca753c47b09b5382e4a480d3129a0de41bb806508ea15741fd863909592c9e635865b03de352a592cb2715662c9411989e0964b089c5598aef0d8a1a5424280310a522c9458a81cb15112c9e2948e0b15652c961028a8901262c5455982271c15095e12b874e855b0ab45934b23964a2c8a723c287052e03d21c0c03f0702016c03c4dd5845e3a9a03bc03f00ed23962f188e49b3f0e0c6ea4481891e12025f0c0af17c107ae02581ea876f367c72340e587f20eda02bc05701c93a460708e908a1f0e6c28743d182860f425dfc083177d2f261c98bc88f4706b436087a304e13ae62d383989d6f194c3304eb588b2324a759c1571b6b11641dd83ed08fa313c6da86da9d6302bc5f080ec9d5f145c28c839906fa0fcc1e94e0f987e02041a881ff06fa0f4c2a9855707e6383a390c72118413ab6057813707fa05540894eab873a2b3c327800d17410bae051816f05d53aa62328a908ef704941cf81570ef6199460f8001000626d2420c58910813a9e1198a92890306fc25484808d2300bc3488c6a9d4b155c24e4077870a351c692853900ed3a8e0a084729d432ce412d4e9f8a422ce43934e9d802e3a4c1b54c6588e2319274dc37f01a13a6657f89e49d2f0fa46494b718cda1a7c5b84e958ee234a432e4df986fe0e926f5c3831bd51f2e1c283a4832f00b41198196816b08cc6fc40b387ee02d40598116816b018c01080b507a60de2059c063016617b22f0c02100c217822f6c0630f960de401085e186721782059c3f7159a0b1421485ed0bc1018e03180b306f203842f04e9386ee31a45664e9188722b32204c48509920d7406a81ef0d9210247014e8f850a096a746ca9d0a622a82315c5310c55146e28d833f0bf5242e738825c91cf20a4472c8e711c6242c47248e78c1a184c30388e69d17155c2a7490b8c46184448548e58c1a1814472490b8c36242a2adc28f0ab60f4a744c23914fd293e01a8a4f06c93a1e242848913a13a160a680948f3719a4360879a96d31f2c030837b074e1b6457b80e116d2310a711c3f7027610926a2c51d03fe395a5eacd7f02562f5437280010b2e307a165c401059530366a3838100b6303471142dd85ba35125c1c5cb1705323e2418c8e9d0712a43d94c27807e190c1b5857708ee1272455c0830731089645582248be70fc42f9479388be01fc613814f0f2501de02d837b1aaa01da6cdc45f1b353a061c28cdc9cff005c0328af506d939f627b83a69cf735c40bc8c5f00be3664052479188d21e4273cc7991c4300c40278e20877b0ef461b45358b9a14d273bc46518c931fe63f83a69c47351c3d98d229a431b641d284390f95322e22f83f10baa23c60a88426909b10dc1d4479782362c3a3c9ce31084d1d8629b83a8827b04f4670454d811619b433582e915d20bbe3c984e685db16e411d808b0cda19ac1748ae9082239441c783b911e2139a16ec151015e388c5e140ed815e03cc04182e105ba00f43b082ed01da1e5c14e42ed815e2bfc5c28d2107960ebc64542e18a82153216ec55b0a920f2a16dc2ef05ba0b8442382db10910b8617682e1109934360238d0c9ceb1814406448189a612020e6c1cd0ce539ce1198dfa9ce32bdc19e80a09a3b10d41cc46dd824a021a350c04f02ae26d400182508d0b013c68e40ff8d0a1a8436e40078cce1d8c00380fe9cdf09a4136816702620442736c5490ab6099c13683cb019d39ae1358267008e07a2734c2051219399611f8e64828f051c04a4bdd8516096a09ac13517b9399e2688c369ccb09a413385d502960c7a731c5cd04893986115892e9b3f02046cf4e5f809608fc0f547ff84d2099c3fdc7fb0ffe0b9440649cb878a272a3d7c07f0f5d396e03f804505fd378e134826d1bc51ebe01c87ae9aef054472d4c0985160a3c134826d022230246bb4e5d845e37ea0f5c26b04ce125c0f54e5b8baa35e23d7c26b04da1eba4e5c14f1395393669889369b3f0154726485790ae0b94426413f827e2f761fb8d76855f032415780ce8d4f1654353477d97ba01c21c4c90504620e243be42cb815e0b2c6cf4e51825a39425dbcbb70e01306e2a98c1a9cb32b342144e5788f612b26acc64f1ab133160a882fb16ab2d543b946e78dce331272accbf07312fa634f8be882330b0408c4d638452358a62fc17918bd394e0578d9e9ac70b0c6b14e518b721052727c1370f51393601f82fe9c971ea401d807501863592724c47709b6150c24e48f1890623c2723c03f070a31726b1c1bb1ac5072e11681ca881310241b0474387d6314238cc2310e3104063a181009c8b08b46ed4e43899a2f3a5bbc0d716ed22e616188b88267059c0994b3d8a8e2cf2720c5e5103129ee01a866703de021c1388363023629ea71fc0d7030119163228a389bdb17546f64d8f88720f4a595c54b165523ce2a284da862f050c13c831691df09e46c74893912623cc47784b91129363e0238d8e9c7b15dc1e58557094138ee0808105001e0e3c1114e39868611740ce4e3786c6) (q (ReplayFast.packedGroup 6 0xd9c54480f7155201b46758a4d07da33b454b828115421ea408d804115e6089c0a08a7301d211640dd82c3040a0f445118c190daa0dfc17643d182ae1df21b3c0f7155201b46758a4d07da33b454b828115421ea408d804115e6089c0a08a7308b2024c55985b909960b0c208834581fe1b92196c1210c7e055c00181990cbe2e52193c3fd18462f040bd813d18050bb61408aa100da050453980e901ee2aa422c8095155e359435183b907820f241f283cd1c150a0607b8aa900da05045398281023604dc52682ed132a3acc75e8db485fb055421f42ed81ee2aa40368281026e29341f6811b02822ffc5394281961e01b207bc67d00d902ce1028d8080db25244a680b300da37ac4ca40ab89da0e62036c0ab1552025455780b31ad629341f889e100da2a840698171073229cc08e8c8916ca19a41dc86c1177603945778949129a2acc41f8b7a816702ac5548095155e117c1f889e100da2a8401a8a23016629cc07b8995009e32b207bc0ab15520254557845f07e227840368aa1006a034c1c183a30a5203dc1dc8bbb1b3610942d88d8502360e6426384ed05f903de04a8aaf01562aa422f89e107e201b455080f7084e07b608d8b6481ef0e0c4f080b314e602ac5548095155e117c1f8806d154225244a680f716ca046c08e805b079e109452683c7172e355a07bc095155e02ac554845f07460fc4069844308820d042cf8c3c816702ac5548095155e35341dc8145034e27840368aa1006a2d9c38b8d850d8e17542cb8762815727840368aa10f362784055806d188e2a82055c095155e04ac5398125183a2932036c0ab1552278404a8aaf016629cc60e8a4d024a3a044ca80f715660dfc0b880d114462a24102806c81ef02545578c1d149a049426e80f6833b01241b5836d07820f2431b8bf7093103de04a8aaf1d02265423380491292034c4a6837f02e2327c1b683a314460f041e4853d00da18e410283fb09322a22059c0ab13c20254557894901a625340598ab301ee058e02483851a8e0dac2bb8bf907822eb207bc9e101562aa44ca8c210cd206b435c82051d362a22059caa9012a252c4a380b3132a30843358ae90b2a19a40d6802d025611640748b950e3e1ae40f6819900a6014410383270cae0a043598687068a058c2dc8d8681671374554812b0092034c1c280b3151208e422c836b184e0ee474b839881670e14554812b00920254557894901a6253422c8c5d1a8e0dac511857709220f042ae82ed07f62a5c1cc82cb098e1364526877b156902ae04a8aaf01a60fc43b983c51b362eec1cc857104b213c42ec409581662aa41f5842d012a29cc23980ab1542314c4ca8ca717fe1e5c4f040ab885a02cc04a84731bf102560598aa9089a025455983eb1a7e05044ca89e1005a02ac07b8aa100920dac1dc819d149a049442886e50b2e1b720cec04906da04c45598aa9033a2a5c2ee812f0b72217a0cec3c9078210b44a4894d0596157423a8e9281ef34fc4ca814113c200b44a480d3129a0eec6278125025e293454b80af1a860f441b38a88815734fc4ca814113c200b44a480d3129a0dfc55083bb189e04940978a4d152e02bc6a183d115121d9c6508a22812b02cc55483eb085a25244a68095144637ac4ca80ab149a113407b8a73028227845b4802d024a0dfc6288aa081ef2aa422683eb085a062409080e908e62ffc550804906fe327c41780c310b102ae04a8a2301662aa40308c4d14e625344a48deb132a33ac05089e102aa04ac61086a70cd502560598aa901a60e7404a89950076016c1c18d3f06f229cc1e6845102b610bc37486f10cfe19ec3778a4d015e00ac5698022812b0e740598aa907d6252c4a3804f01ee27840a08a7308a2056c38986730cee164c33f85950dd602545268121136a34cc53a8011015615940ce86c8812b05045398137012a2a5c09686ba81ef02cc55483eb1292034c4a680f706fe2a843b38ca70d022a245398125025e293454b80af054b350c1e840f7809e02cc5548949129a03dc53982a5159e22cc3428a4d02aa1e8420083ff065a19a436083390f322a8219cc04917b20db2196c0af005a2524069894d0816021c0978a971a860f441158a88854b00b44a480d3129a199432c86dd010e293409780af152e350c1e88ae5151103de5f58665184102ce0598a731a7e354c4ca8aa101ee2c9462040f7816629cc23680f707361d8455a40f7816629cc6a98aa106ba03dc4f0846d1292034c4a6832d07720efc1e3871716f61af41cc83e9054a193a196c4dd016629cc69f89951aa62a841ae80f713c200b4236814512922534615842b084a293441f85d50e9a2a5c6c28123011a19943348d7d0d8228e45448481099a2ad207bc32d016702cc55a8d531542034c07b8a4d07ee33ac57189e1171e2aca07bcd53154203dc4ca80e908aa133c2cc40f7831210b44a4894d070637ac03180f71499018e26f8bc30276018c19c40f7929a06244a48deb1446056c1c1842d01ee05fc3e8453f823a14fa2f0c7c71c7d02ce05985998cfa278229fc1a10cca3222059c0d3085a0624283853f016629346a98aa106ba3224721866481672f0c1fb813b00c60e642f680b30bc216b472c837b0baa3a9a29fcd5315420e6c283842d1292034c4a68383132a00c407484550cfa27842678a4d09be0fdc09d81550732) (ReplayFast.packedGroup 6 0x16e41ba43b7847616e42a641f580be02820f8c3bb132d01de0fa81f0802b00545468077081102462d1837c80ef00545468091131201dc533843f076e0e94068847114fa084454b8e95040a162444b443f802a2a3403b8a6706fe2a4c20283a508e22a5c2ee8e95081f16cc20743b7876e005600a8a8f087e2a441f58091131200c41ae83bb0f32113435e86c70d82313c56785970236112453e85ab142e0e743658ce313aa2d6420545ab8122262421f8a91002a2a3c1f5803107761134627807714ce01846268a41024a05044ea44498122262421f8a91002a2a3c1f5803107761134627807714ce05044ea8125148211246508a168893275404887671311005631980850122262403b8a67002a01dc533846d087e2a440488989010211246208a4100c21b6461f816d1d5e2a542d58a930a762a5c3a584531c8116ae1cd835d1b9a2bba21fc07714ce05c403b8a670282275421f8a8d183a2904048898919320054547443f80ee299c21dc4671bf110de0778cd6881f162447a409180b601dc2f38a6680ef024454680770813354c54740f986fe32ba048c077151e024435389888123024450b80f900ee2a3c07ec383195d024604b8077151e06240488989081203f44ea440980ee19f4547409180ee1a9c547407780ee10241c28a8d012234c44ea409180ee10241c28a8d0122285c5c68ceb02363acc520440980ee024450b89891cf20ede1bf8a8c85fb00b4390407780ee2a4417e8989074a119436a42fd80ee2a4402d837919aa030404882fd074a0e9c23284330732144c29e42fd942e326c56983a5152e2a5436a8589131233fc12f8253119501de17e89890122285c0ad8451073a10b4202818900b60e941d3837908e614e41e6853b00ee2a542178a93151a102437442fd8122285c69c86730cee199c2ca8c2113aa33ac5878a4102361aa2048c09116d22a4436f8383131106763758de0812303040488a8d033a046c2078a4107da2ffc17e8db4833b0edc58789d48123062420283b713aa3334060893512661b646fc8465086e10ec54b8357073210fc0488a9515c63a5454982470b1214c40ce83a111c50246202843f01222a5c2778e9511ca14bc2c48908887f13cc2ee440f9ae205e462f83fd00be02946cc8337084a0b3a1dbc0c1081e2a341db83e907da0e64520817918be16ac052440f825617444c4843f18c605546da8a40876f04ac49a83b71312308422c866b15d215cc207465f874a0e9c32cc4650a7915ce1dc8d5087c30fb41f08d8689b3115c2d98d8684030ddc1bc84750402157457a8401084b13641cc436387920bca10dc489040a2b8207eca67142e03f41c18a910cbe2a4c33d86650cdd03f6060893512660fc422f838319aa0e6402d83791a32129c28984c708f60f3c2948a9517920e7c08d8c470efe19b207cc38316d100564ea8031002a1adc3778a40802b27540188089044e311c08d8a17002a2a4407c86590d7a1de4635836304e2039c10183b90906071434340f9959e22cc3518684802b311c08d8031011211b41ae8a17009e24d449983f1034e1c0c2128df30ae61af43608673183a0efc5208015073e2a546ea822b0b8229f4240855c802b026407c80fd002a086c36546ef942e19943348acf0d8222cc71b8a908d6f19a436086ef08da1ada377c6690d82346c35b46eb80c231fc61f46e5809e334236fc37f151a00c42e88be70f2e275236aca9708ce299c2c48cd88d6f1e6454746b382b6389a353c5d10c6719f44ea45d1818200c449a89331a622a3c3538669035a1b0438f8b950e2e09c45778d4b0012285c1dc8483152629f43198a41192a2a445dd83f101ca17440558e3116f11a9e6988a8f0182311c644811b14820fdc5e1839917c22ef2351c15509be2902343cb4514f90bf617e89888cf7241456780c102b60e745d0809d00122ecc52083f715c6094c54a465f806a12145be8a910cbe2a3c3178a67070624d44998deb0cdf018c6448a408cbf34fc5338657806a04ac5f3463f80622df420542ad8b1a1dc42b484fc83af075c15641f183e200aa23cc4790055169e2d385f88c33054470e41ed87e2172c6098427077207b22f6ce770129166601a866f1bcd16460408ae28acb29845378b8b138d133e15e834102fe061439380db022d12de540820513190246676804115e6091c675814100fe1b6461f8061012212dc267856506fa10e421e86190751159603f85190a3a0ea421b8398899f0cf42398dbb03020ea46f280e118862b2225bc33d0a721c6c6928dbb030200ac06b80e11592074428e80cd073202de57f875081231b6461f833d00fe0104579809119da091c05b806119d605041a88de117ca0a1c0f981ff1a220dfc0c08b1306fa02f405d843d190a0e6423b849b0a86136a05bc38300b6321c05b8074896b150c58d447f8aae154420142ef8b2603541774443805e2d3a1e8c3bb0dbe10521bacae706ea1b0c1c7859086eb00dc6e241c18382155c2a8847f17990d9e2ab854507950c1e25b88a485db0bb418388a30962229a183c4bf097223fa176c4c1096a12ec4504281858a0dd401540ff848e2bca07bc0ff0e01034e5fc8bac812b01b404a8aaf1292034c4a6814114e603dc554828115421164176899502c6351c1c28cc71566120c6b283a719da089c1dc8529152e39442dc830685db))) (q (ReplayFast.packedGroup 6 0x96421445fb9a0e17ec35445c38b86174c57d8497078219bc384475991ee23e430d88da88df11bc5dc45858b0a160c1bb47518baa173c29e474d844e29ea3a5c4a91b6d19563a6865483030a24142818482130a1414481a50212060216ec049078a0b72390cbf915c5138e265822d09c51c2611f8d0c8de315e406746ef806a175468384fd044e2dfa21ec43d19451b5e268853705591a661f88d088cf30fac704464589963822286c3fd022513d626484f489671c3c33c87070cea00b402784cd04a60e7c25987a30a1918ee09d83f709be2f840c2460f8162011c0a88279077e033a304c3f9073117ee1c98b9b178d07b623081ec8bbf14e43a945bb9ce206022cdc5371a49019603284ab06f5163e29b85248acf0dfc02d8e4a8ab316e43cc83bb18b1155626582310d3114ce1028b268a1308e420544f58a56303a25cc79916521af2257c35d1761127601a812507da313a1eec04906de039406943238b72327203bc03f00ee0c8a071c0e318ed0c661dc8c8e85cb0324066827902a50b8e1c183a282bb089c241815c84d7094c1158644842f0e0c569420d8b720f420f5cad10d0902262f885de80d301a40f1890c80d3072c49b8069125e0a34141806703d624fc0498913042e24ac1068e65126608bc10980890c7d0836034892f03d624fc0498913039601a449780470419085e034892f03d624fc0498913039624dc10b893b04d22f0c4948c890cd206b402380c1006234d417f421780d224bc0f5893f0126244c0e58e4c83d701a4497804700d224bc0e5806709ba07aa106c93b126e1a0408d8e6c83d70a3414182131b4d072e0368d24838b14c404a406980da0e9c1c181c3038a15642a48e6900d2127425084fb06fe15242ac849d09ba0a34141820d00da09a413381cb11260f7428388851112225444c88970ace166c17286170a6616ec36b8708839715246394069851a070c141820d00da15240348489126e0dfc137889080d301a449f8e6900da0a340e18283041a228c48681c5044e110c3478af1039609140f584fd098e134472b88e91286142445041eb80da228c2a482830b9a0c342c78095111a188c45241cb84ce221c134888b038a090c49982c305c624a409b883480d339a4036828d03860a0c10688a3121a00bc0e284dd0a62025412481cb0e7a1a5449586610d8a2bbc49b8e5b009a01a20e2c1c30ab215241468283041e071449f849d090e07ac734822d10f507ae0e2893f090e070c2a48559093a331c4898239070622fa0e2c1c503c701b46af41c5838607144898e6103760a0c146820f1cd22f44036887f051a13fc43d84d11cae12bc43e41c7891221ea0e2ccc71cd22c0449b81bb0506070c146820f00da15642a4828b04d20d7c24484a111162b8427f821709a20974441406d80da089c0e381c51cc207ac117828d05160a0c135826904ce005449b85370a7600d412e89430972084c48681e3003a005c24184f504e20c646bc86bd06b2068c56780a70e1e246a25cc1c70a6e15520e3c1c500da08cc49f41c5838a071c0368227051a0a0c489892f0bf6331c10941c7838a244c049892e838b07140368229126507163078913028e0a0c307853b051614dc0368227051a09741ee81c3041e09a41338359063213d40e2863b0c11071613384b9038a071c440463b8c1e14dc1ee8283051a070c10785490a76163c145825d0c7639a4378460f927e08b403645fb8ab21524135826703c60074025849a896700c438786730cea07bc0d684b304e112e614185490b1e220c46a84b911a512c61bf836c80db12c461f828d051601b412e44f788a210ba258c06d0a5213dc4a1891b096224fc26485fb121a1c843078b2f122512ce2598c6a8c1f120c377860e8e43246c2fd890d009e01b44a184b1127e13241cf85290c12026c60886728c1f243449f85590a922c3449b849d1a5517ee036855587ba3352258c06d051a0a2c13185550a920a0c29d83dd0bf602542c786090961030e061807a896312c41d087f30fea183c3fb46eb829a2e32304c94304a6246a27bc06d07ba0a0c1468cd5042512c646488ad119613dc25888c68c0b181430488cc8113120c735406d8a6e24fc044806d0a720a0c14682130ab215243758ce9093a24bc7348701890e1f92375c0950aaa1524145828304d2099c1a985d9126616d436f87fe81131ebc036c5290a6e14e4380806d122624fc37580890cd21b0433682e918f2132c49b84e30906351a375c93f050615242c78555006a24dc1c282fb0b121baa381c45f07e223c2380c283051a084c29b8529127e244c486840b0cda19a417486c115de24dc2658c0f09c624bc241804b1b5d1bc63f587e709621f92377c0431b5d1bae2eb893b0b6623d2374c37f03391b7e3fe82d91001034e24980d28dab08cc4eb415d806a05741b246b787fa394a354ce2f1a0d1a9e30388708d470cd415b468793c216cc4ee467b80ee083a33bc95b040a2732183c677060e219233bc677106a12c441b4677897212fc431443f887e2172337c1bf0ab918ce00a812f024e26da10ec22f0439179e0328dbe8ba3112430b860510d90f5e3ac875f07ae1d6a2d5c1bd03cd153609089fa816b0e7c26480b4889321ac437860d10e510fe41984b910b510260d980f4860f219c259883885db0bb44548903060e24021bac12d046e) (q (ReplayFast.packedGroup 6 0x203e1cc880d9a8a0df21f2c0e908aa0f920eec00f03b91ea60958d6e8e9718dc3a54661858a2f1230ec6950cc201c22fcc5e508a617e22ffca65151604ac4e945f98c0623ec2ff8b49188a18722d4c22f0f51169e2d385f90b520e623fdc4830c7d07ae0f5840a8f4322cc3acccfd18ad188e434886d10a50fce1c983f507e632ec27e42d38b5e22ac57c422185a608821e2c13f078917466bb85d08c3f231c53b401d8ee20072281ce5f0a0517ee5a1881a8403020c10042e5808e0b922e8c1510bf501de26e8b2280b3016403b45818b0e1742193c083064d0a663518524852b0a6414a825b0b01186e0418b4b0731061e4de81868bb715142a885da876b0ed42ae45258662149230bc617145629e40ab8a508c2f1ffc505815913f90aee30d82bb0c3e188c41242bb9016185c406401d8d6a0aec00e4611850a09ba00dc01b1b2d0d4e1a981b4897f12fc30886230c26209a308c81f0c22208a382c2f1152d186e410881f0c362022088c8a902210de6032837887bf20ac1ef885484431c141108af88c3b1d6430e88fd0c46237a30ec61f0c3a185c46e42df8f42211c42582df1091182e414860b1cea202a302c8cf0c0a23421a0c3410e4d1fe601a8b628ed3011c04180af1a221da23f4c61510511b7e0578932897f2024405860d101d12f63f484bf098212f440e45258efa096c29242f18ff61b7c16f82f10ff10cf61a0833d0a4924be54b8935125e27c249ac12f02462962499cb4b022519362f884690c9924be09389c4925702bc0238eb1019d0de665c8ba306f10bee4e582fa8b5f16bc16749298b12025248dc5c51695244e3828221059d24360308c3f0db214646c4490b808233c2484c29707a6179a3a6c74d081520061a08c3885f31c4406541198b6e20041a1815502320be23d7c04f0f5d240e0278ae48b7716ec0504901806e2fea47fc66b15d2165433286cd0256056c1ce88ff1afd07060fd837c804f009c0e048ff87aa13da478c43d06f91416122850481d7011c13c814301d63012475c3ed024a3182436c61110d91ffe0ad87fe87c304941f048e582ce201a437c1df10dd238e1028afc91b704ac75a45f595b211fc2018547094117be2fa85ef08e502c605880af0805167e2cf86310bb50aa604182a88a473a8429144978482125a3f5c08317b60e623f0c20515091ed63f083d90f691fa63f487e509761faa408c5891022334c40f421385060a341098e18892f125c56e48d5824a25ba053c1fd014d234e6778014919704bc00a48c985961e546b6450395f60f241e08b7b092e140a463c12b02522ae245fc90b15ed19be0aa8da28c1f0f1c5e343c58c1e35b41658da0841705540ab820a85bb0f1416e8e12865f0f14214866e864317540a8823f04f20c7c190832f05a922b61f68dc89153006c4dc48a789aa2fda452c483106d228e4de818491430eec50d4899828a2e0a44bc23319f1225660e8a3c8bd704bc2f54533806214ca449caa501262a02044c1df01111a460dd869090fb21f452448919526041c501488d9b9e23aa433c48510cd222660e896e910f16e454b42fb80fe0bea442c67f0d3638ea43fc87f1479220e04a834300290bbe11b85b9025a0bba440c4cb04621d1a43fcc25150521f6057850d15551d1e2dc80451aca0db41dc84830e8e3942285c5b90a1521ee09b80af17c22efa439cc6f07c5116e096845a90df31b456f83988a9b04b42a6486b825a04844b84407880e13822e1c2590805140e11f85c30a05219e1dd83608f3b08a43ce486585821ada431c013196d16062c185808afb089c221457b87e230a217dc2fb029e2d520f3c12f0af906fe0f3801d037e15ec2ae48078262344a321c8070c85217e0b0839d024a2e7a269c4d3073120d604184010c710e0671a8cd51a8e348c6aa8b1f070109fe2258529075106061f6882f17e1037e08f883481af02bc0208bc102262f840c2818101ae037c5c2827f018d182e3058611104921761e68e3490b706045bb818490b3356c709481b8676399c15e47278e4e3ae415b44bf903612fc40f485786fe0de473f8376909f0814541483f846e00523d7c12b0f5d0c5618a8b408d9308bc00a4407880e1b2234cc035179511be2bc84a08713049c1c44461829611ba204c4610d310ad615a840890730fc46cd4837806a09c221ec3b1087920d61188e14906703c46e8482f920a339a1c4caf1071105960908eb2826b04d40b24801825a362a3ffc161146d16961a08d26860315d42d283010bb11ff636a8a9c86630cc470d47f7983a290a3f6ca9f04a628623f3c287160d1ebe0ad8b9e8e3319fc34d87188f530b0c71d424f805a093a123cced048d1e8e2648755890a1d52212c5710935077e1fd842483a307440ef802a82bf0a240af47a190ae0b64178884e8f37020c1fb8ae28b1f13442c7473d8196375c06346f98a761cf2373c04704f208fc0a186e688431c841b640f388422792014c6f9005203ca365cc970d950f2e1b48577082e0ebe1d783ca8f2f03846c7477f96da10c2213c517187d075e18981d686670fc421343059d7230f2053cbaf014d0aae155830506a50bd617a83328efb14840ff852488b7116c7154773877e0f1c31c4763890a1fb23afc3bb19551d6e2e68279047e3302384c2590bad1aa62428db28bf717542fd466f8ee6183c24c442987ea) (ReplayFast.packedGroup 6 0x2dcc04a4895913e38f444e47ad84d62a0232ec8df1315158606a89631a7e158432e8781183a1eb464c876712dd1eb64c588e314851e0654c8767131919765408a7f0d02049444a4561939a275c299895a81ab258c06a87810a0e19742b0837f0046215c3d68033130a013c016885f009228f41b58083075a25323d6c7ad131d223e29d8df68cbb2a042b0865c8f0303f42b082110a0e19dc4ed844d0f0211c404a85e506fe215c10a889a8f030dfc44745618a0e158206ace81131203540198e81130a00b460e8a3d080f2cb436e40d59d02084406a84670cee0dfc64d888f08ae025206ace81139a2654027821108ce0e7c33b89dd0992121c295837f111e1e04572865b01aa101a4cace8112b526264b180fd1502197659b898c8927124c1e4865c93071624669498186fe260464f46cb89121334365498186da1ecc23a87a092ff0ee464f497b809e082e1cf820a92eb34145fa4971805a02d2112c1550449258e4b18405067625c46a98b370966298a4b8c405067625c46a98507127e09ac4c049718a0e24fc4bd4963880a0cec6a98963166e12cc53f49639aa6258c69f826b1315258e69f898492b300b412846b58d6a34a406543ab88da0eaa4abc67d01f91c361cf870d1485253607183d2844b0e7c26682530376089404e40c3971a331c1c28d231a8e076c0614701840a1c0207ec0fd13b1251e1cf870d809e1c323d0ce9d06f5082e1298adb1d8103f619d87a1135e03f4105894712b6253458c89d6929b212c4ed494b8a761d4a4a3ccaf073e0dfc4ad804f0e1a275a105c20b135d20ae22e8d66841703f4105850700960e7c0c4850712b603a44eb803110562532105ccaf06fe256c027839f01d2082c4eb482b81060fdc4158e551785012e1bf87310096215c64f8491075a1e161e98361852e12b4634420b80623324128865b0416121406a81ef06c2380a24fc7850f4503f601e85071c6a335424f80fd01820a023f1c15b12950d861b085b11c2d1e8619d8947135e1e844ad80e9139a00bc3f186b313b51f8e108845f1a8214ec33b809508ba1f8a4a6c6b304a2252e0ab89be8e1b1c346644009823e00223d0c7a1135a26cc4ab802f1aa639144d847a19aa625343d0894d005e03a45ca8cb50cb605540ab81ef04162b9c26f89ba8f43258c4a587a112bd25364ac89cf13a23884577406f805e01ba4a5c52b12c5252630780ab1775251e283893e8667117c199493f807638d466a805b0706321c5c48caf0ed73a2c3b547a39c6a33541c18023195e0a023d0c0370f451316362869f1d810cee19d84c514d500e603f8507171a00e43c6c05b070601d401180be898b0cec0a089d886770cec33e89c68677050419d43f38a760fca19dc62f1aa605144d7895b13ae0e7c49f89dd08da3104262833b012a26dc2c4878d13b6114c3d0493f890a24fa3acc4530eb11e8e11687a28f1b11b419d89b707e2037439681a7002a2c84694878d015524fe1ae84c9127e2bba4a1c72d034e0ee42d88ca906c124fe36286bd05d2193c70183e91c09158674083808677020c1fb80ab1ab90b4619d82d10ac1131629d8c4080df1624102848700de3adc262493b9a622a9a49bca49026e21f22e3c5c70ee6108a423c083108d16d600a85b5012924d61a280148dc31b84433448b8272122a197c151065d24ce03f80e48d7f055c6f4419f9666067a271c69709c517f667c86bf000a2b52293c5f10bfa149c1c9837113912216010804d17561432419c0a1002e20ca111c11d12dd04060bc86d880130b0c0ab88850ce6305c00580090202088a435c86b1332260c08f897490d7049c435897e9257048c4b7486d802a08cc0948a6e8f2321b43c846298b121794314434589960d120e0c0610db216ec07081c1137923ee1028db891bf2cdc53f41cd8296353a04dc1cd013503960ef80e505e523760ab8ba717511dd608e877491a30a5c4e0411582d60452467c02f17491d2e3ff8684868b04841f682310689091e1238b0085e70bcc24c83c90e961e52463c0e914dd049e0968127146d09766ef837c83fb2f940308d830102097414381ff06fa0b140fe48ab99da00523d6cb37150516b6333867f1b52307a163c2c7146d00362648253045a06ec3d6800d013d134e24988aa85a70b3c2d682d282e703241578e4702e50f7645383dd09a61e52072c3c101c9221e2d9888691572dec3f5481f8466324a11dc23b103d21ee1018cee868b0d1428546ab87fa21ea009c3ed099a358c114869f00261aaa431c3eb1d550d161618344858f08c4431403380662dc45ab40ed84f208fc6b68139091603b41b38b4b058e174c18f448b84f224aa1c7c5b909162fd445586c5071e3642455cc5517e91c5638a86650ead0c3e187838f103d16d62da85b7154902e605c88a8875f2e141d780c89147179c1628d108eb31d645c348999cba0052165c5dd0596175a436c34d002921561f8889887230d741dd83908d0703bc341485387761fe21f9c5cb07e62e0a425c0311749212638a86bc83bb08e40ee8b6a908f02bc6f283c49057137c1fb8083008e04ec5f088a28eef1ddc5f08da5030920a61dd8bd48cc30ddc634866087670b046c6411787620ecc08b4827873a1eba412c06106a2377c6e38d108f5f00b43d74821858a3704067481f825e2bac0f3481d8a8e3a9240dc0e90321))))) (q (q (q (ReplayFast.packedGroup 6 0x1c03b80d1138e07643028a6a83b312e406840b5928e034203bc07701a20d74003839f012e29bc26480b5010a0c6419d40b581a2001c03b8a6f006202d44e3407781a2013c664865b03de199c018839f01d209440ab8155109639e4003807703b2137c6128aa283b30344018839f01d209440ab835f0e1901de018809701fa311c205811b044e21b443e88ef00ed034600381d914d203440ec8007041624b40348507049f011403f8d2b06fe327c42b80230782038c06983d28417001c0ec8a6f12f629840688097049e0cec1cf8e4f19d20b1c00a40d183b2141c04b856106fe349402583a501a219620ecc1d9049e025c10589571531082e17381d901d2013c1cf86a10416290c4858263048229fa173c1d9049e275a131c39f0a0e025c48582270fda2f7a105c1d9153a082c074839f08b212bc521813d002a04b435d84b31d5a2a6a105c1d9009e082c53f41d984c60bbc049806904c60bbc03f824f00ce0e7c35b81d9150224f425b802f11620b9c0ab8aa307ba0ff452241d981d20e7c3508459009e3a1400a812d0d7612cc0aa81d910fd0bbe131824f1c5200bc74d89cc84c7098c177867d0b5e2a94264867d073e141c6748015046200240258327148916be074839f0d4211646748015025a1aec2598155126e33a400a837f1101044e09b80af022616bc6c642ef84c6093c35b82ef009e1952177c0e9073e1a84455845901d20e7c09686bb0966055443f82ef126d098e074824f012e03f422c8067000e141c4ee852b080e1f1c723826306fe1fc235bc0970d2710144ab4655954a082c540424f800e093c5348085012e158474d80070c9f00145374619800a2a7224cc37f079e1262127c0e9073e093a04dc08b0d263452002c39f04a602d411980050002026a2c9ce1f0c1e1862262c3ff080232ec61641d98f3a076457243198f321af4567864f07d20fb451b8be318450bbe2dc812d08b200bc5ca865b0b260bbc18c84148933126439844b3974e1c4a257c12111b9101e3de87b907421eea1edce5104622fa437142258d6e14341608224863b3aa454b42a5898a2fd2106c4850419035630480d280d704840ab8acb1b2900f645681571595001e04b818910860c74257808501aa195401a83bb000e013c3cc8b650d8e04bc331801507b601ac10180e70dcd001e18e8655077612bc01a8189012e021406a8781080a011c00384070966046c09788d51cda02bc041890f054a0052003c507012e001c0c484af010a035401e898e8cab062404b84af010a03543c0831d080a0e7c28387ed0caa00b438586730cce021c36e811b025e011c73680eb808e24e45218015010602bc0758d431ad119562038189012e12bc0428781131512ce51d8850895f0c744218189012e195425980930f021c3c25789d68e1f210c2598093000e276a32ac8430966024c4ad8407880e12ce0c480970282158218ec189012e0cec3ac84b3063a1dac4c6431d9086025c0c4833b0eb20c74302c70f1cba19cc00a85d50ca90c7604b800703120cec3ac876b0a0e210c04280d508da05144c7825f00d2243c1f982531cba37ec04a86b5002a089c22985d5063a18123acc189012e0cec042878110f62a6404281450a0e025c42181890f0203543f6806912720fcc09a80950eb2290a43dc189012e0cec0428781000e2a6a3b5c189012e0cec042876a9087050444e80071112210c43d8aab095e264244ec8890312025c06a884310f60cec1cf80071556225655289411322051444a813514912256027803502c207ac5cf89591162089c09180e7040633bc549403d807a01d2421c8891ce6210a3b4c0eb015e350c3b448439112210c264835d000e22544ed4843812e062419d88431111225668b86bd10cd22260a08189012e1e0454e8189012e1e0469f89d712e2262a2fcc5070bf121ee0c480970ed70354203c03d000e141c03ac38300b638d466a8c870ed601d21c8c39f099216e41c840078282001c20383bb0312025c44a80350ac21c5c363866310f6001c2038189012e225464c8d3f111121ee027868116ce01ac1ed811b025e089c073820311a5210e1198e0c880f025c0c488950f0234fc03484070ac120d67398aa48f4300d423383f1028a35346f983b90cb62d9c03583db044e3754073887a871f39cc4c8400780d2062404b8561112a1e0469f8006838302040e040ed8a0603b2006c39f0019035e09b80d6846f08dc1c745a9824616a22a5c5530a951ad62bf86b48e9b0dfc3d0454987263a7a1b1c54906c5046609681188403161410046558cce1d321e1c3c30ca9035e04180d6837f36bc0df454b8a9620d2203c007096600d44c68c1d12de094c10e801501ba26441198dda800f001c4c5802d183a101c5214007873e141c4c5893915320fc460e81451486060c12f87ed0e1619cc0038a9d07e603742e0801505a20b0c0918842912b1e0444a80fd073e275c4ad835d0f321af4266864f07da372a44ac38319b90d8e2a085470a860d8a127c253049d1e062b085070876012a365c35d073e13244ba46778706016c6ab465d8a0e0e022b0c56101aa00cc5304561938e03564b180d50ac234fc33b865d0f02225444e83eb07760d741cf86ca913b1d9c4c74895896626123c0c781150119de10880fd13b619dc4e689d712b60eec22684890f321b14329889508e2) (ReplayFast.packedGroup 6 0xdb41e483c1172e3a0c3a6403d986a261c6108a8a8053055c2d6868b0d7d00260748196800f142439d8902800b025c00380770012001419d80850ac2141c4be825f14d6094c0238383093d004e29d85be801b2e34020807f0f1900160048077000e0e7c4be8005171a04dc0a68a37002a0034537809300262982006c009000e001403b897d171a04dc51b83ed029a005408d83910ace29a2002c007001201dc4be839f012e15844e384cd001a28dc1f6800514de2c0c534835d1ab100360038009138e025c2b0807712fa24b40348405001a2c0c076889914d1003600380090c9e271a004c00909ba00a40208e850186003401e839f002a29145798893099a094c1618157023e089c0dd88e9013e053c34e400d8052030c22c800d077600247428015025a141c04b825f06ba001c1cf84cd04a601ac5eb80d3148d030e0048029001a0d7c00380bd812e015e48581370cfa3a145c6807b006f02bc09b804101ae0ebc3e38d61022500a6004800d000e025c071803b006e03f405e80d101e617540a8833302fe030c11f8279064200a42b18821063e0b2402b8b2a8187030c29f820a81e70e7c522825302ae2d7464440d180d2025c05781391896034449e80ed0f59034609c83f709be37b42ea8be108d6117c04a84cf06b215b430540bd812e00dc07e8899001900de00683bb08b200dc698839f02d100de01b840501c601a4004800d06be02f407682e11ad902f628380970012097c00683bb01c60304003839f002a04b405e8253048e276c45380d1012a0d5c44185b71186211407988c481a30e0c64d4037801a0eec22c839f006e03440b4c9b7099a01aa068c00d0776116424e80c384d628f201bc0af006e04e406189cd044a038c4ed84cd01a100de004800d077611640b489cd006e083a123c15b1a762f4c04e420f802a04b41298459001a001c283809717ce276c12f80d381a61fcc232888282d300540968c5b149e19ac2418ae9082a116c2d880950a761412071c0690012003403b8507012e256c4878d31131a038c4c2825f04a637ec11386c90b26054424787c3078a088a071c26b0019034e3f987ef08ca0d5a05ec12d16c9002605e867d001a02f4004807713222e3455280c582ca04dc5244009817a021404b8693099202f40068077073e03141dd898d198e2e341138137029a29140048014818b02f406284c9073e034c6638b8d044e04dc0a6801501c60024522414f869238ca071c4c908b216e472886e305d205a427280950a5216fa069c0bd018a010400684c9018201a41af8077000e0e7c283890f131a1164035896f026e309405783fd02e60e6457f836709b503160428097018a1a4c08d800d00ee2e344c7898d07d60eec09686cb002a33844c240c58cfa010400680770a0e03141dd8075131903161cf800d099201041ae80770a0e01d44c78bd7131902f604b80c5080a03f4006814f08be0fc46ce80c1018a053c1f8839901c602f401d839f01a629240ab8b9c829f038c04b80c5080a03f405e800d000e2aac29f8a4907ee137c09d8be1030a038471a40e3812e031420280fd1ce60032069c39f0a0e2f0c09d80af197e221401540c5817a00341af8097018a03f44ee84590776132406889db01a60a944e640d3873e025c07e84c900d626dc1fe848b002a394436d8acf04a62c141ed40d1801a025c07e835d073e056c42e8c00818b003441a80c39a62003205ec00d00ee0e3c4ad407b9d0a1aaa019c04906fe327c42b8d25004616141b683c101c601b40698acc801b01dc019800d1d0a005403d898b198e2e341208137029e29fc5218a990f3a0b0c34e8349071901ee03d8cc71a8e0e1473e407b80d201dc283890f049d0036019800d00f602d633e8a9880f701dc01e898d00b3331c6a38d23070a2c4403d81db048d00f6042809712ad00360198077073e1164006898b153a2e34264811b026e0534521803d0029003600680c308b2010403b839f13221324727896f12fe01aa006c405018200345c68d471a460e1409b814d1622031405e801500f6016425a8b1d041e0acc14286ff05e1003603b8991130a393c4b7815707da0032019c0c100ee141c05a803301a2262c54c803b0f45034613180c100d2141c2e4893d01a1098e03b8d53131900ce05a80c100d201dc2838033122a275c4ad80d182c60e02019c405016a01a403b839f0a0e025c01980d1131624e43f684cd0bfa1dec1178a4301da0052068c39f1606243c28186c9099a094c2fe403381a200cc53f40d1818201a40688d2307722f541058163006624c2105c033150507661c280c100d20e042c2816281a301dc0198984816b025c05a80fd0c3201dc00289910b922a9205ac459018201a403b839f0a0e025c05a89dd122a275c4ad84c91a8e348c2bb83b9078201ac4db80d107fa0e6412f825308ee15740ec88c904b200541258c830b7222ba0ecc5071c91034603b865d12b502d6060806900ee141c05a80d103b20d8c0028991128229246a38d230ef612441e084c70aba2fdc1c040d1816a186403480770a0e025c00289911282351c1c284911192097c1258dd5199d02d603b80d1016a0e144c884f51309076654e8a4309921dea068c0c10a0e02d4024836d06d62c8c1dc88db07d239241cc40b5953a13d453f4077816a034404b8077010a12e419d4077816a)) (q (ReplayFast.packedGroup 6 0x2400289df13ba01a404b89db02b601dc4eb807102fe0e0c6f88095090a162443a877110f101de00289df122a03040348d471a460f0c2488c0c807b020c1fb813b09be2f0c5f081851ac20a6c3b9803d0196364c235830080e3020c1fb813b09be1ddc5f0818505361dca037c5310d510136243822d088500de0048005009a00dc55389df19d605945254037809a00240378037154a01c44c68b8d023633ac6768a45002a055c38c872500ee14e46af4077954a025449488830b6a11743154071954a013c664884b0cb62a8c33f869b03de2b9c5408ce9064e005406f8a44806f0024026806f006e01c40628b8c80e311645c6811b029a083400a4037809a39e4004806f1322010473c845906be025c0b2896f026e023c0388985047a0c9c01b4071808204dc047822715ce0dd436286bd002a1a7c26581bb10c63124432898e80df0d7c1ae89d913ba116473c83bb12b605944db88670d7a1b0c5748e51002a04e4037848b07d20ff432289da80df27640b289b7015e39e44ad803b08b20d7c03783ff07fa0ebc2a78e3480df27744e68ae706ea1b1400a869f1ca60b045918e10809b002400280c1009a2a9c4ec8a9900de2e3406b8d23070a1f2c38d81df05ee24a467f88f5029a16d2037c009009a276454c8045000a2a9c0348097131a03a40378aa308aa056c69c8675035a1b3c1bf8c9f077220ac1f38071012a12dc2608539013e05fc43b406f809a2634074804f0012276454c8aa5000a2a9c49e806906fe24cc73b8a8100de0252026c00501da013402c8a9f00ee03e662981131abd01de54e8cc7171a116438d809519f616cc0a680770bba220c53f835b090e238206bc385074e044c3e5404d81da116404b804d153a262c074804101f22a6c1ce86bb1a7212bc08d812d0ce6290c04780150d3602bc11380d7027a0ebc53f87c7037635841d98c4881f3262c54e845900ee29fc1ad82110e0101de1938ce9126a290a026c459018201a4002804d15622644074807715560e742578a49013e03f203bc99101d200145588941008a1164060806903be0cb452480af15ae04dc612807702e5013600280f9029e264c0268aac829f03e40a78ce9002a05ec074816882f716e4096898f1a660dfc761416999d2005409684590d760cb47278a46829f030403480fd808a34ac1bf8585193e20742bb87b30c7211fc23a81370402153c330406f8a6201ba07cc04508b2001407c899301d20cb45258327026e2a1c0478205090e089c34840f98e3633b444183570b6a1d22079c0e9065903b600489dd13ae00144ef845901da14e469240ed812a3a542988810818714c447b8cbd11f102a648387ab0e11018e2dc85b30639013637283cd10ad002600480c3153a02a455280ed000a2ac4060838319aa013404b8aab00c614fc52440ed8012030c54e80a9154a0014558894100d2264442580e3155600fc52440c3801202a455285c9001202a4552899101d200b435980f9155502a600480a91a622a72054c009000a2ac44a080c100d202a469183b917aa2aac0ef8e3509323032054c00905fa264201fc45f007b0fdc04187731c4500a608e8b9280132e3c042803d007e002406180290daa030408e808b0cca0e0c66a81a11536013668c8513186d00a601f804d0012030c0ab811d010a2a6422c83ed0052039c1c1805b007601e410180ed14fe1ff405440ed890e0772061c03f009a290a004c03f009a0024071898a801300244b9403f807a030c06081cb181a348c1e083851a8e00fc71a805b0b0a03942a782c5039e01e2061cd53007a030c08e80ed01fa03040e5845901e6243c1bf8d2501ca04661d281138a7211ca054cb6b0152324a076c11d01da03f6069898c81db047422c83ed01e626140768d5081e70474074802d16661afa076c2391add030e02680c281a30bf44bb40c392de0bf4522403d809a001401e8a53000a038c4cf80d108b200a4073838300b62e2201ec03d1a460ee400285c914960474553845907da207a01ecd53007902660028a4b13260264553403d800a00f40618a57134a038e08e80d3805a38b2061c89708b2021433286690cd624140d68ae900d600a47128d9501ce02a605483b905c901ae0028d1f12f100f6002803d0cd62ba433481ad00d6116406185731b29030e0028979120628fa04cc0e908b200a2035c0051516240c4d2404d810601ac06980e301da24e406180ed127200ec0f180af08b204ac0798015046608ec67c838707d20fac33686650cd62a6c3578acf0b2a046404a84650be2272422280e102aa05ec0cc80990412039c026838300f103ce20280851ada122c3fe83b907d2236a076c1e3013d038e069806b0106038c7448a7f186a19b434f80ed15322f0c1fb83990582131c67940ed94fe1164095835b090e0edc00a81390f91038e01d81e3015e020c6a38d230b920f241e080e3150224f461a8b970c6e19945518399159e2d2c5d0804d08f1038e69183c91a8e120c1c2803b015e020c22c812b076e005409c8c4b0c8619ec1378475087d034e33b806a81a324fc55e406b8106034403580d31272262c17e80c381862a62069c069013d01ae068806b13163a2440d40d1800a264c54f82dd05fa2a9a061c3f71a6e0f1426b8398813f0d8c1bf8d510a9616141e082f280ef135c3ca406b839601241bf8d510b0a) (q (ReplayFast.packedGroup 6 0x38e6a9806a813b01ac004802703b101ee00289de80d7009c002807b00d6264c54f8e79000a2a9a03ac0e908b20cb2035c07500120fc43c9800100ea009c03d8009191600140358a5313d6038c4cf406b88be00141f8806b02ae02746f980e303da0474345899b1c7226aa04ec157000a25944f380e90062323412882c3023e196c1c3868c80d700144e18ebf00d501ee013800d0002009c002809d153e001449d807a813b009c49f407b800a270c0b289ee80eb009c04e80750232001403d89928233001454f407b81d200c409b40238706008c03d4075808201d204ec0090002009c0028119012e05fc04e813d0a7604fa09ec3a9013b000401380050232025c0bf809d07421f4204ec001004e001408c809702fe05cc09e809c82e700140138001012e05fc08c803b070638d466a80230ede0a0209ec46b027a1cac3ea81730b4e1f6a0b9c60d0c0e1f5c65e87d8827f04f422e87d2827b04f44fb40278012009c3b040c58a420dc464840278012166c0134057842212f2013c0270012119422f813f0a6e13440008097018a01fc74281df1a3a044c4418c070efa14840b984fd04b627943e3805682e71b5c29b8b3f02b7239c04a40c5804e0024232853709a2025c062839507f610cc21a85e70a4212a436b818509fa05cc013846508be00040ad41738ba605ca0adc9e502b50616004802708ca134429b80c5086a148436b84a908660fec1fc839508be31b40008ad307960dcc0ad81850ba604ec2ae804705fd061636b853709a2025c29282bb0129056e0a9871d0f89031600480c115c5009e0048001012e031401380df8ec202c6268853718da0bec239849300fe0e641bf8d5100ca0f0420185ef0b7a301c12d86110161009e00480270ec102c62928646804f0024062867d08e60004268807f0732010429b809315a617d427e86310b7a1df429080b1004e0dcc01540c581be00243b08185012e00040bf80090a6e031436b835711061f3c404880b02b61f8c30b8a91025212ec5c840c5812e00040bf813f08d6031438e81530f7d06160048761012e00040bf813f0012134429b8c6d030a11cc2ea85d102a213f411f8ad90532062c1cc84170a9212a4250827b083a0c6c3e382d4830b025c000817f027e002429b84d108d6173429a80c509fa08fc2fa872b073105ee6878c0682e714dc2688d1d10de2f746034169848a30ea09dc57108ea128206cc4d100fe03641cc405780ae2b4a06cc41b0ec103462e18398818b055c0ad87e301a2295203dce350502335202bc371018900de473870480030024000803700ae01ec06c405780ae00da09bc0050d662ab201bc00101060024019803681b301241bf8d510b0a215c1b683c10ab6134a069c28f051606146f140378002001401b80d901a62af44f582fd133d034e0028137006a04ec646881b0cb6034c113822b03de046c30f88ef0bfd04ee69889a4826f00144f78e7912c90276002809d026e2af455f8827133d04de00281371cf2212c5624137800a26a441489a481b3002406c845f1bda34da06cc09702763024004863b053602f61fb80830732183c42c409d800a25944f5884b13e500de33b80018012025c01b82d700020274022849700e31344041839908022e6429b80af026e244c038409d8002015e05e8008800300042cd8008800300245cc84d101060e641f48037013a0004096805717de2a6a02bc00913b60006096845902b61aec000821701b2257a000c15b08b22f5447f8057183e1a2400083d519a1036623e80570db502760048b9909a2020c1cc83e907ee00dc551800908aa056c4ec812900ae19946238a9880af0e7429b8acf0d9a0274218824d0bc6301a01bc00909a2020c1cc8401173214dc04b80af006e3a1402b8041026e244c24b80719b1a0cf442d40378012166c038800909a2020c1cc83f7173204fc01b8a910ec211cc29a822702d235cc06c416992c239e44f44037827e01c401b839d02d22f543d781f082d3257473c89e2806f0024268808307320fdc5cc876108e614d411f80371cf20eec5ea895a827f085c00440718012166c00484d101060e641fb8b9900e205a44d18a9113da2aec0a7813e82d30024268808307320fdc03885371732025c0ad8169074e1d8423985350b9a08fc63883cb096e08443e687df067a10f46b087b480e3005400484d101060e641fb807082d326644258ab6829f14d42e682270ff631c209fc4730ec104f652f8ac70a7e2b0a08cc15702b6296a044c53908ca0222089c35705ea14e42f884651cee111c22283710f4d03f603f8c5319aa38d46af84330a260e62076c45d08b2269a06fcd5300ed036617e899c81af09243e04071812e02bc09c8c09189601c41fe850d17c233541c1858306f101c609c80af1896025c604803b19aa38d42c184ab01b20f4c14e83ff17c100fe1fb813f007a01c401f40c58f6e20141ec8802813f0fc41cb85c680ef34941bf811880e3117c1f1403793162a6c4678a7e801300dc33e80c1006e002400289df00e2256c074807713b630dc22f871b1a820254294851508ba101c67a88190afe19c430a40779096354c4eb40718012245400289df018201a401b807100ee275c1de8d2280ef00144ef83f1018230dc26b891513ba01a41af8485007e1dcc4db8bbb1072109459080150496320c45c4071806e) (ReplayFast.packedGroup 6 0x123c24a81af03622b4c23884d1187607840e981db00560f2c03e839880570afc0238c6d012e36ac0668025015a228c015829d0bee00da02bc007000211c4236853709a2015c19881b300ea2b7427e82ab061a3a6406540758a6e13441988c6d013a2b6471e86a30111015e003853709a2025c000807509fa11c402b81b5067a20040c9858e80af000400380ef00ee025c03a80070a6e015a03bc00715a6000407781a90a6e134404b807509fa2b74238846d008e08fc59e89090a9e148c58b837300ee02e474c80cf013e09f42cf409f808e033c0e880b107ad027629b8047092a1cf413c81e118762cfc57f8b6f04b101d6238846d0a6e1344636809d036a0cf403a8ad91c7a1694044c77d0a4212a404440758a6e134419e847108da31b402384951cda1cf40f081d5187601d461c817b030d0276238846d0a6e13440d4809d15b238f404f82bd056e201c59c85f509522b8c250802500321bc204fc53709a2163c3be8521095204ec2508c3b0af2342c18d8244813b2b4c238846d0a6e1344636804709021254736809f057a02742cf8c3b03c2074c41085e70e2217dc03e802a813f11b40238e6d0352120429b84d118da125436f8ad308e2163c3be852106e2342c04e809f167e09640588aff07ad02c625f892e813f14dc61d88e703c22a5c49782de813b08fc18b4089911a11bc065407d853e025203bc08304b22cc4489811080df171429b84d10c5a09bc2c7877d1d1d00ae63683991146148c1b9802b05fe0ed2003c0010282001a022c43d07620f4c2a7828905260d4a01ec2c31489006e47e8861062a2302003c00700363a541bf8ccb0129006e003800106fe3192003c01b153a006c01e8009000e000403b85290a72011404f853908ce01bc4d040458002262c04e866d05d2011454c407780fa00f400d80090002001c233808900ee027e04e866b15d2000404a84d90fed027636a840a811301f400d803d0012001c4c586d500020ca4044866b15d20644521809d07c1022601686dd148501f600d8a99003600f400480070002025c3fe807d1d1a022433682e9008b0514022408980020fc423388730816022c48889a10236162439686b5078e0efc3d5863880fb0eac23388730abe15ec2f88527079e03145a9828d013d01de03b89a080df115c037407788ae01da00ec45300f9001e01e801b003a2a74004898b0002013c016800700d22a6c54c885f14fe0fac2268a43047604c407540778b661624061401d80362a7401e801b01120004317846d131624e454d8095000e01dc229858914fe089c00e881481130004317803d0036025c29c87fd052a01de000898b1536013c20580070cca29fc56781351676290a037c5b30b12205c65e8814807b275c00dc06f007a006c0008d2d183a292403b8c99154901de02787a1011101be01e801b00de01dc044c767150901de0378485164618fa037c00100d2019c696894115560e7444a8681024a04bc52487691525006e00d803d00623a1c13886c70cc6013c57289cc8037277401e800100ee022423389d915de0eec3618ae900de089c00d8095003a340a00dc4670a720ca42f8809d136e0fb42098047023618cc1a682790c9a1db400d80cf1a0233ba037c03101620254343806e8163121401885391bea02762d885b90f21022603b835d13b2276c57783eb073a212203bc00115de121436282e900ee276c26580891906052c20481c51285022657685291a8101de57786bd159e1a14459866e80cb151c251403d801226445c7803c808b09840d3403d92b6002669f8001800200140048a70801f134403f80450a6e31b41bf8d2b074610843f580b08013003c2cd8008803f334c47a400f80120dfc5b0800906fe1614032803d01122074007806d00ee0e946a883c90d620ddc1bd8433003e18e2044c00906fe161401e800f00da01dc39c80e4801f3494004c00114d2002401e800101a6022453583bb00fe13441cc83e90a6e02144be87990d7a1b0c4828ae9013a29b45cc8a371d0a0054093810716ea003c11382410436298204ec7990d862ba43628695077614dc26e844d1a76103408d85b10aca30ec244857c81130024069809d06ba01fc01e8001012e25f45378799090a132c36286bd0cf20ba4536803f012a14cc5308ce9064e044c04440d3801200f4035c0fd01f100260008a690012134401e800100d6085c3b0844b14d60eec38b849d0d8628dc574808317320e64536847312fa34ec0a788ca8013000400489c6813b00f40008a6a813300ec6434075810613145a8403f8b6614c4270403d8cfa00140008a711aa600f4035800108be1d84004403d812e00fc0358001007a05fc03a85370ea61b5c4be802d14da0e743ff88b10faa13043eb4075800225f4536839d0ffe1d2c4ac867303de29a457788c6807b025c069879b007900fe2e480750a6e00fc04c845f05c502661c18df10dae025c0bf800114da02543ff858910f101d6000806b00ea29a41f8845f000200d45378485099608cc6ff4075800229a4035803f06ba000451b8a6f14da12141ce83ef109220da035c001138d00fe04b802781060fdc1cc84d1007e34da004ca6f171e29a2000c00500120004013806b013a038c03a8a4b01321164079800513250266002895312aa093a03ac0e3013a009c0008099000a270c4b2807513dd)))) (q (q (ReplayFast.packedGroup 6 0x4541f880fb0732046416181230156047c0c184f31079047e1f881a3188233d419a830481570fc4231811f116e22d43138621117602ac45e411f87e20e642798634823305c40bd40fb81ba118c0b88083012a005408c817b045e0b0c3c18789023e1e1c07d84f91881047e31386210f161ec43c7411982fa2d0c67a41138ad2175a088c095027a179407c4107882e3a4440740ff889a314207bc0811049039e0738061189a29740a089f5024a1ba43408ac081d70dbc2b88906811f023c7318adc81bf1ba40c840b182de0bac051834b02861c440588471037102c61a581430e2209cc09981b9019602c457f8af705ee1a9206cc29700ba22fa064c56f044e32046f7866907261b0445284fc818b33b402080fe8187337c2d440a98c0616cc29885890b1a02a2059c81910260e84411408f98e2164203fc2c301ed01ee620814b08da14f43a8846118160d341fa807f00f606da007c46d02e2310403f806115ee02840078061010214f428c851711e20e6203fc14b032a06e42bf8d0118f9003e2e784610bd20d3432483f5001d013e3748006806f0cfc39340339d0a0052007cc330c020cfc052400d80c20972003c00f001a01fc2688007186e064a003c00f000e19f4075400f800e03e400685371a7a057400685371a7a2e6403f8405001e3a142498113039614dc2688609114e31b4390855d09fa176c01b8465185d003e0068b99012603f40bd890102c90036019813c800f00cc00680070192041c062824e800f003400780fd085a062400380de801f00340a080c3001e055a006c00d009e050433e8110809f00340278e85016603640c48007023e023a059ce850166036633e8168816714dc7428189000e0884216817f02f6064c0ac82c301b220c2047c67d0361013e019867d026d0036019804f1d0a05040c5813b025a023c00681b2809f02cc2268141000e013c0b080311d0a04640938742816702cc0478189009e0642059c1891d0a001c0df408f87d62ffa019cccd0a0e00341208165044e141c03f8191016600cc07e403983c2077c0ee84c9011e03f422c8039002a20fc1bf87468073023c07e8039032207840a68d49044e121c68a86970885023e02081e1007206440ef81dd03d6053404782271bf907ae2028015025a000411b41e3825a11642ac41e183c233a40b241e182ca005429581df03ba1324118855506121bdc07c8389064e05ea0efc14102b9077633e819283b7115422e80e6803f007c384879f07421e920ecc7ab11ee241c12c82f683af151c6d841d58a6e30c20e9cd29197a2eea0e8c58911b1073e0ae8a7501f1072611481c88207020461b40f7899615541f680f6802300441c581028003000445041c5800222420dfc0010a9906ee00088ec836b000412a41b3800225aa0d8c00113fd06be000891c834f000451641a18002287a0cbc001141d064e0008a1a832300044b4418d8002247a0c5c0011451061e00089fa830b00044fe417b800227e20b9c001140105a60008a2682cb000450941618002259a0aec001140d055e0008a0a829f00044d7413f8002280a09ec001144104ee0008a10826f000451941358002289208cc001141104460008a0c820f000451740fd8002286207cc001143903ce0008a2a81d7000451840e7800228d2072c0011409038e0008a1481ab00044b640d380022462068c001124503260008926818f000449040c580022492061c001122d02e6662832f049101c6610866b0b2a01c2058c021002e031a056c4fd02ba1402053c5cf0e05027e1198598813b00044c681e3143624f46f54089890a30ac6ae83b90b620d945848088812f2c2c04440918192032c0568e0081131214701405786fe012402b833880fb0fac66d407b9866192203bc459068901d6097832280e70d74682879880e31164039406f8102029a035c06102e230fc36c847f087a024202bc3c106d5013e33e806a805708cc1878014803314dc54e40098ae20b2a003ce850082242c1208070800b04ec61d400180560014024800700020dfc6a888570b0a0db444783c1091a0d841e9852d00da13ac06a8e9506fe24a43cf4005803200140008007005601bc004804f0d0204bc01687990d8e198c3bc80e718d6080c02b8597169a2a1a02bc6e70029013e004806f009e006400380050ece2a1a027c02b000e00040028097009e25444a78abd0fda051412f83f300ae2b0a027c00900de001c0028aa7000205142368047005a019c015804f07e235340d38df307c60ee41df85c10cb62d9c63582270406084c65d81be809f00ac000846d028a001c04b825f06ba013c0028069128a2ab41f981350d6a025452584530b1205840c688cd043207aa037c007000200140a089de80af1ad42c487f48013001c0028009132500ae0008057087600aa02bc007005601240258980805700ac0a08000805700640158007000a2ac2015cb8f000e01ea00cc119000f001c29b8d250002050400380010056006201bc06f0dad00ae3b0853709a211c41564019800e14dc0008d3d000e1d84003853709a20004236847100ae04c40a181af00562b7427e8b3d1d3203440128019019a075c25e402b8002015c0a1800708e211b429b802b15b22cfc0b4402b8002001c02b8143036211c42368537092a00ac2cf84bf012900ae003800100ae04c429b81430442) (q (ReplayFast.packedGroup 6 0x5c0d08009029e03a40248ce902ca0134102861c809311640d08009029e0054675834502f50026004804901f9014e029812f16ce04d2029c08d0cd219ac3608ae90f32214403640498776014c5b3400b9a7e005a004c1a10466012464f807f002e002c00e815d005a000407c844d00920ee4475817b096210141b48c65012a3a54004840e80ff002c01fcd3f02b9002e0298cf90cd206b4336869f1a62068407e81af01a6132c01f84831a8e005c00e8507001500fe26580d3035e33e433481ad0cda1a7c095809b0016005c1c28d23077204ac0c4866d0cd60ba45748d15007e073c2f6813c80f70fa41f583ed0732020c0b9405384660682028c48709c60132005c233005a1c7c35c800b00a601441038c49043e0cac0da407391ce0a7c3934071823a04a40c3406f83ee0262036c157000203ca025c01d009607740a7404b803a064c000815d0096117c1f883e31a8201b40d080c112920e62025cd53010a08cc0dd401d803a053c010804b171e137407c80fd06fe197a027c12b00e1012e09e839b07d610b401084c9003a053c00b806f009613d40b24021802e04f401083eb0736013c266806f80e603f2027c1a11a4a14ec00b813d004210b41bf88571d360854108804f01c608143ee404f8bca0594102889a8043068407c807b002d0076003813d0072068200dccd30039005e0c88021002e04e40108d83011625f405c81190156006c03f898f132200541f5845101be01d200bc021015e02ac02782af019e099c00b404f817204640108d83011625f409580a900fe013c0374017804202ac6c1801702ee05d405c8119011625f409580af0152020403f804f0e9e017c57b81f900df011c06b4017815e02840528d13002e01741348337055e01ba045c0fb1cde059c098883305d500866c1807f132202ac6a88021023202e446a84cb0152262c08a808d0cda0ba400a85b9090a139a010c0b90036046446a80ab0116050c075804704f2033c065802104da0352075c143023202a4027807f01ad03560788e7115ee0bac0fe408b92fa046404580ab1aa203544c540df9aa2045205cc98d0117049c26580ab011603ac08c80a9012a02e44c58115176e381a05cc0ab011603ac04a890f01be03d44be8151023202a4040804f05ba3a5405c8223108103d60558267051e0a0c07a841c81bf31042948127023202a426580df131604543aa408b820602ac03f808b024625f2045c0ab1c260464054822312de022c33289050036263c6de80148247028c2ef808108da31040b78145085601b421485d90a8215d417c410380fe264408c80a91326383406f898a81ff1b8469d40ed87d603fa075c46b18f50356054801f131902ae0c88119077202ac5b380a980fe08cc4c8402b8a8623ca00dc04f12b6049c119801a803f04ac429401b81aa2634000897d02560354015871b0206262c076812700fe02542d985310b123a5400d801f01d602a200fc0490742007c1e4836a8037006c1d441038ca2049a06ac02b000225f42ef81d3020632bc06a81231a81040e015845f024e040c21383a306fe19444c5402b9326049c706898b1aa600044be8993024e14ac04e84590056264c093800112fa027422c8e0d13160644661896f07da1ea46a8412780fe2642091c45d130503ae02481d901d5047e26a80c28233013c4ad407d873601f207dc167014a07d46cc88e48167169c05940dd8a6e032623585cb0191030e040839880ff064403f80dd018602aa06ecb991cf5030e061898d01ba25f44c7804f0cae256a06ec07f19420642061c07f00d2243c05e407f80fe037c4c580c3131a1754027895b01ba14dc2688c3b188213f4113897d0906088c34c40dd8322252c04a835d12de264c2668c8b131e114c1f7839b0bca374c3bf40c3818625f437c80950002263c227896f07da013c4ad88d501be262c01a8c50818725bc1f6804f12b6235406f8bef131501fe4b78191009e256c00a86c9125601fc055c6e9131501fe01a808d043a19b4332824d0d3e2414061404f832201fc4c880330126013c16b8985131619f44c68229028233ac4be886b030225ba03fc67d131a05046768ceb008225f400a886b12de2bcc113807f04fe0d12022c94b00660b5c000883b1882052429b84f903060114006409f87063482044c07b0112000407e819102ba01a40c680c102c501ee03d8089800e053c0008d3102b901ee07e80671d3605941028e9b06fe2d6a000c171087603f40008007029e01ec64c8c1d02f5000621d807b080a05c40d080fd183a05ec00080ab024a08cc3fc407b82e202ac06e807b08d205c407d8409023203f4044811f0279022601a80150112027c091817a81f705c407d81a0823f17a403d41198be6037207dc0dd10aa01ea06ec171032501ee0b8819302e201ec055c141029d01ee07d823300f602ac042846307e20624397873f0496092416b814b039a070c0c18d2906060c4c18687450e6a1ccc39b82a704ca0c94312834680f70fc41cc807b09ae118c08c814500d2037208cc3f100f6118c22082cd1a7901ee05583f10732046426d85450c6a01ec2ec411984b218d208ac035005a262a06ec3f107c6037207dc1710156068206ec72d075a2f22055c46302e202ac3b0813c8157037428380fb114e045405585fb05a205ac67a411581ba0052055c095045e) (ReplayFast.packedGroup 6 0xb408e80870cd616540cc845d012a029c2d480148027000c05a401180062a6404f8017002219f44eb40118cca01dc52180010eea29a2001c013120a000c0008a69004200740aa8a4302420fb408280a1002e013c4eb8ced003d000e54d844d0076275c00c8a691272000c521812507d6004c482840500d200840508155002e0044016807d153a370c03a8a9f0162005201dc0190099007e16180148033004c54d801913ae24146768ceb002a36f452140198142005c02781550041004e36d8665127201a400989d7003e024c54d844d00fe29a437c8003012a290c2f581250da600541dc803b002e00b40468019008e08ac53f4019801601a449c86db0026275c0498a9b00fe29a400f86f9012a17ac00a844d0006290c36983b90076005c1f5807b00f2029400c80c68077050c02a843701de00ec052805f012101fe00989d70cca01fa049c01313ae1994049401f8026275c332801f1536024e0008092803f004c4eb86db0cca007c049ca6900ff3084017c0a1002d007e54e83eb089a079c00a8405127201a400180b10286290c54f812509b20e6c04a834d08e21a0c3ae81150e29004e36d8013153a22ac00f8a9b1966013200fc001003e29a46768a4308b222b400a40138d5a00cc0498a7f045200bc54d80010026007c534809514860d0c2db859c805f00cc391844d005e14a429d8537012a2a7c2db8628805f10b4049802f0df2010467580c8805f0ea421684051d45006600586db0cca055401789d7005a013c53480ad148604946c38757011a16c454e8019044e30ea017c02f009b0504534402f8db61a3c0178a9d0a16013400a8ce914fd00be074800b014a019c347868902aa02ac0198093087a0b5c0968a7f04220df4169819b040a00bc0fd81c905b22c3c03f882c80fb009403e89d70066024c53f8229013633ac521407d804a1b340108155001610b449c8069009e29a437c80ad012a00dc5218589024a01f454f80b901561d8429b86d701e210f40d581a507be188c3098870811702ac06740038116000a006c00d0005027e04f8002819f22fc00140b18162000a004c009020d0116022800280d701ac00140c98382000a063c1fd0005030e6ef8002818303dc00140bf921a000a05cc2eb000502ce2dd8002815f002420c40ad989a000a055c591000502a612b8002814b39c400140a380123792050cd9f000502761a88002813720bc00140998546000a047c50f0005022600481f8810b00245a340838146000a040c009073101fe00480be80ab0154001407b8142000a03ccaf7000501de0bc800280e305b4001406f99ee000a036c0030b561bcc45f406381b2000a02fc00300be07cc57b4061850e0a441ac40378012000c1a0803701490176047800280b72b7429b84d1061a13f202cc19d0005015e6c1800280a7160422486a710d1001e00180610db230fc2dd800701c22b22003c00915ea395c0038048809730fc00140498006168c23d847f018500fe10287e480730a245da4035800601740ba80a08053000c6978e571961009e0018401023d0096374800280431b64001401f8e52000a00ec1010005006e6b88002801f003c001400b80c2000a004c0810005001e20c84fc800700240018d5301f9000e001801b0a6e0024620800b0036002400b800309a234bc29b8007029e00d406e86ef0ec2112c0ae8003000e053c07480711106067a005c003003614dc0048c410036000c00484d10a6e001c0a783831be21b5c377835702ba025444181d08013002409e801d01fa002c0c98003000e053c00f8021004a305407240258776000c003814f006a1344000807b004a16c43af844d01f10096001853709a2001c056814e804300fc00b401f8006001c0a783bb0e2e1b0c5748537003d002e0c9801d0042002c1dd800309a2000403d8189000e053c01a8537004a16c42808227047e014a012c0010006001c0a780351bba1d7c097844d08ae2a443ad80e68043064c0018537000e053c1dd87170d862ba40ae801f88b204ac00f8415044e16c461d401d80360dfc5698002803704f4004c00309ba141c004801b003a00840448380803b141c00180d1018e027402b885706fe019c2a9855100961e1200dc009003a0274033801a804723ec6a5401d803a0024283800309ba0084044803b004638d402d8cd5070619dc012806f0076000c00384ad0aae0d9c2a783d300f20b946d6401d801234fc00dc507003a064a004cd530012051423680010006001c0a780f9003614ec06480fc80371ad404a852f0b1217e4229801a8013000c004894b004e14bc04a402780ce141c025815d018204440ed80b28013141c49f8016800700246a980030325002600181930012009c317815c804f03f4004815d034205040a78d2d002d00260c4800301fa00240a78193034200a40bd80270466383409e400983ba000e02480fd0342000c00b8009029e05040ae8aef0d8a1a540f1801519d201340b24003809200240a781410dd62e34675811b0072065c0d3813f07da2fcc5fe86db000624140e240398012053c6638227171a046c67586eb0092050401c806d01fe016403185b9110e0a840c5406d82ae04d403b818480b312141e8827f09d2016437d83ed0d82219c0c2405989d21bec37e86c115d2219c208845902ad0126004814f00b200240a7814102ba))) (q (ReplayFast.packedGroup 6 0x641d48001000a112c010815500060eec3cc86bd0d861b34368800d079a10bc1f2839b14e1000600c8005001e002c052804b0042019c00080ad1882004c37c83a90092084403580150022020427882ec8027003c001801d0026006a00ec0191882002c0568001000a003c033800306ba1f84102884f096e219c5438a3d1bb21af200dc00f00060d7c1ad806704220064620802100e2002c0568001000a012c01882710d8a194c00d801d0b0e130c253837d07a6151c2a9858d04de30cc238834f0c95007602482ec8037000c00c8c41000a019c007821106be0d6c00580ad00d6012c0408d450b420ea4176863d02250066001835f001e006400d84eb06b5006e00d80030912019c0078211007e006e0078067003e01bc10883a100320e4c02580210016006c045853b09da135427582870a36063c00e80610fce068c0568183028e0c1c51e8a81024a273200dc005001e2a1c00f806f0742002c1be80190726131c0108155000614f45428aef1bfa025c35e85b1004e2a0c000801b14c228f45f68a81014e19f411a40278d9a0f340aa800306ba10b41cd8bcf194a28f421180ad150213dc53040198042006400fc00501850066005802a800b012c002851700590016007800b000a00841be843d0156000c1af8067003e03841e9806504220bb4005800506fa019c00f802101c20f4c007843d01560064001835f00ca084401f800b003e0084002837d01c20f4c2a3858d0bbe12941588ca5001e000c0188a831502235c07640198026000a002c067001e084400f804b0042015c0348519095214740028019049209143b0802703aa021402e805b06261b5c23980b903520afa013c005001e006412487610106002c0458245009614641d3851f0952019c010800306be128427d83cb0af215ac01386710616032a013c64702b5004637c81ab00210066025851d010214641d483a70952003c00f800306be009c25083cb0af2006437a85f48033003c005800306be12a4250856b000a006427d82430096147428c801f014a00840228d2f0ea602541aa8072804f009c00580a5000a006412182d30066012c28e800f03f612a428c80670422015c03481d5010a16c401a84b7111600f402082a8806b012c28e808107d214641d4844b000600c43af40278032012c28e808107d214641d4844b0952003c02b8003006201a424181d5010a16c424480030ebe2a0200cc00f0189001602585190a3a003c00280c500310016001835f000a13fa00cc00f00060d7c1ad8b230ec6000c1af835b00ce084454287e1038d004e24284891509003e007802100261d8400c800f00260ea43b0800b014a012c04580810c8206f427784eb0ec9004e0078059001602940258021074200dc01a845f188200240098007004e356c00b82cf001a045c3cb40078742008446880068027003c02c83a1006a3104268879b002500d600780210016029402b800306be00d401c80830156007c23980ad013206a405b888c8073008401c803b8872003201ac4650072003c37c805700d2120405584d10026246c01a4039808e030201ac00f00ae01a42408034806f003c00580a50096008402b8069002a119437c863d1b76011c05180c7006b02ac26881d5002612545a54015831e1b5c143809c801f003c041800b014a012c010806700060d7c034801f002a0e4c28e851707520df465c80e1058a2b341e981d7008e09d415780cd034a042415c85e11782394c3a04015801e00b4010804b00ae002c001835f00d202041d4843d06fa147c00a85e908da02640d5809501621ad42ee88e6802b003c025800b0042020421e837d0a3e31d401683a900ce007c02b806900260fdc01a80a90c36043c1ff810d021611cc2c5827719c6005415a8c66802b01a43238311002a092c16d4013805a0ea42258081003e002c0528021007200dc2ef80af012a0d6400940378042002c05980db00ce17841f4800306be00ec01b8ce9016e0b9201bc04b049a00840aa8003006200da01dc021001602cc06d80670bc2000c1af8047075d00de00a81c300060d7408d815318a22c544498a6b148a089c0f2402d80960084005851900570df421e8080803f007c01580bf010100ae00f802580422134040401f80960084005851d0a2e0df421c83a8803b19243f48094802f11ac20f83a1012a0d5c039401180e60252007c011013a06f4010800d087a002c052804b0c82000c1af80810056003c023806d03d209e41254011813a0a1c010800d087a002c052804b0c82018c02b800306be338c0218081011200ac05d88a9001f11dc24d4003804a028400b8003153200440058939003a177c01b801f153a3a340288a7f008e003c4238d36801f028400b800b003a000c54c85df002200dc00f8e8d153a19f40288a7f0096093401089d7005a290c10e801502a2003c13c8d750165007e0018a990bbe025433e89d7127201a43b080bd0156134429b86d708da02bc20d8a4300a60474534401d80960934010815500062a640088a9b001624e40348a9f0736007405e894b148602541f784530bca14bc0478431098e1bb40408707087a2e04288401d80222a7c00580a50096028400b8069153a14ac0638051008e29fa00cc43d0019004e0c78072802300840008a6900062a6404f801701d2055403b8a4300222414578801313ae) (q (ReplayFast.packedGroup 2 0xdf40ff8d450b4600a40578545016616340af80728013038421e83d318360202003c0010032001400580a5009600841d383a9001e001c001875300120fdc00a8d5b001a005c1628bbe801f0ea40258021001610e4406802480070004007800300260044541802314d9004e000800f00062a040118a6a8023) (ReplayFast.packedGroup 1 0x2f0032001400083a900760082000c003000e000400c80050016029402580211a821d4c1d480950012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21759 : (runProg 6 (evenMask 217) (s21759,get4 s21759 0) p21759).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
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
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h24 h36 h38 h44 h52 h72 h74 h85 h88 h99 h102 h103 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s21759 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4847 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z982 91),Z7063,(R u91 Z982 91),(R u91 Z982 91)⟩,(R u101 Z2322 101),Z3263⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z5327,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u27 Z1377 27),(R (R Z7506 u24 24) u88 88),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R Z2537 u97 97),Z3446⟩,⟨⟨(R Z639 u5 5),Z5854,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1533,(R Z2803 u102 102),Z3817⟩,⟨⟨Z773,Z6783,Z773,Z773⟩,(R u99 Z1848 99),(R u121 (R u91 Z3038 91) 121),(R Z4275 u36 36)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4899 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z7116 u24 24) u88 88),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,Z2374,Z3280⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5403,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u27 Z1397 27),(R (R Z7651 u24 24) u88 88),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R Z2591 u116 116),Z3525⟩,⟨⟨Z675,Z6146,Z675,Z675⟩,Z1552,(R Z2853 u103 103),Z3886⟩,⟨⟨Z804,Z6847,Z804,Z804⟩,(R u104 Z2054 104),(R u121 Z3136 121),Z4622⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z5099,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1140,(R (R Z7332 u24 24) u88 88),Z1140,Z1140⟩,(R Z2429 u103 103),Z3306⟩,⟨⟨(R u74 Z497 74),Z5491,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1447,Z7762,Z1447,Z1447⟩,(R u52 Z2665 52),Z3635⟩,⟨⟨(R u74 Z708 74),(R (R Z6484 u24 24) u88 88),(R u74 Z708 74),(R u74 Z708 74)⟩,(R u91 Z1598 91),(R u121 Z2930 121),(R (R Z4026 u8 8) u72 72)⟩,⟨⟨(R Z878 u85 85),Z6929,(R Z878 u85 85),(R Z878 u85 85)⟩,(R u74 Z2152 74),Z3192,(R (R Z4753 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z5175,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R (R Z1198 u85 85) u88 88),(R (R Z7399 u24 24) u88 88),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,Z2464,Z3357⟩,⟨⟨(R u91 Z557 91),Z5741,(R u91 Z557 91),(R u91 Z557 91)⟩,Z1505,(R Z2774 u38 38),Z3746⟩,⟨⟨Z739,Z6726,Z739,Z739⟩,(R (R Z1733 u36 36) u38 38),(R u57 Z2949 57),Z4182⟩,⟨⟨Z927,(R (R Z6981 u24 24) u88 88),Z927,Z927⟩,(R u44 Z2236 44),Z3210,(R (R Z4791 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4855 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1018,Z7071,Z1018,Z1018⟩,Z2335,Z3267⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z5353 u36 36),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1381 91),(R (R Z7511 u24 24) u88 88),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u52 Z2557 52),Z3469⟩,⟨⟨Z647,Z5870,Z647,Z647⟩,Z1539,Z2813,Z3827⟩,⟨⟨Z777,(R (R Z6818 u24 24) u88 88),Z777,Z777⟩,(R u37 Z1880 37),(R u52 (R u44 Z3069 44) 52),Z4486⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4903 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1100 21),Z7126,(R u21 Z1100 21),(R u21 Z1100 21)⟩,(R Z2380 u102 102),Z3285⟩,⟨⟨Z406,Z5409,Z406,Z406⟩,⟨(R u27 Z1404 27),(R (R Z7677 u24 24) u88 88),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u99 Z2632 99),Z3575⟩,⟨⟨Z685,(R (R Z6246 u24 24) u88 88),Z685,Z685⟩,(R u27 Z1560 27),Z2859,(R (R Z3978 u8 8) u72 72)⟩,⟨⟨Z810,Z6876,Z810,Z810⟩,(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),(R u121 Z3143 121),Z4670⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z5116,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R (R Z1144 u85 85) u88 88),(R (R Z7340 u24 24) u88 88),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,(R Z2434 u103 103),Z3313⟩,⟨⟨(R u74 Z507 74),(R Z5546 u36 36),(R u74 Z507 74),(R u74 Z507 74)⟩,Z1477,(R u37 Z2703 37),Z3661⟩,⟨⟨Z712,(R (R Z6490 u24 24) u88 88),Z712,Z712⟩,(R Z1631 u24 24),(R u121 Z2934 121),(R (R Z4046 u8 8) u72 72)⟩,⟨⟨Z904,Z6935,Z904,Z904⟩,(R u74 Z2163 74),Z3197,(R (R Z4762 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5187,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z7424 u24 24) u88 88),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2471,Z3375⟩,⟨⟨(R u44 Z583 44),(R Z5771 u36 36),(R u44 Z583 44),(R u44 Z583 44)⟩,Z1509,(R Z2779 u38 38),Z3752⟩,⟨⟨Z753,(R (R Z6736 u24 24) u88 88),Z753,Z753⟩,Z1752,(R u121 Z2973 121),Z4202⟩,⟨⟨Z933,Z6996,Z933,Z933⟩,Z2276,Z3233,(R (R Z4795 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1038 u88 88) u116 116),Z7080,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,(R Z2353 u38 38),Z3271⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z5376 u36 36),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u91 Z1387 91),(R (R Z7638 u24 24) u88 88),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2577,Z3489⟩,⟨⟨Z665,Z5990,Z665,Z665⟩,Z1543,Z2831,Z3866⟩,⟨⟨Z784,(R (R Z6826 u24 24) u88 88),Z784,Z784⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z3101 u108 108),(R Z4514 u36 36)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5061,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 Z1104 21),Z7158,(R u21 Z1104 21),(R u21 Z1104 21)⟩,Z2406,Z3293⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5431,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1424 91),(R (R Z7685 u24 24) u88 88),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u52 Z2649 52),Z3613⟩,⟨⟨(R u74 Z698 74),(R (R Z6356 u24 24) u88 88),(R u74 Z698 74),(R u74 Z698 74)⟩,(R u91 Z1584 91),(R u52 Z2870 52),(R (R Z3994 u8 8) u72 72)⟩,⟨⟨Z819,Z6891,Z819,Z819⟩,(R u121 Z2102 121),Z3158,Z4726⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5140,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 Z1162 21),Z7357,(R u21 Z1162 21),(R u21 Z1162 21)⟩,Z2439,Z3322⟩,⟨⟨(R u74 Z511 74),Z5571,(R u74 Z511 74),(R u74 Z511 74)⟩,Z1496,(R u101 Z2729 101),Z3668⟩,⟨⟨(R u74 Z716 74),Z6564,(R u74 Z716 74),(R u74 Z716 74)⟩,(R Z1653 u88 88),(R u121 Z2939 121),Z4094⟩,⟨⟨Z914,Z6956,Z914,Z914⟩,(R u99 Z2211 99),Z3201,(R (R (R Z4774 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z5191,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1331 u10 10),(R (R Z7432 u24 24) u88 88),(R Z1331 u10 10),(R Z1331 u10 10)⟩,(R u104 Z2481 104),Z3382⟩,⟨⟨(R u74 Z603 74),(R Z5780 u36 36),(R u74 Z603 74),(R u74 Z603 74)⟩,Z1513,Z2784,Z3757⟩,⟨⟨Z759,Z6768,Z759,Z759⟩,(R u99 Z1799 99),(R u121 Z2977 121),Z4218⟩,⟨⟨(R u91 Z964 91),Z7026,(R u91 Z964 91),(R u91 Z964 91)⟩,(R u101 Z2304 101),Z3245,(R (R (R Z4816 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4888 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u21 Z1046 21),(R (R Z7108 u24 24) u88 88),(R u21 Z1046 21),(R u21 Z1046 21)⟩,Z2358,Z3276⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R Z5380 u36 36),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1391 91),(R (R Z7646 u24 24) u88 88),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2587,Z3517⟩,⟨⟨Z670,(R (R Z6121 u24 24) u88 88),Z670,Z670⟩,Z1548,Z2839,Z3879⟩,⟨⟨(R Z799 u8 8),Z6833,(R Z799 u8 8),(R Z799 u8 8)⟩,(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103),(R u57 Z3110 57),Z4542⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5085,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1114,Z7296,Z1114,Z1114⟩,Z2415,Z3298⟩,⟨⟨(R u74 Z488 74),Z5448,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1428 91),Z7721,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u52 Z2656 52),Z3619⟩,⟨⟨(R u74 Z703 74),(R (R Z6456 u24 24) u88 88),(R u74 Z703 74),(R u74 Z703 74)⟩,(R u91 Z1591 91),(R u104 Z2893 104),(R (R (R Z4010 u8 8) u36 36) u72 72)⟩,⟨⟨(R Z829 u72 72),Z6921,(R Z829 u72 72),(R Z829 u72 72)⟩,Z2117,Z3178,(R (R (R Z4741 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5150 u36 36),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1194,Z7387,Z1194,Z1194⟩,(R u44 Z2448 44),Z3351⟩,⟨⟨(R u91 Z548 91),(R Z5714 u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,Z1501,(R u101 Z2740 101),Z3729⟩,⟨⟨Z728,Z6717,Z728,Z728⟩,(R Z1657 u88 88),(R u121 Z2943 121),Z4154⟩,⟨⟨Z921,(R (R Z6976 u24 24) u88 88),Z921,Z921⟩,(R u44 Z2227 44),Z3206,(R (R Z4782 u8 8) u72 72)⟩⟩,⟨⟨⟨Z191,(R Z5274 u36 36),Z191,Z191⟩,⟨(R u74 Z1350 74),Z7448,(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u121 Z2523 121),Z3388⟩,⟨⟨Z619,Z5848,Z619,Z619⟩,Z1524,Z2794,Z3811⟩,⟨⟨Z765,Z6777,Z765,Z765⟩,(R (R u99 (R Z1813 u97 97) 99) u103 103),(R u121 Z2981 121),Z4238⟩,⟨⟨(R u91 Z973 91),(R (R Z7056 u24 24) u88 88),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u101 Z2313 101),Z3258,(R (R Z4826 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4850 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z989,Z7065,Z989,Z989⟩,Z2325,Z3264⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z5334,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1378 91),(R (R Z7507 u24 24) u88 88),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2541,Z3447⟩,⟨⟨(R Z640 u5 5),Z5857,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1535,(R Z2804 u102 102),Z3822⟩,⟨⟨Z774,Z6787,Z774,Z774⟩,(R u104 (R u99 Z1851 99) 104),(R u121 (R u91 Z3040 91) 121),Z4322⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4900 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z7117 u24 24) u88 88),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,(R Z2376 u102 102),Z3282⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5404,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u27 Z1398 27),(R (R Z7673 u24 24) u88 88),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2592,Z3539⟩,⟨⟨Z679,Z6148,Z679,Z679⟩,Z1553,(R Z2855 u103 103),Z3887⟩,⟨⟨Z806,Z6869,Z806,Z806⟩,(R u104 (R (R Z2058 u102 102) u103 103) 104),(R u121 Z3137 121),Z4638⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5103,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1141,(R (R Z7333 u24 24) u88 88),Z1141,Z1141⟩,(R Z2430 u103 103),Z3308⟩,⟨⟨(R u74 Z498 74),Z5533,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u21 Z1455 21),Z7768,(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R u52 (R Z2671 u36 36) 52),Z3637⟩,⟨⟨(R u74 Z709 74),(R (R Z6486 u24 24) u88 88),(R u74 Z709 74),(R u74 Z709 74)⟩,Z1622,(R u121 Z2931 121),(R (R Z4034 u8 8) u72 72)⟩,⟨⟨Z883,Z6930,Z883,Z883⟩,Z2160,Z3193,(R (R Z4754 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z5178,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R Z1199 u88 88),Z7401,(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2465,Z3359⟩,⟨⟨(R u91 Z558 91),Z5747,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1506,(R Z2776 u38 38),Z3747⟩,⟨⟨Z750,Z6728,Z750,Z750⟩,(R (R Z1734 u36 36) u38 38),(R u57 Z2950 57),Z4190⟩,⟨⟨Z930,Z6982,Z930,Z930⟩,(R u44 Z2242 44),Z3211,(R (R Z4792 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4856 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1029,Z7072,Z1029,Z1029⟩,Z2345,Z3268⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z5357,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1383 91),Z7555,(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2560,Z3470⟩,⟨⟨Z648,Z5871,Z648,Z648⟩,Z1540,Z2815,Z3837⟩,⟨⟨Z780,(R (R Z6819 u24 24) u88 88),Z780,Z780⟩,(R u37 Z1882 37),Z3091,Z4498⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4910,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u21 Z1101 21),Z7132,(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R Z2381 u102 102),Z3290⟩,⟨⟨(R u1 Z424 1),Z5412,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1421 91),(R (R Z7679 u24 24) u88 88),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u99 Z2639 99),Z3578⟩,⟨⟨Z686,(R (R Z6302 u24 24) u88 88),Z686,Z686⟩,(R u27 Z1564 27),(R u52 Z2860 52),(R (R Z3982 u8 8) u72 72)⟩,⟨⟨Z813,Z6883,Z813,Z813⟩,(R u104 (R (R Z2063 u72 72) u102 102) 104),(R u121 Z3144 121),Z4710⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5125,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1145 u85 85) u88 88),(R (R Z7341 u24 24) u88 88),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,Z2435,Z3314⟩,⟨⟨(R u74 Z508 74),(R Z5548 u36 36),(R u74 Z508 74),(R u74 Z508 74)⟩,Z1483,(R u37 (R u21 Z2710 21) 37),Z3663⟩,⟨⟨Z713,(R (R Z6491 u24 24) u88 88),Z713,Z713⟩,Z1644,(R u121 Z2935 121),Z4054⟩,⟨⟨Z906,Z6940,Z906,Z906⟩,(R Z2164 u108 108),Z3198,(R (R Z4765 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z5188,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z7428 u24 24) u88 88),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u104 Z2475 104),Z3376⟩,⟨⟨(R u74 Z592 74),(R Z5775 u36 36),(R u74 Z592 74),(R u74 Z592 74)⟩,Z1510,Z2780,Z3754⟩,⟨⟨Z754,Z6746,Z754,Z754⟩,(R (R Z1760 u97 97) u102 102),(R u121 Z2974 121),Z4206⟩,⟨⟨Z934,Z6999,Z934,Z934⟩,(R u37 Z2278 37),Z3234,(R (R Z4796 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1040 u88 88) u116 116),(R (R Z7083 u24 24) u88 88),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,(R Z2354 u38 38),Z3273⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z5377 u36 36),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u91 Z1388 91),(R (R Z7640 u24 24) u88 88),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2584,Z3491⟩,⟨⟨Z666,(R (R Z6054 u24 24) u88 88),Z666,Z666⟩,Z1544,Z2833,Z3868⟩,⟨⟨Z787,(R (R Z6827 u24 24) u88 88),Z787,Z787⟩,(R u101 Z1901 101),(R (R Z3102 u108 108) u116 116),Z4522⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5078 u36 36),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 Z1105 21),Z7161,(R u21 Z1105 21),(R u21 Z1105 21)⟩,Z2409,Z3294⟩,⟨⟨(R u65 Z443 65),Z5432,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1425 91),(R (R Z7686 u24 24) u88 88),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u52 Z2651 52),Z3614⟩,⟨⟨Z700,(R (R Z6450 u24 24) u88 88),Z700,Z700⟩,(R u91 Z1585 91),(R (R Z2883 u24 24) u40 40),(R (R Z3998 u8 8) u72 72)⟩,⟨⟨Z822,Z6898,Z822,Z822⟩,(R u121 Z2106 121),Z3172,Z4730⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5144,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u21 Z1164 21),Z7360,(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u44 Z2441 44),Z3326⟩,⟨⟨(R u27 Z522 27),Z5572,(R u27 Z522 27),(R u27 Z522 27)⟩,(R Z1498 u85 85),(R u101 Z2732 101),Z3670⟩,⟨⟨Z721,Z6666,Z721,Z721⟩,(R Z1654 u88 88),(R u121 Z2940 121),Z4110⟩,⟨⟨Z916,Z6957,Z916,Z916⟩,(R Z2219 u108 108),Z3202,(R (R Z4777 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z5192,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u74 Z1345 74),(R (R Z7433 u24 24) u88 88),(R u74 Z1345 74),(R u74 Z1345 74)⟩,(R Z2484 u108 108),Z3384⟩,⟨⟨(R u74 Z605 74),(R Z5783 u36 36),(R u74 Z605 74),(R u74 Z605 74)⟩,Z1514,Z2788,Z3763⟩,⟨⟨Z760,Z6769,Z760,Z760⟩,(R u99 Z1801 99),(R u121 Z2978 121),Z4222⟩,⟨⟨(R u91 Z967 91),Z7029,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u101 Z2307 101),Z3247,(R (R Z4819 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4890 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1049 21),(R (R Z7112 u24 24) u88 88),(R u21 Z1049 21),(R u21 Z1049 21)⟩,Z2359,Z3277⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z5381 u36 36),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1392 91),(R (R Z7647 u24 24) u88 88),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R Z2588 u116 116),Z3519⟩,⟨⟨Z671,(R (R Z6122 u24 24) u88 88),Z671,Z671⟩,Z1549,Z2841,Z3880⟩,⟨⟨Z800,Z6837,Z800,Z800⟩,(R u37 Z1972 37),(R u57 Z3112 57),Z4546⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z5089,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1115,Z7301,Z1115,Z1115⟩,Z2418,Z3299⟩,⟨⟨(R u74 Z491 74),Z5450,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u91 Z1429 91),Z7754,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u52 Z2658 52),Z3620⟩,⟨⟨(R u74 Z704 74),(R (R Z6470 u24 24) u88 88),(R u74 Z704 74),(R u74 Z704 74)⟩,(R u91 Z1592 91),(R u104 Z2899 104),(R (R Z4014 u8 8) u72 72)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z6922,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u44 Z2128 44),Z3180,(R (R Z4744 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R Z5152 u36 36),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R (R Z1195 u85 85) u88 88),Z7390,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,Z2451,Z3352⟩,⟨⟨(R u91 Z550 91),Z5734,(R u91 Z550 91),(R u91 Z550 91)⟩,Z1502,(R Z2748 u85 85),Z3742⟩,⟨⟨Z733,(R (R Z6719 u24 24) u88 88),Z733,Z733⟩,(R Z1658 u88 88),(R u121 Z2944 121),Z4158⟩,⟨⟨Z922,(R (R Z6977 u24 24) u88 88),Z922,Z922⟩,(R u44 Z2229 44),Z3207,(R (R Z4783 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5321,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u74 Z1352 74),Z7477,(R u74 Z1352 74),(R u74 Z1352 74)⟩,(R u121 Z2525 121),Z3390⟩,⟨⟨Z621,Z5849,Z621,Z621⟩,Z1527,Z2797,Z3813⟩,⟨⟨Z766,Z6779,Z766,Z766⟩,(R (R u99 (R Z1814 u97 97) 99) u103 103),(R u121 Z2982 121),Z4242⟩,⟨⟨(R u91 Z977 91),Z7057,(R u91 Z977 91),(R u91 Z977 91)⟩,(R u101 Z2316 101),Z3259,(R (R Z4827 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4851 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u52 Z1005 52),Z7068,(R u52 Z1005 52),(R u52 Z1005 52)⟩,Z2329,Z3265⟩,⟨⟨Z247,(R Z5342 u36 36),Z247,Z247⟩,⟨(R u91 Z1379 91),(R (R Z7509 u24 24) u88 88),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u52 Z2553 52),Z3449⟩,⟨⟨(R Z642 u5 5),Z5863,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1537,(R Z2805 u102 102),Z3823⟩,⟨⟨Z775,(R (R Z6794 u24 24) u88 88),Z775,Z775⟩,(R u104 Z1857 104),(R u121 (R u91 Z3041 91) 121),(R Z4382 u36 36)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4901 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z7118,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,(R Z2377 u102 102),Z3283⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z5405,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u27 Z1400 27),(R (R Z7675 u24 24) u88 88),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R Z2593 u116 116),Z3564⟩,⟨⟨Z680,Z6162,Z680,Z680⟩,(R u27 Z1554 27),(R Z2856 u103 103),Z3888⟩,⟨⟨Z807,Z6872,Z807,Z807⟩,(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),(R u121 Z3138 121),Z4662⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5104,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1142 u85 85) u88 88),(R (R Z7337 u24 24) u88 88),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,(R Z2432 u103 103),Z3310⟩,⟨⟨(R u74 Z504 74),Z5540,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u21 Z1467 21),Z7835,(R u21 Z1467 21),(R u21 Z1467 21)⟩,(R u52 (R Z2673 u36 36) 52),Z3639⟩,⟨⟨(R u74 Z710 74),(R (R Z6488 u24 24) u88 88),(R u74 Z710 74),(R u74 Z710 74)⟩,(R Z1628 u24 24),(R u121 Z2932 121),(R (R Z4038 u8 8) u72 72)⟩,⟨⟨Z896,Z6931,Z896,Z896⟩,(R u74 Z2161 74),Z3195,(R (R Z4759 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z5180,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z7409,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u104 Z2469 104),Z3372⟩,⟨⟨Z560,Z5748,Z560,Z560⟩,Z1507,(R Z2777 u38 38),Z3749⟩,⟨⟨Z751,Z6729,Z751,Z751⟩,(R (R Z1735 u36 36) u38 38),(R u57 Z2952 57),Z4194⟩,⟨⟨Z931,Z6986,Z931,Z931⟩,(R u44 (R Z2245 u36 36) 44),Z3219,(R (R Z4793 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4857 u8 8) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1036 u88 88),Z7076,(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R Z2350 u38 38),Z3269⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z5367,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u91 Z1384 91),(R (R Z7633 u24 24) u88 88),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2573,Z3472⟩,⟨⟨Z657,(R (R Z5982 u24 24) u88 88),Z657,Z657⟩,Z1541,Z2829,Z3854⟩,⟨⟨Z781,(R (R Z6823 u24 24) u88 88),Z781,Z781⟩,(R u37 Z1883 37),(R (R Z3099 u108 108) u116 116),Z4502⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4940,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1102 21),Z7134,(R u21 Z1102 21),(R u21 Z1102 21)⟩,Z2382,Z3291⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z5421 u36 36),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1422 91),(R (R Z7680 u24 24) u88 88),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R Z2642 u116 116),Z3598⟩,⟨⟨Z687,(R (R Z6304 u24 24) u88 88),Z687,Z687⟩,(R u27 Z1566 27),Z2861,(R (R Z3986 u8 8) u72 72)⟩,⟨⟨Z815,Z6887,Z815,Z815⟩,(R u121 Z2093 121),(R u121 Z3149 121),Z4714⟩⟩,⟨⟨⟨Z88,Z5127,Z88,Z88⟩,⟨Z1148,(R (R Z7342 u24 24) u88 88),Z1148,Z1148⟩,(R u44 Z2436 44),Z3315⟩,⟨⟨(R u74 Z509 74),Z5569,(R u74 Z509 74),(R u74 Z509 74)⟩,(R Z1494 u85 85),(R u37 (R u21 Z2716 21) 37),Z3665⟩,⟨⟨(R u74 Z714 74),(R (R Z6492 u24 24) u88 88),(R u74 Z714 74),(R u74 Z714 74)⟩,Z1648,(R u121 Z2937 121),Z4078⟩,⟨⟨Z910,(R (R Z6947 u24 24) u88 88),Z910,Z910⟩,Z2170,Z3199,(R (R Z4768 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5189,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7429 u24 24) u88 88),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u104 Z2476 104),Z3378⟩,⟨⟨(R u74 Z593 74),(R Z5776 u36 36),(R u74 Z593 74),(R u74 Z593 74)⟩,Z1511,Z2781,Z3755⟩,⟨⟨Z755,Z6747,Z755,Z755⟩,(R (R Z1761 u97 97) u102 102),(R u121 Z2975 121),Z4210⟩,⟨⟨Z935,Z7022,Z935,Z935⟩,(R u37 Z2285 37),Z3236,(R (R Z4807 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z4886 u8 8) u72 72),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z1041 u88 88) u116 116),Z7094,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,(R Z2355 u38 38),Z3274⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z5378 u36 36),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u91 Z1389 91),(R (R Z7641 u24 24) u88 88),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2585,Z3495⟩,⟨⟨Z668,(R (R Z6056 u24 24) u88 88),Z668,Z668⟩,Z1546,Z2834,Z3874⟩,⟨⟨Z793,(R (R Z6828 u24 24) u88 88),Z793,Z793⟩,(R u101 Z1902 101),(R (R Z3103 u108 108) u116 116),Z4526⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5082,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1112,Z7166,Z1112,Z1112⟩,Z2411,Z3296⟩,⟨⟨(R u65 Z450 65),Z5443,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1426 91),(R (R Z7687 u24 24) u88 88),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u52 Z2652 52),Z3615⟩,⟨⟨Z701,(R (R Z6452 u24 24) u88 88),Z701,Z701⟩,(R u91 Z1586 91),Z2887,(R (R Z4002 u8 8) u72 72)⟩,⟨⟨(R Z824 u72 72),Z6917,(R Z824 u72 72),(R Z824 u72 72)⟩,(R u121 Z2109 121),Z3173,(R (R Z4735 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5145,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1173 u24 24),Z7383,(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R u44 Z2442 44),Z3339⟩,⟨⟨(R u91 Z541 91),Z5574,(R u91 Z541 91),(R u91 Z541 91)⟩,(R Z1499 u85 85),(R u101 Z2734 101),Z3725⟩,⟨⟨Z724,Z6668,Z724,Z724⟩,Z1655,(R u121 Z2941 121),Z4114⟩,⟨⟨Z918,(R (R Z6971 u24 24) u88 88),Z918,Z918⟩,(R u44 Z2224 44),Z3204,(R (R Z4780 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z5271 u36 36),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u74 Z1347 74),Z7438,(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u121 Z2516 121),Z3385⟩,⟨⟨(R Z616 u108 108),(R Z5786 u36 36),(R Z616 u108 108),(R Z616 u108 108)⟩,Z1516,Z2790,Z3799⟩,⟨⟨Z761,Z6773,Z761,Z761⟩,(R u99 Z1811 99),(R u121 Z2979 121),Z4226⟩,⟨⟨(R u91 Z970 91),Z7030,(R u91 Z970 91),(R u91 Z970 91)⟩,(R u101 Z2310 101),Z3251,(R (R Z4823 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4891 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R (R Z7113 u24 24) u88 88),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,Z2367,Z3278⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z5383,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1393 91),(R (R Z7649 u24 24) u88 88),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R Z2589 u116 116),Z3522⟩,⟨⟨Z673,(R (R Z6123 u24 24) u88 88),Z673,Z673⟩,Z1550,Z2845,Z3881⟩,⟨⟨(R Z801 u8 8),Z6843,(R Z801 u8 8),(R Z801 u8 8)⟩,(R u37 Z1973 37),(R u57 Z3118 57),Z4550⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5090,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1138,(R (R Z7308 u24 24) u88 88),Z1138,Z1138⟩,Z2421,Z3302⟩,⟨⟨(R u74 Z492 74),Z5452,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u91 Z1430 91),Z7757,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u52 Z2660 52),Z3632⟩,⟨⟨Z705,(R (R Z6472 u24 24) u88 88),Z705,Z705⟩,(R u91 Z1596 91),(R (R Z2907 u88 88) u116 116),(R (R Z4018 u8 8) u72 72)⟩,⟨⟨(R u65 Z859 65),Z6926,(R u65 Z859 65),(R u65 Z859 65)⟩,Z2148,Z3186,(R (R Z4747 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5154 u36 36),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1196 u85 85) u88 88),Z7391,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,(R u44 Z2454 44),Z3353⟩,⟨⟨(R u91 Z554 91),Z5735,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1503,Z2753,Z3743⟩,⟨⟨Z735,Z6720,Z735,Z735⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2945 121),Z4163⟩,⟨⟨Z925,(R (R Z6979 u24 24) u88 88),Z925,Z925⟩,(R u44 Z2230 44),Z3208,(R (R (R Z4789 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R Z193 u72 72),Z5322,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u74 Z1353 74),(R (R Z7501 u24 24) u88 88),(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u121 Z2529 121),Z3441⟩,⟨⟨Z622,Z5850,Z622,Z622⟩,Z1529,(R Z2800 u102 102),Z3814⟩,⟨⟨Z771,(R (R Z6781 u24 24) u88 88),Z771,Z771⟩,(R (R u99 (R Z1817 u97 97) 99) u103 103),(R u57 (R u27 Z3012 27) 57),Z4246⟩,⟨⟨(R u91 Z979 91),Z7058,(R u91 Z979 91),(R u91 Z979 91)⟩,(R u101 Z2317 101),Z3260,(R (R Z4836 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4852 u8 8) u72 72),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u52 Z1009 52),(R (R Z7070 u24 24) u88 88),(R u52 Z1009 52),(R u52 Z1009 52)⟩,Z2332,Z3266⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z5346,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1380 91),(R (R Z7510 u24 24) u88 88),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u52 Z2554 52),Z3465⟩,⟨⟨(R Z643 u5 5),Z5869,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1538,Z2806,Z3824⟩,⟨⟨Z776,Z6804,Z776,Z776⟩,(R u37 Z1879 37),Z3052,Z4470⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4902 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1095,Z7122,Z1095,Z1095⟩,(R Z2379 u102 102),Z3284⟩,⟨⟨(R Z352 u103 103),Z5408,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u27 Z1401 27),(R (R Z7676 u24 24) u88 88),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2594,Z3572⟩,⟨⟨Z681,Z6164,Z681,Z681⟩,(R u27 Z1559 27),(R Z2857 u103 103),(R (R Z3974 u8 8) u72 72)⟩,⟨⟨Z809,Z6873,Z809,Z809⟩,(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),(R u121 Z3142 121),Z4666⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z5115,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R (R Z1143 u85 85) u88 88),(R (R Z7338 u24 24) u88 88),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,(R Z2433 u103 103),Z3312⟩,⟨⟨(R u74 Z506 74),(R Z5545 u36 36),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1476,Z7848,Z1476,Z1476⟩,Z2700,Z3641⟩,⟨⟨Z711,(R (R Z6489 u24 24) u88 88),Z711,Z711⟩,Z1629,(R u121 Z2933 121),(R (R Z4042 u8 8) u72 72)⟩,⟨⟨Z901,(R (R Z6934 u24 24) u88 88),Z901,Z901⟩,(R u74 Z2162 74),Z3196,(R (R Z4760 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z5184,Z141,Z141⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z7423 u24 24) u88 88),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u104 Z2470 104),Z3373⟩,⟨⟨Z565,Z5750,Z565,Z565⟩,Z1508,(R Z2778 u38 38),Z3750⟩,⟨⟨Z752,Z6733,Z752,Z752⟩,(R Z1737 u38 38),(R u57 Z2953 57),Z4198⟩,⟨⟨Z932,Z6990,Z932,Z932⟩,(R u44 (R Z2249 u36 36) 44),Z3232,(R (R Z4794 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4858 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1037 u88 88) u116 116),Z7079,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,(R Z2351 u38 38),Z3270⟩,⟨⟨(R Z294 u72 72),(R Z5375 u36 36),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u91 Z1385 91),(R (R Z7637 u24 24) u88 88),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2574,Z3488⟩,⟨⟨Z660,(R (R Z5984 u24 24) u88 88),Z660,Z660⟩,Z1542,Z2830,Z3861⟩,⟨⟨Z783,(R (R Z6824 u24 24) u88 88),Z783,Z783⟩,(R u37 Z1885 37),(R Z3100 u116 116),Z4506⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5014 u36 36),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 Z1103 21),Z7135,(R u21 Z1103 21),(R u21 Z1103 21)⟩,Z2404,Z3292⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z5429,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1423 91),(R (R Z7681 u24 24) u88 88),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u52 Z2648 52),Z3603⟩,⟨⟨Z691,(R (R Z6354 u24 24) u88 88),Z691,Z691⟩,(R u91 Z1580 91),(R u52 Z2864 52),(R (R Z3990 u8 8) u72 72)⟩,⟨⟨Z816,(R (R Z6889 u24 24) u88 88),Z816,Z816⟩,(R u121 Z2096 121),(R u121 Z3150 121),Z4722⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5136,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 Z1160 21),Z7347,(R u21 Z1160 21),(R u21 Z1160 21)⟩,Z2438,Z3317⟩,⟨⟨(R u74 Z510 74),Z5570,(R u74 Z510 74),(R u74 Z510 74)⟩,(R Z1495 u85 85),(R u37 (R u21 Z2719 21) 37),Z3666⟩,⟨⟨(R u74 Z715 74),Z6562,(R u74 Z715 74),(R u74 Z715 74)⟩,Z1651,(R u121 Z2938 121),Z4090⟩,⟨⟨Z913,Z6949,Z913,Z913⟩,(R u99 Z2207 99),Z3200,(R (R Z4773 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5190,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1330 u10 10),(R (R Z7431 u24 24) u88 88),(R Z1330 u10 10),(R Z1330 u10 10)⟩,Z2477,Z3380⟩,⟨⟨(R u74 Z602 74),(R Z5779 u36 36),(R u74 Z602 74),(R u74 Z602 74)⟩,Z1512,Z2783,Z3756⟩,⟨⟨Z758,(R (R Z6767 u24 24) u88 88),Z758,Z758⟩,(R (R Z1763 u97 97) u102 102),(R u121 Z2976 121),(R Z4214 u36 36)⟩,⟨⟨Z936,Z7025,Z936,Z936⟩,(R u37 Z2291 37),Z3239,(R (R Z4815 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4887 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1044 21),(R (R Z7107 u24 24) u88 88),(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z2356,Z3275⟩,⟨⟨Z300,(R Z5379 u36 36),Z300,Z300⟩,⟨(R u91 Z1390 91),(R (R Z7642 u24 24) u88 88),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2586,Z3496⟩,⟨⟨Z669,Z6110,Z669,Z669⟩,Z1547,Z2836,Z3875⟩,⟨⟨Z796,Z6829,Z796,Z796⟩,(R u101 Z1903 101),(R u57 Z3106 57),Z4538⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5083,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1113,(R (R Z7295 u24 24) u88 88),Z1113,Z1113⟩,Z2412,Z3297⟩,⟨⟨(R u74 Z486 74),Z5447,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u91 Z1427 91),Z7691,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u52 Z2654 52),Z3616⟩,⟨⟨(R u74 Z702 74),(R (R Z6454 u24 24) u88 88),(R u74 Z702 74),(R u74 Z702 74)⟩,(R u91 Z1590 91),(R u104 Z2888 104),(R (R Z4006 u8 8) u72 72)⟩,⟨⟨(R Z827 u72 72),(R (R Z6920 u24 24) u88 88),(R Z827 u72 72),(R Z827 u72 72)⟩,(R Z2112 u97 97),Z3174,(R (R Z4740 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5146,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1193,Z7386,Z1193,Z1193⟩,(R u44 Z2447 44),Z3341⟩,⟨⟨(R u91 Z544 91),Z5587,(R u91 Z544 91),(R u91 Z544 91)⟩,Z1500,(R u101 Z2738 101),Z3727⟩,⟨⟨Z726,Z6713,Z726,Z726⟩,(R Z1656 u88 88),(R u121 Z2942 121),Z4122⟩,⟨⟨Z920,(R (R Z6972 u24 24) u88 88),Z920,Z920⟩,(R u44 Z2226 44),Z3205,(R (R Z4781 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z5273 u36 36),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1348,Z7442,Z1348,Z1348⟩,(R u121 Z2519 121),Z3386⟩,⟨⟨Z618,Z5847,Z618,Z618⟩,Z1517,Z2792,Z3810⟩,⟨⟨Z764,Z6774,Z764,Z764⟩,(R (R u99 (R Z1812 u97 97) 99) u103 103),(R u121 Z2980 121),Z4230⟩,⟨⟨(R u91 Z971 91),Z7036,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u101 Z2311 101),Z3252,(R (R Z4825 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4898 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z7115 u24 24) u88 88),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,Z2371,Z3279⟩,⟨⟨(R Z326 u5 5),Z5397,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u27 Z1395 27),(R (R Z7650 u24 24) u88 88),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R Z2590 u116 116),Z3524⟩,⟨⟨Z674,(R (R Z6124 u24 24) u88 88),Z674,Z674⟩,Z1551,Z2850,Z3883⟩,⟨⟨(R Z803 u8 8),Z6846,(R Z803 u8 8),(R Z803 u8 8)⟩,(R u37 Z1974 37),(R u121 Z3132 121),(R Z4578 u36 36)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5091,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1139,Z7318,Z1139,Z1139⟩,Z2427,Z3305⟩,⟨⟨(R u74 Z496 74),(R Z5467 u36 36),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1446,Z7761,Z1446,Z1446⟩,(R u52 Z2662 52),Z3633⟩,⟨⟨Z707,(R (R Z6482 u24 24) u88 88),Z707,Z707⟩,(R u91 Z1597 91),(R u57 Z2929 57),(R (R Z4022 u8 8) u72 72)⟩,⟨⟨(R u65 Z866 65),Z6927,(R u65 Z866 65),(R u65 Z866 65)⟩,(R u74 Z2150 74),Z3188,(R (R Z4751 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5155 u36 36),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1197 u85 85) u88 88),Z7397,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,(R u104 Z2463 104),Z3355⟩,⟨⟨(R u91 Z555 91),Z5736,(R u91 Z555 91),(R u91 Z555 91)⟩,Z1504,Z2768,Z3745⟩,⟨⟨Z738,Z6721,Z738,Z738⟩,Z1712,(R u57 Z2947 57),Z4178⟩,⟨⟨Z926,(R (R Z6980 u24 24) u88 88),Z926,Z926⟩,(R u44 Z2233 44),Z3209,(R (R Z4790 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z5323,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1355,(R (R Z7502 u24 24) u88 88),Z1355,Z1355⟩,(R u121 Z2532 121),Z3443⟩,⟨⟨Z628,Z5853,Z628,Z628⟩,Z1531,(R Z2802 u102 102),Z3816⟩,⟨⟨Z772,Z6782,Z772,Z772⟩,(R u104 (R u99 Z1845 99) 104),(R u121 (R u91 Z3029 91) 121),Z4250⟩,⟨⟨(R u91 Z980 91),Z7062,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u101 Z2320 101),Z3262,(R (R Z4838 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21759 ok21759)
