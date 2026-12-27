import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s39118 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326257) (lf 84667764604954) (lf 57349)) (node (lf 7315234829) (lf 1116999922052169780) (lf 7315234829) (lf 7315234829)) (node (lf 663631) (lf 7084306414808068325404) (lf 663631) (lf 663631)) (node (lf 132507057823949) (lf 806229004821676040) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 112711552868493) (lf 3457383) (lf 1062977062656868400) (lf 112711552868493)) (node (lf 1564839) (lf 1144037463741677664) (lf 1564839) (lf 1564839)) (node (lf 6241869851) (lf 9298194926834138529820) (lf 6241869851) (lf 6241869851)) (node (lf 9224480056518695862450) (lf 140749501890608) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10404369013426501156891) (lf 125353990381668) (lf 1071965570347958342) (lf 10404369013426501156891)) (node (lf 95509714830349899516968988) (lf 131952670801960) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1843297) (lf 9298023796645367906344) (lf 1843297) (lf 1843297)) (node (lf 70926889361469) (lf 8781280757807751200776) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1297089473536049180) (lf 1008893187278503966) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 140750441922744) (lf 1144037460319125600) (lf 140750441922744) (lf 140750441922744)) (node (lf 131407277777095) (lf 900825490670485556) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304358969569) (lf 1044912086343614476) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1335435) (lf 3350935) (lf 8560280126788628873242) (lf 1335435)) (node (lf 7449485359) (lf 963877535526600768) (lf 7449485359) (lf 7449485359)) (node (lf 5839167571) (lf 1080958479038251036) (lf 5839167571) (lf 5839167571)) (node (lf 69826438291503) (lf 846775145632071692) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1204243) (lf 3473779) (lf 8560181066288524214332) (lf 1204243)) (node (lf 8120639529) (lf 1144050654123114616) (lf 8120639529) (lf 8120639529)) (node (lf 53332555767837) (lf 8264952079822667284510) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980549861) (lf 135804450734148) (lf 16980549861) (lf 16980549861))) (node (node (lf 6241361947) (lf 878300893584719896) (lf 1071977664975962192) (lf 6241361947)) (node (lf 139101174472861) (lf 963865987433283630) (lf 139101174472861) (lf 139101174472861)) (node (lf 8657838173) (lf 9150368781461153497132) (lf 8657838173) (lf 8657838173)) (node (lf 141304224653533) (lf 999873890375565320) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15369412781) (lf 963877533915988008) (lf 15369412781) (lf 15369412781)) (node (lf 12027736546106338197510) (lf 900806797093486616) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 128108608659657) (lf 131954818678848) (lf 128108608659657) (lf 128108608659657)) (node (lf 9482770506747171700928) (lf 999876089398984716) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 11208302727) (lf 3162443) (lf 1062952873400696880) (lf 11208302727)) (node (lf 1369129474381414440) (lf 125357748936804) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 64327672045637) (lf 7084387479601361141788) (lf 64327672045637) (lf 64327672045637)) (node (lf 9372026984762366017742) (lf 1153019920293822476) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 98966516727954) (lf 3539325) (lf 9445804925813288452156) (lf 98966516727954)) (node (lf 94905178124558541550665754) (lf 756690508969213980) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9298167940976811344028) (lf 8412724190796216795166) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8658034793) (lf 1153057307581481030) (lf 8658034793) (lf 8658034793))) (node (node (lf 14832607389) (lf 878294296783290396) (lf 9445777921807710224476) (lf 14832607389)) (node (lf 8523341883) (lf 109963646206010) (lf 8523341883) (lf 8523341883)) (node (lf 15504007331) (lf 9371810775139363586092) (lf 15504007331) (lf 15504007331)) (node (lf 115457138711704186634616894) (lf 8117459179931387346952) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 15503581351) (lf 109962706640940) (lf 15503581351) (lf 15503581351)) (node (lf 127556839325832) (lf 7896044216647034552344) (lf 127556839325832) (lf 127556839325832)) (node (lf 132506789159081) (lf 1117015866312949856) (lf 132506789159081) (lf 132506789159081)) (node (lf 3195149) (lf 1071933684510752780) (lf 3195149) (lf 3195149)))) (node (node (node (lf 110511187435657) (lf 3244381) (lf 1153030364848504880) (lf 110511187435657)) (node (lf 12685090997) (lf 1008923977362178134) (lf 12685090997) (lf 12685090997)) (node (lf 1108007568553853078) (lf 1117002669220626460) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1007667) (lf 12013043760) (lf 1007667) (lf 1007667))) (node (node (lf 14429708439) (lf 95667176431662) (lf 1062970465587003460) (lf 14429708439)) (node (lf 33539064504349) (lf 756691608480841758) (lf 33539064504349) (lf 33539064504349)) (node (lf 123710025162911) (lf 8264925063722461151272) (lf 123710025162911) (lf 123710025162911)) (node (lf 8523833403) (lf 1062971569863491678) (lf 8523833403) (lf 8523833403))) (node (node (lf 999903581552459926) (lf 1116978478823964700) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35738356260913) (lf 125357748519012) (lf 35738356260913) (lf 35738356260913)) (node (lf 15906676963) (lf 8486340039101441851438) (lf 15906676963) (lf 15906676963)) (node (lf 70927023841401) (lf 6936669403027247153164) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 15637749897) (lf 1008913530592428078) (lf 15637749897) (lf 15637749897)) (node (lf 1925327) (lf 8412724187497681911832) (lf 1925327) (lf 1925327)) (node (lf 15906726115) (lf 9150593984532266614870) (lf 15906726115) (lf 15906726115)) (node (lf 3178785) (lf 990876586591256602) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 155655) (lf 3473717) (lf 1062934181703090202) (lf 155655)) (node (lf 59927477723149) (lf 963877535123947578) (lf 59927477723149) (lf 59927477723149)) (node (lf 7449862223) (lf 1080956280014962716) (lf 7449862223) (lf 7449862223)) (node (lf 132507057627309) (lf 846775145363636232) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 918828891648401546) (lf 3244397) (lf 1153051255569743920) (lf 918828891648401546)) (node (lf 2023591) (lf 1135032463510175844) (lf 2023591) (lf 2023591)) (node (lf 14832853203) (lf 6862945487022662680606) (lf 14832853203) (lf 14832853203)) (node (lf 8121131093) (lf 103366106054716) (lf 8121131093) (lf 8121131093))) (node (node (lf 102815008792731) (lf 16107307147) (lf 8707854103567829532742) (lf 102815008792731)) (node (lf 139101174472891) (lf 864785696119324716) (lf 139101174472891) (lf 139101174472891)) (node (lf 6510338141) (lf 1080987067146305576) (lf 6510338141) (lf 6510338141)) (node (lf 114852675792889672658288700) (lf 693629113969360904) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1368227) (lf 1116999920575774750) (lf 1368227) (lf 1368227)) (node (lf 581699) (lf 138554572406908) (lf 581699) (lf 581699)) (node (lf 131407143297191) (lf 1144024268595511348) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304358772929) (lf 846753700323491852) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1597603) (lf 3522881) (lf 8560289133987883630618) (lf 1597603)) (node (lf 12752117926) (lf 1035935129564659776) (lf 12752117926) (lf 12752117926)) (node (lf 14430150867) (lf 6862972507520915324956) (lf 14430150867) (lf 14430150867)) (node (lf 13503584176538181550126) (lf 891811141905858572) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1728659) (lf 3408249) (lf 999902477678149692) (lf 1728659)) (node (lf 12416622745) (lf 702645114417414168) (lf 12416622745) (lf 12416622745)) (node (lf 12839366271999406669852) (lf 9150422816960100646942) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16443547829) (lf 129754385449028) (lf 16443547829) (lf 16443547829))) (node (node (lf 4093878285) (lf 109964250251288) (lf 1071978764487606352) (lf 4093878285)) (node (lf 139100905906333) (lf 1135002773273673774) (lf 139100905906333) (lf 139100905906333)) (node (lf 8657838161) (lf 7084360466799689891884) (lf 8657838161) (lf 8657838161)) (node (lf 139104664527037) (lf 1152996279987863560) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 125356406571170) (lf 1035935127954047016) (lf 125356406571170) (lf 125356406571170)) (node (lf 127008023060679) (lf 9150296712871999160344) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404841) (lf 9150593972437638709312) (lf 132506789404841) (lf 132506789404841)) (node (lf 9482761497348356702400) (lf 1152998479011282956) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 891803995751907463) (lf 3293515) (lf 120952453627952) (lf 891803995751907463)) (node (lf 417811) (lf 136352864755832) (lf 417811) (lf 417811)) (node (lf 1761367) (lf 8412553052910864777244) (lf 1761367) (lf 1761367)) (node (lf 9372026984762097385646) (lf 84670381686810) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 116560313417880) (lf 3441023) (lf 1044943972181000260) (lf 116560313417880)) (node (lf 138001528610971) (lf 837755302262030364) (lf 138001528610971) (lf 138001528610971)) (node (lf 1826911) (lf 9298167906335885885470) (lf 1826911) (lf 1826911)) (node (lf 136905641238713) (lf 122057803939920) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 2080595991) (lf 878304192388087836) (lf 9445795937305731367006) (lf 2080595991)) (node (lf 12953575611) (lf 109964048859200) (lf 12953575611) (lf 12953575611)) (node (lf 57731139264581) (lf 1144024268058640428) (lf 57731139264581) (lf 57731139264581)) (node (lf 141304358985951) (lf 9445624753240890982408) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 26940786663433) (lf 1026927928967725100) (lf 26940786663433) (lf 26940786663433)) (node (lf 647235) (lf 9297996766251510611992) (lf 647235) (lf 647235)) (node (lf 8855486620552901755048) (lf 1144039663100477540) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3326221) (lf 8781641047976964751372) (lf 3326221) (lf 3326221)))) (node (node (node (lf 900803498022609030) (lf 3162463) (lf 129749620490288) (lf 900803498022609030)) (node (lf 16443220149) (lf 1135024766928781398) (lf 16443220149) (lf 16443220149)) (node (lf 5839167513) (lf 9298113862040845713436) (lf 5839167513) (lf 5839167513)) (node (lf 2007267) (lf 16576544816) (lf 2007267) (lf 2007267))) (node (node (lf 204823) (lf 102264246198330) (lf 1062971565098647620) (lf 204823)) (node (lf 68723570860061) (lf 837756401773658142) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202699612375) (lf 6862999535715749363752) (lf 140202699612375) (lf 140202699612375)) (node (lf 16980598971) (lf 1153057309863182440) (lf 16980598971) (lf 16980598971))) (node (node (lf 2080612377) (lf 1144021518205829148) (lf 2080612377) (lf 2080612377)) (node (lf 4362575921) (lf 138551888052348) (lf 4362575921) (lf 4362575921)) (node (lf 16443613413) (lf 1080969475362652206) (lf 16443613413) (lf 16443613413)) (node (lf 70927023808577) (lf 8117261023746805940236) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 7181131823) (lf 1116999921649516590) (lf 7181131823) (lf 7181131823)) (node (lf 1925339) (lf 6420178592157042720796) (lf 1925339) (lf 1925339)) (node (lf 1126030764565946594) (lf 1135039062526099552) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3375401) (lf 1071941381091885082) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 548883) (lf 3424567) (lf 8707755000186771390490) (lf 548883)) (node (lf 130304812884109) (lf 131954483085370) (lf 130304812884109) (lf 130304812884109)) (node (lf 16040714439) (lf 6641602571436743295004) (lf 16040714439) (lf 16040714439)) (node (lf 139104127393965) (lf 74772159815688) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 148439304617990) (lf 3162479) (lf 990895278289092668) (lf 148439304617990)) (node (lf 4362543157) (lf 1135033563021803622) (lf 4362543157) (lf 4362543157)) (node (lf 16846151899) (lf 7895981169550786134046) (lf 16846151899) (lf 16846151899)) (node (lf 8389566517) (lf 103366106153020) (lf 8389566517) (lf 8389566517))) (node (node (lf 6862900449933387776138) (lf 138548129915004) (lf 8781650087062056714310) (lf 6862900449933387776138)) (node (lf 103916399599773) (lf 131952939237420) (lf 103916399599773) (lf 103916399599773)) (node (lf 70925010329681) (lf 9298275998224501112872) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224768221) (lf 8191047997842755108872) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 12148088995) (lf 1144021518340046878) (lf 12148088995) (lf 12148088995)) (node (lf 1859779) (lf 1144052853481914492) (lf 1859779) (lf 1859779)) (node (lf 9076870067985174806694) (lf 1008916280176803898) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141304224686305) (lf 8191201122429109239820) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 4630618117) (lf 3227973) (lf 8781713113267584204826) (lf 4630618117)) (node (lf 130854635823270) (lf 1116999922857476160) (lf 130854635823270) (lf 130854635823270)) (node (lf 14430134419) (lf 8264925057125391384604) (lf 14430134419) (lf 14430134419)) (node (lf 140203907735783) (lf 98415686582284) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10537345171) (lf 3539321) (lf 1153024867290447932) (lf 10537345171)) (node (lf 16711688377) (lf 864774701003046936) (lf 16711688377) (lf 16711688377)) (node (lf 123709890928845) (lf 8412580075608140677150) (lf 123709890928845) (lf 123709890928845)) (node (lf 1040503) (lf 140754065293380) (lf 1040503) (lf 1040503))) (node (node (lf 10537361549) (lf 1035935126880305176) (lf 1071986461069115472) (lf 10537361549)) (node (lf 9298010295745849426076) (lf 109963243552820) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 140752589668572) (lf 8264979109117012951084) (lf 140752589668572) (lf 140752589668572)) (node (lf 9445872513900345131196) (lf 74772159954952) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6912548903) (lf 1144021519011135528) (lf 6912548903) (lf 6912548903)) (node (lf 8486466157489772093634) (lf 6862999526919656341528) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136905372803301) (lf 1117024661869101120) (lf 136905372803301) (lf 136905372803301)) (node (lf 3547567) (lf 8560181039900245147660) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1188972293469052934) (lf 3244369) (lf 130849266237488) (lf 1188972293469052934)) (node (lf 1466515) (lf 139651399639166) (lf 1466515) (lf 1466515)) (node (lf 52232641372183) (lf 900825489059872796) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303419363561) (lf 1112497969947000858) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 5838725143) (lf 107212585435160) (lf 120952453726276) (lf 5838725143)) (node (lf 1126003273486450842) (lf 963856091828633628) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 69825364451359) (lf 6420241649148895789096) (lf 69825364451359) (lf 69825364451359)) (node (lf 1153058410315284664) (lf 130849266335795) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 516127) (lf 954848892238331932) (lf 516127) (lf 516127)) (node (lf 12819325103) (lf 1026926277821235264) (lf 12819325103) (lf 12819325103)) (node (lf 64328745918533) (lf 9150593961442522431532) (lf 64328745918533) (lf 64328745918533)) (node (lf 140204578824415) (lf 1071931485487497224) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 10920940892388331929608) (lf 1135001673426501676) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1486246157188972610) (lf 1008916277895102488) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 7449976939) (lf 139654084493438) (lf 7449976939) (lf 7449976939)) (node (lf 3260687) (lf 9445732841830971326476) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1155211) (lf 3318163) (lf 1044956066809086000) (lf 1155211)) (node (lf 1515699) (lf 131956428857440) (lf 1515699) (lf 1515699)) (node (lf 8120967253) (lf 1080987066340999196) (lf 8120967253) (lf 8120967253)) (node (lf 2023635) (lf 122057803939888) (lf 2023635) (lf 2023635))) (node (node (lf 10268893321) (lf 13422952587) (lf 1071984262045827140) (lf 10268893321)) (node (lf 35738221912093) (lf 1008893187614048286) (lf 35738221912093) (lf 35738221912093)) (node (lf 140202699579551) (lf 8264979106917989695528) (lf 140202699579551) (lf 140202699579551)) (node (lf 16846250171) (lf 630578717843881992) (lf 16846250171) (lf 16846250171))) (node (node (lf 6509813785) (lf 878297595452440606) (lf 6509813785) (lf 6509813785)) (node (lf 70922862534705) (lf 1008923973939626070) (lf 70922862534705) (lf 70922862534705)) (node (lf 61029942616135) (lf 1080987067548958766) (lf 61029942616135) (lf 61029942616135)) (node (lf 70926889394241) (lf 8781343810401557757964) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1342130966965354530) (lf 878304193998700596) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 15906611405) (lf 7895918118056491204636) (lf 15906611405) (lf 15906611405)) (node (lf 1639378441399517284) (lf 9372081019704308629600) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3522857) (lf 846761397710192666) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 1062934181703188506) (lf 1204359)) (node (lf 4228259887) (lf 1144021520219095098) (lf 4228259887) (lf 4228259887)) (node (lf 22549241934) (lf 7822194192156302082076) (lf 22549241934) (lf 22549241934)) (node (lf 9298240007368015970476) (lf 1153057303420731400) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 9731932296) (lf 3342703) (lf 1071960072789721148) (lf 9731932296)) (node (lf 4362543145) (lf 138554572824700) (lf 4362543145) (lf 4362543145)) (node (lf 9224371956933029675162) (lf 900815593589293086) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980582645) (lf 108863664209988) (lf 16980582645) (lf 16980582645))) (node (node (lf 8043618172539877081226) (lf 878287699444989976) (lf 9445795924111591833670) (lf 8043618172539877081226)) (node (lf 106115557138589) (lf 837765197866680366) (lf 106115557138589) (lf 106115557138589)) (node (lf 8657838173) (lf 7084333445201925619756) (lf 8657838173) (lf 8657838173)) (node (lf 139105067049149) (lf 74771354484744) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 15369412771) (lf 878304193193394216) (lf 15369412771) (lf 15369412771)) (node (lf 1630279) (lf 7895909108658213191704) (lf 1630279) (lf 1630279)) (node (lf 66527500754985) (lf 8486511182484352008250) (lf 66527500754985) (lf 66527500754985)) (node (lf 141303956250817) (lf 9445579719443640451084) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 188423) (lf 3162439) (lf 103359462211632) (lf 188423)) (node (lf 35737416605737) (lf 1144021520621748288) (lf 35737416605737) (lf 35737416605737)) (node (lf 6241820755) (lf 7084360458003596869660) (lf 6241820755) (lf 6241820755)) (node (lf 132507191861423) (lf 1112511163147206668) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 12147990681) (lf 3391869) (lf 8781641074365243818044) (lf 12147990681)) (node (lf 9150449853405299277976) (lf 1116976280136253464) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139103322218653) (lf 1117002669354844190) (lf 139103322218653) (lf 139103322218653)) (node (lf 2089207) (lf 1112510067527876678) (lf 2089207) (lf 2089207))) (node (node (lf 121506572230797) (lf 1135014318682636312) (lf 8707863122861712195676) (lf 121506572230797)) (node (lf 4362592303) (lf 1116991673299042356) (lf 4362592303) (lf 4362592303)) (node (lf 15504023779) (lf 8486367059599694495788) (lf 15504023779) (lf 15504023779)) (node (lf 9445872510601273245884) (lf 1062924286098440200) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 11342766215) (lf 837764098019508268) (lf 11342766215) (lf 11342766215)) (node (lf 8486466157489704943750) (lf 7896017195049270280216) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835899561) (lf 1008923977697722454) (lf 136904835899561) (lf 136904835899561)) (node (lf 3227913) (lf 990868890010124300) (lf 3227913) (lf 3227913)))) (node (node (node (lf 110510650499207) (lf 3162451) (lf 999907975236206640) (lf 110510650499207)) (node (lf 11363716799950966136882) (lf 1035944475614822484) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 122609976533143) (lf 1008916278163537948) (lf 122609976533143) (lf 122609976533143)) (node (lf 140753663541480) (lf 990890334647713818) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14429659287) (lf 92368641548328) (lf 130849266335812) (lf 14429659287)) (node (lf 35738222026797) (lf 131951865495580) (lf 35738222026797) (lf 35738222026797)) (node (lf 105785658228184424664121374) (lf 8412490009113151242280) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8523849851) (lf 140754065293392) (lf 8523849851) (lf 8523849851))) (node (node (lf 122606218076311) (lf 1008913529384468508) (lf 122606218076311) (lf 122606218076311)) (node (lf 17114325167) (lf 1144019868133081152) (lf 17114325167) (lf 17114325167)) (node (lf 13134604255219359170628) (lf 9150611975841031946284) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 9445881521099734106302) (lf 9445777875628221857800) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 15637749927) (lf 837765197531136046) (lf 15637749927) (lf 15637749927)) (node (lf 1925325) (lf 8265096191712208519192) (lf 1925325) (lf 1925325)) (node (lf 8255299691) (lf 9150548947436481200212) (lf 8255299691) (lf 8255299691)) (node (lf 3195163) (lf 846761396367917082) (lf 3195163) (lf 3195163)))) (node (node (node (lf 147337511018500) (lf 3457381) (lf 1044957166320730160) (lf 147337511018500)) (node (lf 2023609) (lf 1117015865977405536) (lf 2023609) (lf 2023609)) (node (lf 1549291054145634328) (lf 9150611967044938924060) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2056371) (lf 135805524607024) (lf 2056371) (lf 2056371))) (node (node (lf 32437673631771) (lf 117657408987222) (lf 990900775847329862) (lf 32437673631771)) (node (lf 68723570810925) (lf 1144001176435408926) (lf 68723570810925) (lf 68723570810925)) (node (lf 9371954918371161194654) (lf 7822284270745919422504) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70926889607277) (lf 630578719991365640) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 6510092317) (lf 864777999202385950) (lf 6510092317) (lf 6510092317)) (node (lf 141300197728441) (lf 1035951069262037088) (lf 141300197728441) (lf 141300197728441)) (node (lf 108203214782563847118798886) (lf 7084387492795500675124) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304359002353) (lf 891789696731316236) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 3288702989) (lf 1008913530995081268) (lf 3288702989) (lf 3288702989)) (node (lf 1695823) (lf 6346436651858344083484) (lf 1695823) (lf 1695823)) (node (lf 139104396091627) (lf 630578718045208584) (lf 139104396091627) (lf 139104396091627)) (node (lf 3326251) (lf 8707709964190497603610) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 155653) (lf 3375413) (lf 990876586591420442) (lf 155653)) (node (lf 33538393350157) (lf 1135014320561684532) (lf 33538393350157) (lf 33538393350157)) (node (lf 6375989319) (lf 900812294920142876) (lf 6375989319) (lf 6375989319)) (node (lf 132507057823917) (lf 1112473779482869768) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 112711552966797) (lf 3539303) (lf 1071984262045827120) (lf 112711552966797)) (node (lf 1564823) (lf 1035953271707844708) (lf 1564823) (lf 1564823)) (node (lf 6376087579) (lf 1117024659453181980) (lf 6376087579) (lf 6376087579)) (node (lf 2007157) (lf 140746079264816) (lf 2007157) (lf 2007157))) (node (node (lf 10404369013426366930962) (lf 125357412974692) (lf 1153030364848586822) (lf 10404369013426366930962)) (node (lf 106115557187765) (lf 783720902826508332) (lf 106115557187765) (lf 106115557187765)) (node (lf 6510338141) (lf 131954818482216) (lf 6510338141) (lf 6510338141)) (node (lf 68726792364093) (lf 9445363544462503018504) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1297089473536049176) (lf 1008913529518686238) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 140750441906360) (lf 1117018061578109028) (lf 140750441906360) (lf 140750441906360)) (node (lf 131407277777063) (lf 8265006135112823734324) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304358969537) (lf 1062926485121531916) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1597579) (lf 3375425) (lf 8707854079378573721626) (lf 1597579)) (node (lf 385063) (lf 1008911878976176192) (lf 385063) (lf 385063)) (node (lf 6107603027) (lf 9150359765465805717532) (lf 6107603027) (lf 6107603027)) (node (lf 13503584176538450182222) (lf 98415686483980) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 5570256915) (lf 3539315) (lf 8707755018878469062716) (lf 5570256915)) (node (lf 8120639513) (lf 1144050657881211000) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057693) (lf 9150395795362336374814) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980549845) (lf 135804584968260) (lf 16980549845) (lf 16980549845))) (node (node (lf 33537051025421) (lf 837753102903230488) (lf 1153042459476590672) (lf 33537051025421)) (node (lf 103915996946589) (lf 1008901983707070510) (lf 103915996946589) (lf 103915996946589)) (node (lf 8657838161) (lf 9297942734051098345516) (lf 8657838161) (lf 8657838161)) (node (lf 141304224653501) (lf 1044909887320358920) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 98967590600866) (lf 1008898684836642856) (lf 98967590600866) (lf 98967590600866)) (node (lf 12027736550504384708614) (lf 7822131139562495524888) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 128108608659625) (lf 1144024269400817728) (lf 128108608659625) (lf 128108608659625)) (node (lf 9482770506747171569856) (lf 1044912086343778316) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 13355786375) (lf 3195211) (lf 1153024867290284080) (lf 13355786375)) (node (lf 434227) (lf 126457260564582) (lf 434227) (lf 434227)) (node (lf 14832804051) (lf 900822190524940316) (lf 14832804051) (lf 14832804051)) (node (lf 9372026984762366017710) (lf 1153057303689166860) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 116558702772370) (lf 3359103) (lf 108857020432452) (lf 116558702772370)) (node (lf 105016045559963) (lf 774704907478728732) (lf 105016045559963) (lf 105016045559963)) (node (lf 9298167940976811278492) (lf 8486511167091189219358) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8121032761) (lf 120952453726259) (lf 8121032761) (lf 8121032761))) (node (node (lf 121508719730829) (lf 774704907143184412) (lf 8781713149551467921500) (lf 121508719730829)) (node (lf 4228243487) (lf 1008908580776837178) (lf 4228243487) (lf 4228243487)) (node (lf 8634112179769926238370) (lf 1008916279237279788) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 115457138711701987074490430) (lf 8560181037701221892104) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 15503515783) (lf 109964250415148) (lf 15503515783) (lf 15503515783)) (node (lf 127556839325832) (lf 8264979098121896673304) (lf 127556839325832) (lf 127556839325832)) (node (lf 136904835670185) (lf 1135030264822464608) (lf 136904835670185) (lf 136904835670185)) (node (lf 3244301) (lf 1152998479011381260) (lf 3244301) (lf 3244301)))) (node (node (node (lf 110512261177481) (lf 3277149) (lf 120952453726256) (lf 110512261177481)) (node (lf 1515701) (lf 1035945575126450262) (lf 1515701) (lf 1515701)) (node (lf 9076798001593970114710) (lf 1135017067730141212) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 111830139851395718072385586) (lf 16576446512) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14429642887) (lf 107214061830190) (lf 1071977664975962180) (lf 14429642887)) (node (lf 68723570860085) (lf 774706006990356510) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202833862863) (lf 8412499016312405999656) (lf 140202833862863) (lf 140202833862863)) (node (lf 17114833147) (lf 1112518865231642718) (lf 17114833147) (lf 17114833147))) (node (node (lf 122058542669978) (lf 1116999920441557020) (lf 122058542669978) (lf 122058542669978)) (node (lf 4362592305) (lf 126457260146790) (lf 4362592305) (lf 4362592305)) (node (lf 134706081112293) (lf 9150422825756193669166) (lf 134706081112293) (lf 134706081112293)) (node (lf 70927023841377) (lf 693631312992616460) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 128105521160329) (lf 1026927929101942830) (lf 128105521160329) (lf 128105521160329)) (node (lf 1695883) (lf 8486511163792654336024) (lf 1695883) (lf 1695883)) (node (lf 16846266603) (lf 9150621006130030886998) (lf 16846266603) (lf 16846266603)) (node (lf 3211553) (lf 999883785980215322) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 286727) (lf 3522869) (lf 1071941381092048922) (lf 286727)) (node (lf 12684992653) (lf 1008908580441292858) (lf 12684992653) (lf 12684992653)) (node (lf 778319) (lf 9150341751067296202780) (lf 778319) (lf 778319)) (node (lf 139104127590605) (lf 98415418048520) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 918828892453707914) (lf 3260781) (lf 1153052355081388080) (lf 918828892453707914)) (node (lf 2023575) (lf 1144039662764933220) (lf 2023575) (lf 2023575)) (node (lf 16846135515) (lf 8264898036627138740254) (lf 16846135515) (lf 16846135515)) (node (lf 8121131061) (lf 103362079522876) (lf 8121131061) (lf 8121131061))) (node (node (lf 120407194837147) (lf 16107724944) (lf 9445723866517553774662) (lf 120407194837147)) (node (lf 103916399665325) (lf 109962706681900) (lf 103916399665325) (lf 103916399665325)) (node (lf 6510338129) (lf 9150593959243499175976) (lf 6510338129) (lf 6510338129)) (node (lf 114852565098911132447113276) (lf 7305604282303086018568) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1859747) (lf 1134993976845107230) (lf 1859747) (lf 1859747)) (node (lf 680003) (lf 139654084034686) (lf 680003) (lf 680003)) (node (lf 9076870068535266394310) (lf 9298167918430513791028) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141304224751857) (lf 7305757406889440149516) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 873787397950750854) (lf 3547567) (lf 8707863086577828479002) (lf 873787397950750854)) (node (lf 130854635823270) (lf 131954281373760) (lf 130854635823270) (lf 130854635823270)) (node (lf 14698586323) (lf 7084333436405832597532) (lf 14698586323) (lf 14698586323)) (node (lf 132507192090855) (lf 891789700019830796) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10403111059) (lf 3424633) (lf 1044938474622943292) (lf 10403111059)) (node (lf 16711622837) (lf 774702708455473176) (lf 16711622837) (lf 16711622837)) (node (lf 12839492374438441861148) (lf 900825489194090526) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16443416757) (lf 135805524607044) (lf 16443416757) (lf 16443416757))) (node (node (lf 6241361933) (lf 954870333587488792) (lf 1153043558988234832) (lf 6241361933)) (node (lf 7084401006900703232156) (lf 1144009972528431150) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 141302345490653) (lf 8264952087519248678956) (lf 141302345490653) (lf 141302345490653)) (node (lf 139104664395965) (lf 7305757404690416893960) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 125356406571176) (lf 131954482937896) (lf 125356406571176) (lf 125356406571176)) (node (lf 118210990497927) (lf 6862945483724127797272) (lf 118210990497927) (lf 118210990497927)) (node (lf 136904835915977) (lf 9298167925027583557696) (lf 136904835915977) (lf 136904835915977)) (node (lf 3162371) (lf 891789697402585100) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1122313) (lf 3342667) (lf 122052099473456) (lf 1122313)) (node (lf 1482931) (lf 136352865214584) (lf 1482931) (lf 1482931)) (node (lf 5839151127) (lf 8486340029205837201436) (lf 5839151127) (lf 5839151127)) (node (lf 9372022478413690945710) (lf 135800021188634) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1237015) (lf 3539327) (lf 1062958370958917700) (lf 1237015)) (node (lf 855787295844221082) (lf 864776900026302492) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825498701911) (lf 9371954882630858309662) (lf 69825498701911) (lf 69825498701911)) (node (lf 141303956185273) (lf 127555362160720) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 253979) (lf 878307490923020316) (lf 8781713156148537688168) (lf 253979)) (node (lf 12953575599) (lf 954868683783176256) (lf 12953575599) (lf 12953575599)) (node (lf 59930162520133) (lf 8265105209906579554348) (lf 59930162520133) (lf 59930162520133)) (node (lf 141304358887647) (lf 990866690986868744) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 57727649128457) (lf 1035935128222482476) (lf 57727649128457) (lf 57727649128457)) (node (lf 745551) (lf 8265006119719660945432) (lf 745551) (lf 745551)) (node (lf 9150634525732254580904) (lf 131956832010342) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3162383) (lf 9445723834631716569100) (lf 3162383) (lf 3162383)))) (node (node (node (lf 900812294115631238) (lf 3211615) (lf 130849266335792) (lf 900812294115631238)) (node (lf 2007221) (lf 1144031966183538774) (lf 2007221) (lf 2007221)) (node (lf 8120967255) (lf 8265105201110486532124) (lf 8120967255) (lf 8120967255)) (node (lf 2007251) (lf 120952453488688) (lf 2007251) (lf 2007251))) (node (node (lf 3825410057) (lf 107214867136570) (lf 1071978764487606340) (lf 3825410057)) (node (lf 35738221977645) (lf 864777999537930270) (lf 35738221977645) (lf 35738221977645)) (node (lf 122610245099679) (lf 7084360464600666636328) (lf 122610245099679) (lf 122610245099679)) (node (lf 17114816747) (lf 1071986461069115443) (lf 17114816747) (lf 17114816747))) (node (node (lf 4362330141) (lf 878294296917508126) (lf 4362330141) (lf 4362330141)) (node (lf 70922862567473) (lf 139651399680126) (lf 70922862567473) (lf 70922862567473)) (node (lf 1099008067021611234) (lf 1008916279371497518) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70927023611969) (lf 8191048000041778364428) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1342104577880981538) (lf 1135002772938129454) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1794187) (lf 7084261378811794538524) (lf 1794187) (lf 1794187)) (node (lf 1941613) (lf 1144046261780856928) (lf 1941613) (lf 1941613)) (node (lf 3408169) (lf 1153006175592513562) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 548899) (lf 3473719) (lf 990876586591518746) (lf 548899)) (node (lf 129754989961356) (lf 1116999922454822970) (lf 129754989961356) (lf 129754989961356)) (node (lf 16040845519) (lf 6862963500321660567580) (lf 16040845519) (lf 16040845519)) (node (lf 9298240007368016167116) (lf 98415418146824) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 148439304618014) (lf 3211631) (lf 999902477678051388) (lf 148439304618014)) (node (lf 3825639465) (lf 1144040762276560998) (lf 3825639465) (lf 3825639465)) (node (lf 14967070875) (lf 8264916051025648255006) (lf 14967070875) (lf 14967070875)) (node (lf 7852564565) (lf 135802303152188) (lf 7852564565) (lf 7852564565))) (node (node (lf 8043492070650799079562) (lf 138551552508028) (lf 9445732873716808532038) (lf 8043492070650799079562)) (node (lf 139100906021037) (lf 1116987275252531244) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510338129) (lf 9372080988917983051816) (lf 6510338129) (lf 6510338129)) (node (lf 141304224768189) (lf 8707556831907562078216) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 15369314467) (lf 878296496611885096) (lf 15369314467) (lf 15369314467)) (node (lf 1459221260487139394) (lf 5829873772398985314328) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1908841) (lf 1144024268998164538) (lf 1908841) (lf 1908841)) (node (lf 141304224686273) (lf 8560136003903971360780) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 1105927) (lf 3260741) (lf 9445795899922336022554) (lf 1105927)) (node (lf 26941189365801) (lf 1135012668542779456) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698569875) (lf 8412499009715336232988) (lf 14698569875) (lf 14698569875)) (node (lf 132507192058031) (lf 76973800554508) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12147957907) (lf 3187075) (lf 8191345264005464424508) (lf 12147957907)) (node (lf 12416524441) (lf 109961364504600) (lf 12416524441) (lf 12416524441)) (node (lf 139103322218709) (lf 963880282023968798) (lf 139103322218709) (lf 139103322218709)) (node (lf 974951) (lf 108863664291910) (lf 974951) (lf 974951))) (node (node (lf 12684861595) (lf 131954482806808) (lf 1153051255569743952) (lf 12684861595)) (node (lf 9298023808193998979228) (lf 954862086713409588) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 17181712606) (lf 9297996777246626889772) (lf 17181712606) (lf 17181712606)) (node (lf 9445872513900345000124) (lf 990866690986770440) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6912598055) (lf 783720902490964012) (lf 6912598055) (lf 6912598055)) (node (lf 7896134315035445444742) (lf 7084360455804573614104) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132506789388489) (lf 1135039060378615872) (lf 132506789388489) (lf 132506789388489)) (node (lf 3383707) (lf 8707754992490189996044) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1188972293469052932) (lf 3260753) (lf 140746078847024) (lf 1188972293469052932)) (node (lf 1482805) (lf 139651400097918) (lf 1482805) (lf 1482805)) (node (lf 122609976631495) (lf 8265006121918684200988) (lf 122609976631495) (lf 122609976631495)) (node (lf 141303419347177) (lf 84667764465690) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10268893331) (lf 85771571781660) (lf 122052099571780) (lf 10268893331)) (node (lf 1126004372998078618) (lf 1008892088102420508) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825364418591) (lf 6641602578033813061672) (lf 69825364418591) (lf 69825364418591)) (node (lf 1121531563521933496) (lf 130853897093200) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 778271) (lf 954870333855924252) (lf 778271) (lf 778271)) (node (lf 12819325087) (lf 131954281414720) (lf 12819325087) (lf 12819325087)) (node (lf 107598678076773038304280644) (lf 9298167914032467279916) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 140204578824383) (lf 1152996279988125704) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10920940896786378440712) (lf 1135014320024813612) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1695949) (lf 1117002668952191000) (lf 1695949) (lf 1695949)) (node (lf 8255283307) (lf 1144050658216755320) (lf 8255283307) (lf 8255283307)) (node (lf 3293455) (lf 8781695091172493295628) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1269899) (lf 3342687) (lf 1062970465587003440) (lf 1269899)) (node (lf 1564857) (lf 131956428505155) (lf 1564857) (lf 1564857)) (node (lf 6510256153) (lf 9298167905236374257692) (lf 6510256153) (lf 6510256153)) (node (lf 2023603) (lf 135804584968240) (lf 2023603) (lf 2023603))) (node (node (lf 12416393353) (lf 13423370384) (lf 1071986461069115460) (lf 12416393353)) (node (lf 68723839311917) (lf 131951999713310) (lf 68723839311917) (lf 68723839311917)) (node (lf 140202699514015) (lf 8486340035802906968104) (lf 140202699514015) (lf 140202699514015)) (node (lf 16846119099) (lf 6936606350433440595976) (lf 16846119099) (lf 16846119099))) (node (node (lf 6510092319) (lf 878300893987373086) (lf 6510092319) (lf 6510092319)) (node (lf 8657575985) (lf 131955757809750) (lf 8657575985) (lf 8657575985)) (node (lf 57731273252903) (lf 9150593962542034059310) (lf 57731273252903) (lf 57731273252903)) (node (lf 70926620958785) (lf 9445426597056309575692) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 1342130966965370914) (lf 878307492533633076) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 14832738445) (lf 8264852999531353325596) (lf 14832738445) (lf 14832738445)) (node (lf 1639370194860933164) (lf 1135043461646352504) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3162411) (lf 8117414153830718210074) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335431) (lf 3440955) (lf 1071941381092147226) (lf 1335431)) (node (lf 401455) (lf 109964048818240) (lf 401455) (lf 401455)) (node (lf 184724396580942) (lf 8264916049926136627228) (lf 184724396580942) (lf 184724396580942)) (node (lf 9298226494919463764140) (lf 806229005090111500) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1187980) (lf 3482023) (lf 1153024867290349628) (lf 1187980)) (node (lf 4362543129) (lf 139654084452478) (lf 4362543129) (lf 4362543129)) (node (lf 1810525) (lf 8264925058224903012382) (lf 1810525) (lf 1810525)) (node (lf 16712114405) (lf 135802974158916) (lf 16712114405) (lf 16712114405))) (node (node (lf 1286173) (lf 878294296514854936) (lf 999920069864292432) (lf 1286173)) (node (lf 139101174472885) (lf 864786795630952494) (lf 139101174472885) (lf 139101174472885)) (node (lf 794717) (lf 7822203208151649861676) (lf 794717) (lf 794717)) (node (lf 141304224719085) (lf 891787497708060680) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12148121769) (lf 878307491728326696) (lf 12148121769) (lf 12148121769)) (node (lf 56630687948871) (lf 8264843990133075312664) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500738601) (lf 9150593969139103825978) (lf 66527500738601) (lf 66527500738601)) (node (lf 141303956119745) (lf 891789696731480076) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 319495) (lf 3211591) (lf 990895278289027120) (lf 319495)) (node (lf 1369121227842879528) (lf 116561655914580) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 5704933445) (lf 900818891990007836) (lf 5704933445) (lf 5704933445)) (node (lf 131407411994799) (lf 1044912086343639052) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14295474329) (lf 3416479) (lf 9445723861019995635772) (lf 14295474329)) (node (lf 1531963) (lf 1134990678645768216) (lf 1531963) (lf 1531963)) (node (lf 139103053717661) (lf 1135017067864358942) (lf 139103053717661) (lf 139103053717661)) (node (lf 2023655) (lf 1112511167039520838) (lf 2023655) (lf 2023655))) (node (node (lf 121508719730843) (lf 1144021517937393688) (lf 8781650099156684619868) (lf 121508719730843)) (node (lf 4362592287) (lf 1135006071808557108) (lf 4362592287) (lf 4362592287)) (node (lf 15772459235) (lf 1080969475228434476) (lf 15772459235) (lf 15772459235)) (node (lf 2089087) (lf 1071931485487398920) (lf 2089087) (lf 2089087))) (node (node (lf 15503532199) (lf 878304193461829676) (lf 15503532199) (lf 15503532199)) (node (lf 128106595147913) (lf 9150395792063801491480) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108474212521) (lf 1117010368754810966) (lf 128108474212521) (lf 128108474212521)) (node (lf 3260681) (lf 999876089399083020) (lf 3260681) (lf 3260681)))) (node (node (node (lf 92919001325703) (lf 3227993) (lf 1044943972181000240) (lf 92919001325703)) (node (lf 1387172460663054386) (lf 131955624009812) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 1108007568553951430) (lf 1026930676673052700) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140753663525096) (lf 1071941381091909658) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10671546515) (lf 107213659177000) (lf 140746078945348) (lf 10671546515)) (node (lf 35738222026781) (lf 1116978479159509020) (lf 35738222026781) (lf 35738222026781)) (node (lf 140202833862875) (lf 9150359772062875484200) (lf 140202833862875) (lf 140202833862875)) (node (lf 8389615707) (lf 1062970470351863900) (lf 8389615707) (lf 8389615707))) (node (node (lf 122608365592731) (lf 1035913685531148316) (lf 122608365592731) (lf 122608365592731)) (node (lf 17114325151) (lf 116561655496788) (lf 17114325151) (lf 17114325151)) (node (lf 13134604257418583777348) (lf 6862999539014284247086) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 9445881521099733975230) (lf 8781713103371979554824) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 128104447402121) (lf 878307492130979886) (lf 128104447402121) (lf 128104447402121)) (node (lf 1679499) (lf 9150539907251877609496) (lf 1679499) (lf 1679499)) (node (lf 909419) (lf 9150593983432754987092) (lf 909419) (lf 909419)) (node (lf 3277083) (lf 84666959134746) (lf 3277083) (lf 3277083)))) (node (node (node (lf 147337511141389) (lf 3539301) (lf 1062971565098647600) (lf 147337511141389)) (node (lf 1564851) (lf 1135030260728823904) (lf 1564851) (lf 1564851)) (node (lf 1794139) (lf 9298185919634883772444) (lf 1794139) (lf 1794139)) (node (lf 1859795) (lf 130849266098224) (lf 1859795) (lf 1859795))) (node (node (lf 50031738724379) (lf 117660831580246) (lf 999907975236288582) (lf 50031738724379)) (node (lf 68723570810909) (lf 783718703803252776) (lf 68723570810909) (lf 68723570810909)) (node (lf 9371954918371161129118) (lf 8265006128515753967656) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 68727732019261) (lf 8117197971152999383048) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 6510092313) (lf 878307491057238046) (lf 6510092313) (lf 6510092313)) (node (lf 106115624304824) (lf 131956428898400) (lf 106115624304824) (lf 106115624304824)) (node (lf 108203214755541699262988326) (lf 8264979113515059462196) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141304359002337) (lf 76971183046668) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 7315267629) (lf 1026927929504596020) (lf 7315267629) (lf 7315267629)) (node (lf 5436465223) (lf 6420223628153316507676) (lf 5436465223) (lf 5436465223)) (node (lf 139104127639781) (lf 806221308240166920) (lf 139104127639781) (lf 139104127639781)) (node (lf 3178801) (lf 8781496940485470027802) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 286725) (lf 3391797) (lf 999883785980379162) (lf 286725)) (node (lf 59927477755949) (lf 878307492936286266) (lf 59927477755949) (lf 59927477755949)) (node (lf 7449731143) (lf 8412471988117571960860) (lf 7449731143) (lf 7449731143)) (node (lf 139104396091597) (lf 98415417884680) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 774704907479523466) (lf 3178861) (lf 1153049056546455600) (lf 774704907479523466)) (node (lf 2023615) (lf 131956697751652) (lf 2023615) (lf 2023615)) (node (lf 8255135771) (lf 9298275991627431346204) (lf 8255135771) (lf 8255135771)) (node (lf 8389599349) (lf 140754065293360) (lf 8389599349) (lf 8389599349))) (node (node (lf 10404369013426501148690) (lf 126453502009446) (lf 8191345269503022563398) (lf 10404369013426501148690)) (node (lf 106115557187757) (lf 810742500590780460) (lf 106115557187757) (lf 106115557187757)) (node (lf 53332690051153) (lf 1144024267790204968) (lf 53332690051153) (lf 53332690051153)) (node (lf 114852675792889672658419804) (lf 693629112627183624) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1297089473536032792) (lf 131954482855966) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1597507) (lf 131956831551590) (lf 1597507) (lf 1597507)) (node (lf 128108608413863) (lf 9298023803242437673012) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304358904033) (lf 1071933684510490636) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1335443) (lf 3408193) (lf 8781641055673546145818) (lf 1335443)) (node (lf 516143) (lf 1008913531800387648) (lf 516143) (lf 516143)) (node (lf 6107619411) (lf 9297933718055750565916) (lf 6107619411) (lf 6107619411)) (node (lf 13503516619794991923246) (lf 135799081828364) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1237139) (lf 3252619) (lf 9445624781828193304636) (lf 1237139)) (node (lf 12953526453) (lf 1144052853146370172) (lf 12953526453) (lf 12953526453)) (node (lf 68725718556701) (lf 8264979101420431556638) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980549813) (lf 127555362160708) (lf 16980549813) (lf 16980549813))) (node (node (lf 51129237069837) (lf 878304192119652376) (lf 1044957166320730192) (lf 51129237069837)) (node (lf 139100905971885) (lf 131953073455150) (lf 139100905971885) (lf 139100905971885)) (node (lf 794705) (lf 9371729710346070769708) (lf 794705) (lf 794705)) (node (lf 141304224522429) (lf 1062924286098276360) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 125355869667490) (lf 1008913530189774888) (lf 125355869667490) (lf 125355869667490)) (node (lf 118211393167559) (lf 7895918115857467949080) (lf 118211393167559) (lf 118211393167559)) (node (lf 136905372803303) (lf 8265105220901695832128) (lf 136905372803303) (lf 136905372803303)) (node (lf 9482770506746634698944) (lf 1062926485121695756) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 13355901063) (lf 3244363) (lf 108856349327408) (lf 13355901063)) (node (lf 483379) (lf 16107765899) (lf 483379) (lf 483379)) (node (lf 16443482325) (lf 7822257242551085383708) (lf 16443482325) (lf 16443482325)) (node (lf 8855513644349823500462) (lf 84665818284058) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 116560313385106) (lf 3383707) (lf 990900775847247940) (lf 116560313385106)) (node (lf 138001528627387) (lf 783712106733486108) (lf 138001528627387) (lf 138001528627387)) (node (lf 9298154428528259072156) (lf 1080987066475216926) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 113643749955258445950943288) (lf 120958292295760) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 990895282651873420) (lf 878300893853155356) (lf 8707908159957497610334) (lf 990895282651873420)) (node (lf 8523341871) (lf 131953878761530) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 131954818514988) (lf 1876069) (lf 1876069)) (node (lf 115457101795695841518534718) (lf 8707754990291166740488) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8486285992611741450374) (lf 1008900883859898412) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127556839325832) (lf 8486340027006813945880) (lf 127556839325832) (lf 127556839325832)) (node (lf 9150666052579048063176) (lf 1144037464077221984) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3260685) (lf 8191345237617185357836) (lf 3260685) (lf 3260685)))) (node (node (node (lf 110512261243017) (lf 3293533) (lf 122052099571760) (lf 110512261243017)) (node (lf 1548469) (lf 131955758227542) (lf 1548469) (lf 1548469)) (node (lf 6510272597) (lf 1144024266984898588) (lf 6510272597) (lf 6510272597)) (node (lf 2023669) (lf 108863664209968) (lf 2023669) (lf 2023669))) (node (node (lf 7895918115861830975622) (lf 98965711314996) (lf 1153042459476590660) (lf 7895918115861830975622)) (node (lf 33539064438813) (lf 783713206245113886) (lf 33539064438813) (lf 33539064438813)) (node (lf 123710025097375) (lf 8486285992607378423848) (lf 123710025097375) (lf 123710025097375)) (node (lf 16980599019) (lf 1153057309192093790) (lf 16980599019) (lf 16980599019))) (node (node (lf 122058542669974) (lf 1134992877333479452) (lf 122058542669974) (lf 122058542669974)) (node (lf 35738222010417) (lf 16107765904) (lf 35738222010417) (lf 35738222010417)) (node (lf 15906709733) (lf 900825490267832366) (lf 15906709733) (lf 15906709733)) (node (lf 70927023841345) (lf 7305604284502109274124) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1044936279962468488) (lf 131954482987054) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1794243) (lf 1080987066072563736) (lf 1794243) (lf 1794243)) (node (lf 16040943843) (lf 9150612004428334268512) (lf 16040943843) (lf 16040943843)) (node (lf 3277089) (lf 1044919782925008922) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548871) (lf 3359031) (lf 1153006175592677402) (lf 548871)) (node (lf 15906349229) (lf 1008913531397734458) (lf 15906349229) (lf 15906349229)) (node (lf 909391) (lf 9297915703657241051164) (lf 909391) (lf 909391)) (node (lf 139104127590573) (lf 891787497708085256) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 148437157003270) (lf 3309933) (lf 891816085010546748) (lf 148437157003270)) (node (lf 9076653869361316282518) (lf 131956831969382) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14832853147) (lf 9150341752166807830558) (lf 14832853147) (lf 14832853147)) (node (lf 8389566565) (lf 135802303053884) (lf 8389566565) (lf 8389566565))) (node (node (lf 120409073885339) (lf 136349106659448) (lf 8560289158177139441734) (lf 120409073885339)) (node (lf 103916399665309) (lf 963864887921655852) (lf 103916399665309) (lf 103916399665309)) (node (lf 8657838175) (lf 9298167911833444024360) (lf 8657838175) (lf 8657838175)) (node (lf 114852675792886373586534460) (lf 693629114774667272) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 15235080355) (lf 1135014319085289502) (lf 15235080355) (lf 15235080355)) (node (lf 1630403) (lf 1135043455203901560) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266394278) (lf 8265006138411358617658) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141304224751841) (lf 846753701128798220) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 872488965) (lf 3178821) (lf 8707908122574102265882) (lf 872488965)) (node (lf 15973343398) (lf 131954483134528) (lf 15973343398) (lf 15973343398)) (node (lf 14295916691) (lf 900815593455075356) (lf 14295916691) (lf 14295916691)) (node (lf 140203907735787) (lf 1112497969007476748) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14161207443) (lf 3449251) (lf 1062952873400860732) (lf 14161207443)) (node (lf 12953526441) (lf 783709907710230552) (lf 12953526441) (lf 12953526441)) (node (lf 12839492374438441811996) (lf 7822284265248361283614) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 9298276040562678857908) (lf 135805658841156) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 6241624093) (lf 963877532842246168) (lf 1062977062656868432) (lf 6241624093)) (node (lf 9298023808194401697964) (lf 837768496401563700) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 140752589668572) (lf 9297969755648862617644) (lf 140752589668572) (lf 140752589668572)) (node (lf 139104127525053) (lf 846751502105542664) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1368103) (lf 1116999921246863400) (lf 1368103) (lf 1368103)) (node (lf 127007083520135) (lf 8264898033328603856920) (lf 127007083520135) (lf 127007083520135)) (node (lf 136904835915945) (lf 9371954901322555981888) (lf 136904835915945) (lf 136904835915945)) (node (lf 3252619) (lf 8117459182130410602508) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1188963496369373188) (lf 3178833) (lf 127550328700976) (lf 1188963496369373188)) (node (lf 1532083) (lf 138551888011388) (lf 1532083) (lf 1532083)) (node (lf 6376054855) (lf 9150422815860589019164) (lf 6376054855) (lf 6376054855)) (node (lf 132507192107241) (lf 846775146571595802) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2080579607) (lf 3309953) (lf 1071965570347876420) (lf 2080579607)) (node (lf 1126004373065261234) (lf 109961632940060) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332690001951) (lf 9150611968144450551838) (lf 53332690001951) (lf 53332690001951)) (node (lf 1153058410315284712) (lf 129754385449040) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 6375596059) (lf 109961632899100) (lf 9445795942803289505896) (lf 6375596059)) (node (lf 12953575583) (lf 963875883037933632) (lf 12953575583) (lf 12953575583)) (node (lf 59930430971973) (lf 9371909854331165917228) (lf 59930430971973) (lf 59930430971973)) (node (lf 141304358887615) (lf 999873890375827464) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10920724719606218145800) (lf 131954482970668) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 876623) (lf 9298023787849274884120) (lf 876623) (lf 876623)) (node (lf 9150666052578913616040) (lf 1144040762612105318) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3211535) (lf 8560289126291302236172) (lf 3211535) (lf 3211535)))) (node (node (node (lf 900812294652502150) (lf 3244383) (lf 140746078945328) (lf 900812294652502150)) (node (lf 466983) (lf 1026943873429831776) (lf 466983) (lf 466983)) (node (lf 6510272537) (lf 9371909845535072895004) (lf 6510272537) (lf 6510272537)) (node (lf 2007219) (lf 120958292295728) (lf 2007219) (lf 2007219))) (node (node (lf 204809) (lf 105562781081664) (lf 1153043558988234820) (lf 204809)) (node (lf 35738221977629) (lf 109961767157790) (lf 35738221977629) (lf 35738221977629)) (node (lf 140202699612319) (lf 8264952085320225423400) (lf 140202699612319) (lf 140202699612319)) (node (lf 17114816731) (lf 1153051258992459884) (lf 17114816731) (lf 17114816731))) (node (node (lf 6509813789) (lf 878296495940796446) (lf 6509813789) (lf 6509813789)) (node (lf 8657575997) (lf 1008922874427998292) (lf 8657575997) (lf 8657575997)) (node (lf 1892455) (lf 131954818531374) (lf 1892455) (lf 1892455)) (node (lf 70926889590881) (lf 8559982881516640485388) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 1342130966160048162) (lf 1135014320159031342) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1925259) (lf 900806797361922076) (lf 1925259) (lf 1925259)) (node (lf 68726792478821) (lf 9298276029010826690656) (lf 68726792478821) (lf 68726792478821)) (node (lf 3424553) (lf 846761396904886298) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 9518817198302440767492) (lf 3522871) (lf 999883785980477466) (lf 9518817198302440767492)) (node (lf 1433647) (lf 1135009370007896122) (lf 1433647) (lf 1433647)) (node (lf 184724396580942) (lf 7084324429206577840156) (lf 184724396580942) (lf 184724396580942)) (node (lf 9298240007368016167084) (lf 74774777298952) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9731932296) (lf 3285391) (lf 1044938474622844988) (lf 9731932296)) (node (lf 3825639449) (lf 136355549110392) (lf 3825639449) (lf 3825639449)) (node (lf 14698569883) (lf 1080958479172468766) (lf 14698569883) (lf 14698569883)) (node (lf 7852564533) (lf 1112516663926652988) (lf 7852564533) (lf 7852564533))) (node (node (lf 8043618172539944263818) (lf 139647641542782) (lf 8707908146763358076998) (lf 8043618172539944263818)) (node (lf 139100906021021) (lf 1135001673762045996) (lf 139100906021021) (lf 139100906021021)) (node (lf 8657838175) (lf 6641611587432091074604) (lf 8657838175) (lf 8657838175)) (node (lf 139105067180253) (lf 9445426594857286320136) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12148121763) (lf 878297596123529256) (lf 12148121763) (lf 12148121763)) (node (lf 1459212463387459588) (lf 6862891440528599253016) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 66527500755045) (lf 8265105217603160948794) (lf 66527500755045) (lf 66527500755045)) (node (lf 141304224555201) (lf 8707709956493916209164) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 73735) (lf 3293509) (lf 103358656905264) (lf 73735)) (node (lf 35737416622125) (lf 1135014321366990912) (lf 35737416622125) (lf 35737416622125)) (node (lf 8043744303020015894674) (lf 9297942725255005323292) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203907735759) (lf 135799081926668) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12147990675) (lf 3219847) (lf 8560280145480326545468) (lf 12147990675)) (node (lf 16711622825) (lf 1008889889079164952) (lf 16711622825) (lf 16711622825)) (node (lf 123709890928797) (lf 1008916278297755678) (lf 123709890928797) (lf 123709890928797)) (node (lf 974935) (lf 135802974240838) (lf 974935) (lf 974935))) (node (node (lf 14832345243) (lf 1116999920173121560) (lf 1153052355081388112) (lf 14832345243)) (node (lf 1564735) (lf 1008905282241953844) (lf 1564735) (lf 1564735)) (node (lf 17181712604) (lf 900825490133614636) (lf 17181712604) (lf 17181712604)) (node (lf 9445872513899808129212) (lf 999873890375729160) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 11342766243) (lf 878297596391964716) (lf 11342766243) (lf 11342766243)) (node (lf 8486430125394151096454) (lf 900818891721572376) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789388457) (lf 1144046259633373248) (lf 132506789388457) (lf 132506789388457)) (node (lf 3178761) (lf 8781541968785162420236) (lf 3178761) (lf 3178761)))) (node (node (node (lf 84122371432583) (lf 3293521) (lf 108857020432432) (lf 84122371432583)) (node (lf 1387141674337476658) (lf 963886881576763476) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 122609976631447) (lf 1080969474154692636) (lf 122609976631447) (lf 122609976631447)) (node (lf 132507124990184) (lf 98416626106394) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10671562903) (lf 107212853870620) (lf 127550328799300) (lf 10671562903)) (node (lf 1548349) (lf 1026906486611935260) (lf 1548349) (lf 1548349)) (node (lf 105785658228184424664186958) (lf 7084324435803647606824) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 1153058410315186360) (lf 135805658841168) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 4228112411) (lf 963877533110681628) (lf 4228112411) (lf 4228112411)) (node (lf 17114325179) (lf 1116998270368809024) (lf 17114325179) (lf 17114325179)) (node (lf 13134604257418583777378) (lf 9371954890327439704108) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 140204578693311) (lf 8707854069482969071624) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 10920940896786848227336) (lf 1144021519279570988) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 1679555) (lf 1144024266716463128) (lf 1679555) (lf 1679555)) (node (lf 893035) (lf 1144052857240010876) (lf 893035) (lf 893035)) (node (lf 3326223) (lf 9445777877827245113356) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1155085) (lf 3375461) (lf 1071977664975962160) (lf 1155085)) (node (lf 1515687) (lf 131956429316192) (lf 1515687) (lf 1515687)) (node (lf 8120868889) (lf 9371954881531346681884) (lf 8120868889) (lf 8120868889)) (node (lf 2056419) (lf 135805256138800) (lf 2056419) (lf 2056419))) (node (node (lf 101165338640520) (lf 116557897359444) (lf 1153051255569743940) (lf 101165338640520)) (node (lf 68723839311901) (lf 1116979578671136798) (lf 68723839311901) (lf 68723839311901)) (node (lf 9371954918371161194702) (lf 9297996775047603634216) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9372081034554964132026) (lf 630578719186059272) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 4362313753) (lf 837756401438113822) (lf 4362313753) (lf 4362313753)) (node (lf 96718788228421268288241712) (lf 1144031962760986710) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 61029808136231) (lf 9298167915131978907694) (lf 61029808136231) (lf 61029808136231)) (node (lf 14167680482238421270592) (lf 846753699786522636) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 1417261) (lf 109964250480692) (lf 1417261) (lf 1417261)) (node (lf 15906480269) (lf 9150296715071022415900) (lf 15906480269) (lf 15906480269)) (node (lf 1639378441399517228) (lf 1144050660901109880) (lf 1639378441399517228) (lf 1639378441399517228)) (node (lf 3195179) (lf 8191201130125690634266) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1597575) (lf 3522875) (lf 1153006175592775706) (lf 1597575)) (node (lf 7449485359) (lf 109964250579008) (lf 7449485359) (lf 7449485359)) (node (lf 184724396580942) (lf 8412490002516081475612) (lf 184724396580942) (lf 184724396580942)) (node (lf 9298240007367613317292) (lf 1112473779751305228) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1187976) (lf 3359091) (lf 891816085681651772) (lf 1187976)) (node (lf 8120705081) (lf 1135043454868357240) (lf 8120705081) (lf 8120705081)) (node (lf 68725718605909) (lf 6862999530218191224862) (lf 68725718605909) (lf 68725718605909)) (node (lf 16712114389) (lf 12013142084) (lf 16712114389) (lf 16712114389))) (node (node (lf 1946378253) (lf 878296495538143256) (lf 1044956066809086032) (lf 1946378253)) (node (lf 106115557073053) (lf 109962840899630) (lf 106115557073053) (lf 106115557073053)) (node (lf 70925010313297) (lf 8264925065921484406828) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224719069) (lf 74772159791112) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15369347241) (lf 109964250382376) (lf 15369347241) (lf 15369347241)) (node (lf 12027736550504854511682) (lf 6641539518842936737816) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 132506789404901) (lf 9298167921729048674362) (lf 132506789404901) (lf 132506789404901)) (node (lf 141303419248833) (lf 76971183210508) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 581639) (lf 3227975) (lf 999902477677985840) (lf 581639)) (node (lf 1369129474381430828) (lf 117661167542358) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 6241820741) (lf 8264952078723155656732) (lf 6241820741) (lf 6241820741)) (node (lf 140203773452495) (lf 1062947927746248716) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14295670937) (lf 3441021) (lf 8707863105269526151228) (lf 14295670937)) (node (lf 4094124059) (lf 1143997877900525592) (lf 4094124059) (lf 4094124059)) (node (lf 9298167940976811344076) (lf 1144024267119116318) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2023639) (lf 1062958375723958342) (lf 2023639) (lf 2023639))) (node (node (lf 12684861581) (lf 878288799225069596) (lf 9445732885811436437596) (lf 12684861581)) (node (lf 8523358271) (lf 1144013271063314484) (lf 8523358271) (lf 8523358271)) (node (lf 15369789603) (lf 9150449846254446313516) (lf 15369789603) (lf 15369789603)) (node (lf 115457138711704186634747998) (lf 1152996279988027400) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 11745419427) (lf 864785695783780396) (lf 11745419427) (lf 11745419427)) (node (lf 15570903238) (lf 7084387477402337886232) (lf 15570903238) (lf 15570903238)) (node (lf 136905372803273) (lf 1144031966519083094) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326217) (lf 1044912086343876620) (lf 3326217) (lf 3326217)))) (node (node (node (lf 110511187370119) (lf 3178845) (lf 1062958370958917680) (lf 110511187370119)) (node (lf 1387172460931489842) (lf 1117009268907638868) (lf 1387172460931489842) (lf 1387172460931489842)) (node (lf 1108007568553951382) (lf 1035937875927810076) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 958563) (lf 103366105989168) (lf 958563) (lf 958563))) (node (node (lf 14429642899) (lf 94567664803884) (lf 999920069864292420) (lf 14429642899)) (node (lf 68723839311931) (lf 1134992877669023772) (lf 68723839311931) (lf 68723839311931)) (node (lf 123710025195679) (lf 6862972514117985091624) (lf 123710025195679) (lf 123710025195679)) (node (lf 8389615675) (lf 1071977664975962163) (lf 8389615675) (lf 8389615675))) (node (node (lf 104464276209814) (lf 1035935127148740636) (lf 104464276209814) (lf 104464276209814)) (node (lf 9371810785588751483038) (lf 117661167124566) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 130307766132963) (lf 7084387489496965791790) (lf 130307766132963) (lf 130307766132963)) (node (lf 9445881518900173848766) (lf 9445795890026731372552) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 12416524425) (lf 109964250431534) (lf 12416524425) (lf 12416524425)) (node (lf 1695939) (lf 8265105198911463276568) (lf 1695939) (lf 1695939)) (node (lf 1007723) (lf 8412724221582542372950) (lf 1007723) (lf 1007723)) (node (lf 3293467) (lf 891797393312710682) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1206988891270258692) (lf 3359079) (lf 1071978764487606320) (lf 1206988891270258692)) (node (lf 1466535) (lf 1135030264486920288) (lf 1466535) (lf 1466535)) (node (lf 6376104027) (lf 1080990364875931676) (lf 6376104027) (lf 6376104027)) (node (lf 1859763) (lf 130849870561328) (lf 1859763) (lf 1859763))) (node (node (lf 10404224882845128286226) (lf 123154967126112) (lf 1044943972181082182) (lf 10404224882845128286226)) (node (lf 68723570745373) (lf 109962438246440) (lf 68723570745373) (lf 68723570745373)) (node (lf 9371954918370892693662) (lf 1080969474959999016) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70926889492573) (lf 8190984947447971807240) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1297071879068287000) (lf 109964250300446) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 1153027620231151800) (lf 1117015862554853472) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 131407277777123) (lf 8486340042399976734772) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304359002305) (lf 990868890009862156) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 4094009357) (lf 1035935128759353396) (lf 4094009357) (lf 4094009357)) (node (lf 6376005711) (lf 6641584557038233780252) (lf 6376005711) (lf 6376005711)) (node (lf 139104127639725) (lf 630578722608611336) (lf 139104127639725) (lf 139104127639725)) (node (lf 3211569) (lf 9445579727140221845530) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 548869) (lf 3424565) (lf 1044919782925172762) (lf 548869)) (node (lf 59926672416781) (lf 109964250529850) (lf 59926672416781) (lf 59926672416781)) (node (lf 647239) (lf 8486258964412544385052) (lf 647239) (lf 647239)) (node (lf 139104396091565) (lf 135798813229064) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 918820095555379338) (lf 3195245) (lf 1071986461069115440) (lf 918820095555379338)) (node (lf 1368215) (lf 1117018065000661092) (lf 1368215) (lf 1368215)) (node (lf 14967087323) (lf 6641584558137745408030) (lf 14967087323) (lf 14967087323)) (node (lf 8121131109) (lf 103358656905267) (lf 8121131109) (lf 8121131109))) (node (node (lf 87421711769747) (lf 126456924602470) (lf 8560280150977884684358) (lf 87421711769747)) (node (lf 106115557187741) (lf 837764098355052588) (lf 106115557187741) (lf 106115557187741)) (node (lf 70925010329693) (lf 8265105207707556298792) (lf 70925010329693) (lf 70925010329693)) (node (lf 114852675792889672658419772) (lf 6936669400828223897608) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1335331) (lf 1116979578335592478) (lf 1335331) (lf 1335331)) (node (lf 565315) (lf 136355549151352) (lf 565315) (lf 565315)) (node (lf 131407143526599) (lf 954873084245606452) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304358904001) (lf 1152998479011119116) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1597587) (lf 3440961) (lf 9445723842328297963546) (lf 1597587)) (node (lf 909359) (lf 1026927930309902400) (lf 909359) (lf 909359)) (node (lf 102157552558725185994768402) (lf 9371720694350722990108) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13503584176538449985582) (lf 891789696731340812) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1269907) (lf 3375481) (lf 990895278289190972) (lf 1269907)) (node (lf 12416622761) (lf 1144052856904466556) (lf 12416622761) (lf 12416622761)) (node (lf 12839492374438441861204) (lf 8486340030305348829214) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16443547861) (lf 135805256138820) (lf 16443547861) (lf 16443547861))) (node (node (lf 51131384569883) (lf 878307490654584856) (lf 1062971565098647632) (lf 51131384569883)) (node (lf 139100905971869) (lf 1116988374764159022) (lf 139100905971869) (lf 139100905971869)) (node (lf 1056865) (lf 6862999537914772619308) (lf 1056865) (lf 1056865)) (node (lf 139104664527069) (lf 1071931485487235080) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 125356406538402) (lf 1026927928699289640) (lf 125356406538402) (lf 125356406538402)) (node (lf 127007486189767) (lf 8264852997332330070040) (lf 127007486189767) (lf 127007486189767)) (node (lf 132506789404873) (lf 1080987068756918336) (lf 132506789404873) (lf 132506789404873)) (node (lf 9482770504547611443392) (lf 1071933684510654476) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 13356032135) (lf 3260747) (lf 5369266224) (lf 13356032135)) (node (lf 417827) (lf 16107765955) (lf 417827) (lf 417827)) (node (lf 134155184283858) (lf 8264979100320919928860) (lf 134155184283858) (lf 134155184283858)) (node (lf 9372026984762365821102) (lf 98416625844250) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 116560313417874) (lf 3408255) (lf 999907975236206660) (lf 116560313417874)) (node (lf 138001394393243) (lf 810733704497758236) (lf 138001394393243) (lf 138001394393243)) (node (lf 9298167940976408625308) (lf 9150593953745941037086) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141303956283625) (lf 120954265763920) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1302559) (lf 837755301926486044) (lf 8781713150650979549278) (lf 1302559)) (node (lf 8523341855) (lf 1135009370343440442) (lf 8523341855) (lf 8523341855)) (node (lf 59930430972003) (lf 1117002670294368300) (lf 59930430972003) (lf 59930430972003)) (node (lf 141304358985967) (lf 8781541966586139164680) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1384489) (lf 1008913530458210348) (lf 1384489) (lf 1384489)) (node (lf 15570903176) (lf 9150422813661565763608) (lf 15570903176) (lf 15570903176)) (node (lf 9150666052579048063144) (lf 131956697792612) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3293453) (lf 8560280119092047478796) (lf 3293453) (lf 3293453)))) (node (node (node (lf 756688309946753158) (lf 3342685) (lf 127550328799280) (lf 756688309946753158)) (node (lf 16443220149) (lf 1117010368419266646) (lf 16443220149) (lf 16443220149)) (node (lf 8120885333) (lf 1080980469271134236) (lf 8120885333) (lf 8120885333)) (node (lf 2056437) (lf 12013142064) (lf 2056437) (lf 2056437))) (node (node (lf 1253401) (lf 107214464483380) (lf 1044957166320730180) (lf 1253401)) (node (lf 68723570860077) (lf 810734804009386014) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202833862815) (lf 9150368779262130241576) (lf 140202833862815) (lf 140202833862815)) (node (lf 16980599003) (lf 1153049059969204328) (lf 16980599003) (lf 16980599003))) (node (node (lf 999903581552459926) (lf 1135014318951071772) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362575929) (lf 136352864796792) (lf 4362575929) (lf 4362575929)) (node (lf 16443580645) (lf 8265006131814288850990) (lf 16443580645) (lf 16443580645)) (node (lf 70927023808609) (lf 693631313797922828) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 3959808045) (lf 1116988374428614702) (lf 3959808045) (lf 3959808045)) (node (lf 1925315) (lf 9150593950447406153752) (lf 1925315) (lf 1925315)) (node (lf 16846282987) (lf 1117024664016584800) (lf 16846282987) (lf 16846282987)) (node (lf 3326241) (lf 1062934181702926362) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 286739) (lf 3408183) (lf 891797393983979546) (lf 286739)) (node (lf 15906218125) (lf 1035935129162006586) (lf 15906218125) (lf 15906218125)) (node (lf 14966972615) (lf 6420241642551826022428) (lf 14966972615) (lf 14966972615)) (node (lf 130307497500845) (lf 891787500996575240) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 148439304486918) (lf 3342701) (lf 103359462277180) (lf 148439304486918)) (node (lf 1515577) (lf 1117019164512288870) (lf 1515577) (lf 1515577)) (node (lf 14967070931) (lf 6420241643651337650206) (lf 14967070931) (lf 14967070931)) (node (lf 8389566549) (lf 891816092325429308) (lf 8389566549) (lf 8389566549))) (node (node (lf 120409073901723) (lf 136352529252472) (lf 8707863110767084290118) (lf 120409073901723)) (node (lf 139100906021045) (lf 1008900884195442732) (lf 139100906021045) (lf 139100906021045)) (node (lf 794719) (lf 9371954888128416448552) (lf 794719) (lf 794719)) (node (lf 141304224768237) (lf 8117261021547782684680) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 11611218083) (lf 1144001176099864606) (lf 11611218083) (lf 11611218083)) (node (lf 1728707) (lf 1144050654458658936) (lf 1728707) (lf 1728707)) (node (lf 9076843046387410583718) (lf 9298023806540972556346) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141304224751809) (lf 8117414146134136815628) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 4630585349) (lf 3195205) (lf 8781695098869074690074) (lf 4630585349)) (node (lf 15973466287) (lf 1116998270033264704) (lf 15973466287) (lf 15973466287)) (node (lf 14698602707) (lf 7822203199355556839452) (lf 14698602707) (lf 14698602707)) (node (lf 132507192090799) (lf 76971183071244) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14161240211) (lf 3473785) (lf 1071960072789819452) (lf 14161240211)) (node (lf 12953526425) (lf 810731505474502680) (lf 12953526425) (lf 12953526425)) (node (lf 123709890978005) (lf 8265006123018195828766) (lf 123709890978005) (lf 123709890978005)) (node (lf 991351) (lf 140749501890628) (lf 991351) (lf 991351))) (node (node (lf 51131384569869) (lf 1008913529116033048) (lf 1153049056546455632) (lf 51131384569869)) (node (lf 9298023808194401697948) (lf 864790094165835828) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15101313244) (lf 7084387488397454164012) (lf 15101313244) (lf 15101313244)) (node (lf 9445872513900345131228) (lf 891787497708224520) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3154452519) (lf 1135014319756378152) (lf 3154452519) (lf 3154452519)) (node (lf 127008023044231) (lf 6862972505321892069400) (lf 127008023044231) (lf 127008023044231)) (node (lf 128108608430249) (lf 1080989267780206656) (lf 128108608430249) (lf 128108608430249)) (node (lf 3318163) (lf 8191246158425383026700) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1188972292462395396) (lf 3211601) (lf 129749620391984) (lf 1188972292462395396)) (node (lf 1466531) (lf 138551888470140) (lf 1466531) (lf 1466531)) (node (lf 52232641470535) (lf 9297996768450533867548) (lf 52232641470535) (lf 52232641470535)) (node (lf 141303419363565) (lf 891811142845382682) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 5838675991) (lf 83572548526104) (lf 1153030364848504900) (lf 5838675991)) (node (lf 9224227824150620029082) (lf 954848892573876252) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701855) (lf 9150620975343705309214) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445854497302812360888) (lf 135805524607056) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 253975) (lf 109964250284060) (lf 253975) (lf 253975)) (node (lf 17114341567) (lf 1008911879311720512) (lf 17114341567) (lf 17114341567)) (node (lf 64328477483077) (lf 1080987067414741036) (lf 64328477483077) (lf 64328477483077)) (node (lf 141304358756543) (lf 1062924286098538504) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10920940896786848227366) (lf 1116999921515298860) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 876635) (lf 963880281621315608) (lf 876635) (lf 876635)) (node (lf 1925227) (lf 136355549610104) (lf 1925227) (lf 1925227)) (node (lf 3244303) (lf 8707863078881247084556) (lf 3244303) (lf 3244303)))) (node (node (node (lf 900812294652559497) (lf 3277151) (lf 999920069864292400) (lf 900812294652559497)) (node (lf 93696104730989123072213014) (lf 1035951072684589152) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8120885273) (lf 8486511165991677591580) (lf 8120885273) (lf 8120885273)) (node (lf 2056439) (lf 120954265763888) (lf 2056439) (lf 2056439))) (node (node (lf 466969) (lf 107215269789760) (lf 1062977062656868420) (lf 466969)) (node (lf 68723839311925) (lf 963857191340261406) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202699579599) (lf 7084387486198430908456) (lf 140202699579599) (lf 140202699579599)) (node (lf 17114816699) (lf 5682227753418909384712) (lf 17114816699) (lf 17114816699))) (node (node (lf 4362330137) (lf 783713205909569566) (lf 4362330137) (lf 4362330137)) (node (lf 4362543153) (lf 131955623592020) (lf 4362543153) (lf 4362543153)) (node (lf 57731273482311) (lf 1144024268192858158) (lf 57731273482311) (lf 57731273482311)) (node (lf 70926889590849) (lf 8707556834106585333772) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1342130966965370924) (lf 1144021519413788718) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 8634058124478226382986) (lf 7822131141761518780444) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 68726792429613) (lf 9372063005305799114848) (lf 68726792429613) (lf 68726792429613)) (node (lf 3457321) (lf 7305757414586021543962) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 1044919782925271066) (lf 1138823)) (node (lf 3288719399) (lf 1135014320964337722) (lf 3288719399) (lf 3288719399)) (node (lf 184724396580942) (lf 900814493943431196) (lf 184724396580942) (lf 184724396580942)) (node (lf 8855504637150434525356) (lf 1153019920025387016) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9731932296) (lf 3309935) (lf 1062952873400762428) (lf 9731932296)) (node (lf 8120639541) (lf 136355549569144) (lf 8120639541) (lf 8120639541)) (node (lf 16846119067) (lf 9371720695450234617886) (lf 16846119067) (lf 16846119067)) (node (lf 7852433461) (lf 1071960072789655603) (lf 7852433461) (lf 7852433461))) (node (node (lf 8043618171440365453450) (lf 139651064135806) (lf 9445777909713082318918) (lf 8043618171440365453450)) (node (lf 106115557138605) (lf 810743600102408238) (lf 106115557138605) (lf 106115557138605)) (node (lf 6510321745) (lf 6862972516317008347180) (lf 6510321745) (lf 6510321745)) (node (lf 139105067180221) (lf 846751500763267080) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 15369347235) (lf 878300894658461736) (lf 15369347235) (lf 15369347235)) (node (lf 1459221259480481796) (lf 7084252369413516525592) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 57731273498665) (lf 9150548933142830039098) (lf 57731273498665) (lf 57731273498665)) (node (lf 141303956250849) (lf 8781496932788888633356) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 4764803079) (lf 3342661) (lf 891816085010481200) (lf 4764803079)) (node (lf 35737416622121) (lf 1144019867797536832) (lf 35737416622121) (lf 35737416622121)) (node (lf 1744981) (lf 6862999529118679597084) (lf 1744981) (lf 1744981)) (node (lf 140203907735727) (lf 990890333708189708) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14295670931) (lf 3375485) (lf 8707854098070271393852) (lf 14295670931)) (node (lf 16711622809) (lf 131951597060120) (lf 16711622809) (lf 16711622809)) (node (lf 139103322218701) (lf 131954818400286) (lf 139103322218701) (lf 139103322218701)) (node (lf 2040055) (lf 990900781685899334) (lf 2040055) (lf 2040055))) (node (node (lf 103914386186381) (lf 1134990678310223896) (lf 8560289170271767347292) (lf 103914386186381)) (node (lf 4362592315) (lf 131953476108340) (lf 4362592315) (lf 4362592315)) (node (lf 6913040483) (lf 8265006130714777223212) (lf 6913040483) (lf 6913040483)) (node (lf 9335178535360133824700) (lf 1044909887320522760) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11745435815) (lf 878300894926897196) (lf 11745435815) (lf 11745435815)) (node (lf 8486466154191170060422) (lf 7822230218754297856024) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835899593) (lf 1144030867007455316) (lf 136904835899593) (lf 136904835899593)) (node (lf 3211529) (lf 9445624755439914237964) (lf 3211529) (lf 3211529)))) (node (node (node (lf 92918464454791) (lf 3342673) (lf 990900775847247920) (lf 92918464454791)) (node (lf 11363716799950966136882) (lf 1008922877850550356) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 118211661586583) (lf 9298023790048298139676) (lf 118211661586583) (lf 118211661586583)) (node (lf 140753663541484) (lf 84670381948954) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10268893319) (lf 86871083409438) (lf 129749620490308) (lf 10268893319)) (node (lf 35738222026805) (lf 1035913685866692636) (lf 35738222026805) (lf 35738222026805)) (node (lf 105784551419033653416149022) (lf 8264916056523206393896) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 2056315) (lf 140749501890640) (lf 2056315) (lf 2056315))) (node (node (lf 6375596059) (lf 1008892087766876188) (lf 6375596059) (lf 6375596059)) (node (lf 12819226783) (lf 1135012668878323776) (lf 12819226783) (lf 12819226783)) (node (lf 13134568226422340206660) (lf 8486529189186280128556) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 140203773386943) (lf 8707863076682223829000) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11342766217) (lf 810743599766863918) (lf 11342766217) (lf 11342766217)) (node (lf 1794253) (lf 7896161310237346398232) (lf 1794253) (lf 1794253)) (node (lf 7449960547) (lf 8265105231896812109908) (lf 7449960547) (lf 7449960547)) (node (lf 3162395) (lf 9445795892225754628108) (lf 3162395) (lf 3162395)))) (node (node (node (lf 147336437276676) (lf 3391845) (lf 1153042459476590640) (lf 147336437276676)) (node (lf 1515671) (lf 1117015862219309152) (lf 1515671) (lf 1515671)) (node (lf 8120967193) (lf 8486529180390187106332) (lf 8120967193) (lf 8120967193)) (node (lf 2056403) (lf 129754385449008) (lf 2056403) (lf 2056403))) (node (node (lf 1269787) (lf 116561319952468) (lf 1153052355081388100) (lf 1269787)) (node (lf 33538661785629) (lf 1134993977180651550) (lf 33538661785629) (lf 33538661785629)) (node (lf 8265145767599913156766) (lf 900825489865179176) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 2072701) (lf 7305541231908302716936) (lf 2072701) (lf 2072701))) (node (node (lf 6509797401) (lf 878304192522305566) (lf 6509797401) (lf 6509797401)) (node (lf 141300197744829) (lf 1026943870007279712) (lf 141300197744829) (lf 141300197744829)) (node (lf 108203214782563847118798918) (lf 9371954891426951331886) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 141304359002361) (lf 76970377740300) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 4094042157) (lf 954870335466537012) (lf 4094042157) (lf 4094042157)) (node (lf 129757137707148) (lf 9371657643955939688476) (lf 129757137707148) (lf 129757137707148)) (node (lf 1639378441399468076) (lf 1144052859924365436) (lf 1639378441399468076) (lf 1639378441399468076)) (node (lf 3309867) (lf 8560136011600552755226) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204363) (lf 3309885) (lf 8191345245313766752282) (lf 1204363)) (node (lf 3288719399) (lf 954870336271843392) (lf 3288719399) (lf 3288719399)) (node (lf 22549364817) (lf 8486276978811053899804) (lf 22549364817) (lf 22549364817)) (node (lf 1957999) (lf 98415686320140) (lf 1957999) (lf 1957999))) (node (node (lf 9731932296) (lf 3391859) (lf 8117459208518689669180) (lf 9731932296)) (node (lf 3825541145) (lf 1135043458626453624) (lf 3825541145) (lf 3825541145)) (node (lf 68725987057749) (lf 900818892124225566) (lf 68725987057749) (lf 68725987057749)) (node (lf 16712114357) (lf 16576544836) (lf 16712114357) (lf 16712114357))) (node (node (lf 4093878299) (lf 878297595049787416) (lf 1062970465587003472) (lf 4093878299)) (node (lf 139101174472877) (lf 954858788178526254) (lf 139101174472877) (lf 139101174472877)) (node (lf 6510321745) (lf 1080959579623637036) (lf 6510321745) (lf 6510321745)) (node (lf 141304224719037) (lf 990866690986606600) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15369412777) (lf 954870334661230632) (lf 15369412777) (lf 15369412777)) (node (lf 12027664488512300269574) (lf 6862900447727854010392) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136904835916005) (lf 1008916280579457088) (lf 136904835916005) (lf 136904835916005)) (node (lf 9482770506747171700960) (lf 990868890010025996) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 10134560903) (lf 3342663) (lf 1044938474622779440) (lf 10134560903)) (node (lf 1369129474381430824) (lf 123158725681248) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 7852433477) (lf 9150395794262824747036) (lf 7852433477) (lf 7852433477)) (node (lf 140203773452463) (lf 1071933684510515212) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14295670941) (lf 3473789) (lf 9445795918614033694780) (lf 14295670941)) (node (lf 8254873627) (lf 711654512695427100) (lf 8254873627) (lf 8254873627)) (node (lf 8265136760400524181660) (lf 8265105202209998159902) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 2039929) (lf 1153030368271532102) (lf 2039929) (lf 2039929))) (node (node (lf 14832345229) (lf 756690508633669660) (lf 8707908158857985982556) (lf 14832345229)) (node (lf 4228341791) (lf 864793392700719162) (lf 4228341791) (lf 4228341791)) (node (lf 15772475619) (lf 9298023798844391161900) (lf 15772475619) (lf 15772475619)) (node (lf 115457138711704186634747966) (lf 891787498379329544) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 15503515811) (lf 878307491996762156) (lf 15503515811) (lf 15503515811)) (node (lf 13490503816) (lf 900822190256504856) (lf 13490503816) (lf 13490503816)) (node (lf 136905372803241) (lf 131956429357152) (lf 136905372803241) (lf 136905372803241)) (node (lf 3178765) (lf 1062926485121794060) (lf 3178765) (lf 3178765)))) (node (node (node (lf 92919001391241) (lf 3195229) (lf 1071965570347876400) (lf 92919001391241)) (node (lf 12685090997) (lf 1135023667417153620) (lf 12685090997) (lf 12685090997)) (node (lf 1108003719927611542) (lf 131954818383900) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1007715) (lf 135802302988336) (lf 1007715) (lf 1007715))) (node (node (lf 10671546503) (lf 107213927612460) (lf 1044956066809086020) (lf 10671546503)) (node (lf 33539064504365) (lf 1144000076923781148) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202833862871) (lf 7084333443002902364200) (lf 140202833862871) (lf 140202833862871)) (node (lf 8523833435) (lf 1153042462899437660) (lf 8523833435) (lf 8523833435))) (node (node (lf 122056462254230) (lf 131954482839580) (lf 122056462254230) (lf 122056462254230)) (node (lf 1581121) (lf 123158725263456) (lf 1581121) (lf 1581121)) (node (lf 15638241507) (lf 8264979110216524578862) (lf 15638241507) (lf 15638241507)) (node (lf 2105473) (lf 693631311650439180) (lf 2105473) (lf 2105473))) (node (node (lf 15637881001) (lf 963877534318641198) (lf 15637881001) (lf 15637881001)) (node (lf 1794255) (lf 9150548914451132366872) (lf 1794255) (lf 1794255)) (node (lf 16040960235) (lf 1080987070233313366) (lf 16040960235) (lf 16040960235)) (node (lf 3326235) (lf 84667764441114) (lf 3326235) (lf 3326235)))) (node (node (node (lf 95118293082253) (lf 3408231) (lf 1153043558988234800) (lf 95118293082253)) (node (lf 1466519) (lf 1144037459983581280) (lf 1466519) (lf 1466519)) (node (lf 8255152219) (lf 9150620974244193681436) (lf 8255152219) (lf 8255152219)) (node (lf 1728691) (lf 140746078707760) (lf 1728691) (lf 1728691))) (node (node (lf 10404368998033204142098) (lf 123158389719136) (lf 1062958370958999622) (lf 10404368998033204142098)) (node (lf 95507501207548606221221916) (lf 1008898685172187176) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9371950412022486253726) (lf 9150449844055423057960) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926889492541) (lf 8707493781512778776584) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1297089471254331416) (lf 963877533244899358) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 140750441922748) (lf 1135030261064368224) (lf 140750441922748) (lf 140750441922748)) (node (lf 128108608643271) (lf 9297996781644673400884) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304358969585) (lf 999876089398820876) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 7315365933) (lf 131954483036212) (lf 7315365933) (lf 7315365933)) (node (lf 7449747535) (lf 6862945485923151052828) (lf 7449747535) (lf 7449747535)) (node (lf 139104396091621) (lf 1112466082901360648) (lf 139104396091621) (lf 139104396091621)) (node (lf 3309873) (lf 891797393312874522) (lf 3309873) (lf 3309873)))))))
set_option maxRecDepth 524288 in
private def p39118 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c40af84e124ca026c47c88ed069a1e6c0ae890d01aa11bc4675265903201c439e9263813623b292dc073249709dc139815c8e7b01cc39e481980e2206411287652496484c04d8914a497496c9294975866e0cf44ba880b131d20663af925b249601cc038809b24a6484c0af84c9122a1ac436c8819067a1d0446788c302ea0a6c46288d31046051416a83749033245436c86b100e6057c264807101aa057419a835311d2497c3a0824505ba234c46388bb10320b04930c11d02423df292fc07301aa057419a815f0992245492b86b10db21d04411925d918a230a92dd24b06be01cc03881470676496c3af809b14f648640a282d5017202ec47288f505221a5c12c91e706e9496e29a924b80e2492c92d852b0136089453d87650ede242448a890d0d7246b42de88f0a4b7492c92cd25524a701c4929525580e6054c0a58fe2a49701cc038921302be14ac04d82250eca2452517c163145d490e35b82b50d9d4846241815701fd0afe1418380844b01c404d8e831cfe0fb403983e324aa235c15f924311c2089411182272116492c469921302be245432384c909c21d0c47c88c31192231445688231022495c46780cf04de0a8c14f8295121a236490888e4a4af01cc06a80b902ba23941a9834d11d2454c476482f916a20ba921d25511ae01cc921525580e6052c7f552538136235a15fc073247e0afc476873d869a0e0413b815c857f48fc92588d300e6057c2648e831fd60fac1f18bdb122a13d419e80e102ba0d4c1ab88e911c20afc15e822703ce1cf482188dd11860c8c46288e51046454a928c387248f00c49238076a36b170c8da524f81c24936214845ea49701cc7f58071023a3e1a924c38700f2491e1ca92458f92208441b524386ae08a4143815ca48320f445287cea47f01c404d523d90d222cc426523b880e00f403d9239a2ee023a414c829105623025edc0730046008400b83e3246e057c278835b02ba2f6c47e817b119d48de46b817311f929ee46b816f119d201e4568806902f231440b493794f605ec49b523586ae08a2919c4b92433234c90c88d6a46316d48f9522f8b524892916c30f239d48ae35280c6a45308d4470522791da24343b48914a44b06ec2c752238696486a2aec55d0d01478e35b82b523c5488635b85b90d9d487e35b91e2a43b0d341c0521b836e08a2908c5bf11392a5633b873294e30d643224a2b94e22a543b98a2aa4130ab48d9c34f06f929fe53f91b2a2ff073c137917f0fd129fe9048a7e90170d5490847b18f62202a12cc24304b148660b588eca3c312e4039807123c1485e488876f11d91fbe44d87eea42b0e0413a8228a42701cc273815ea42301cc907c24d0dde0b4a906c6070e6929fe51b877314fd22ae45688aaa4171a8439952098ece1da451152078b66196a902c6e30e61480e3f7889b115d480630681a6a3ff180c0d351fd8c0e1cc28fdc8051151058e0b18a7b0ede288a0b1c76d0ee628ca0afc15f0506058a8fcc17f23ef1f048fac8b50fc547ce35085ff0ad619d439751f18d4a1cca8f7c7b1105147b629c856a9103226c44051eb8d6e1a6c8f482750d9d227635b869f05561b3a3d9c7b3113a198a8f4c5390b1d479e4128805917620128f2c6ef0eb520363d9880d04dd1fb645687ec90fb231443e51e38d321b3a8f0c3210289477e33c828ca3bb1b8c34051db863203128b2c24d22c9476612686b90dde1a028ebc265034d2a8682786fd20912a7654e8aa10eca28ba8b2c6ef22c947563b88a9ca3a721f446287e8a3a308042ea85f4845f1b8c3ac422d845a0a041174739891a044a39ac7390cce1cd2600cc0119d60b8467751cf849a1ba416851cd849a0b2a6fac6a30e6d2f7635b8bdc87071aec0df85410b190dfe1c1827306fd37ce6d88df30eca37d28e5c6a70ad547263c4834f0eb5471e15981e4810f01c404351c580e2083c1fa8088a33b466c8ce91c3911247064528830a37f0ab40f291bd85020df28ddc3f3027e021a8dcc2b10da90ed61c683b4a36f1adc8dac2b50da946ce5508a770ed628ba8d8c6bd0c5a0fbc21784e90dda1174141875aa35f199c33b844697cf0acc06c80f497bf0ad43694bdb81aa034c27b83eb00552f665ec8bdb17be11945f351ad856e1b525eec2b70da52f665eb8bdd08ce2f625ebc46b08e22f5a8d5c1c10a7216328d4c69b0d99469e07084f106b6117433b875aa34b01e48d1c23b23431f0445a87fca33f22cc3f9519d870e153401783968f5b01e43e187ad10620e5a8cdc54d0be546663e287f7912a218a3d7c7af0fed465e24786808feb22d43fa5195807a464e1108090a32302448b8d1710fe9463e24983eea31b00dc027518b8bb608740f651898d321b428c3c2af0701461645d889e907322cc41c51838baa17ca8c0c26f100645fe462880ca2fb00f4048517b83c201aa8b5c35b0dc645aa8bcc3cd03d945de3df917591661f2a8b9c8b30fad45c645a87cca2df223443887c6a2db127c3478708a2d71ae4273877b0eb545a6058802aa2cf1aec0dd828ca2cb0d54169516386aa1bbc1675161832600aa8afc2af01e9457635c863f22b707042c85159837616bc1d4858e84af0a4412182eb04ad455e06c845c9bc71acc35a8de29ac70cdc19c8d62a2ab01141dc515385220b5c1ba51518a6e15e28a7c18f00552eee148829b1775) (ReplayFast.packedGroup 6 0x4272444c43d083e12a4443d2a7109d20c6427888c8fe7221c45a884e879300c4947807880a70f341e4919b0a9a221444488b3114a1fcc41881ed000a0e5a028c05300020142973c12f25cb10f492852e385060dea8ddc07123754b5e06a915ea5a31f149548184a49f1af49274bb397660b8c5de52ab836e08aa166c24d05994a4695586f72522100487f92d70dfe4b8c96847d78fae22cc3f052e3a20614ac1f992d9890e4b62970c2b705191f9e41087e6a5bf4b6c1f7524d8d7a493296ed1cd0de94b6e2f385e50d014b6609f84c2a5af43fc38190f8a5ab0da40c052d388024b4620590faa59f0a941bd52919f6610047d5929106d21f1c3ffc8710ffe4ae2966c21316114b2e8889101081243ea888c3ff07fa4442955c40125564272964c1fb0be94b1e01383eea58b039c06152c38eae13ea960c21b16054afe3a58646a57b1ba416652bb87221a02955c1f704360da420083cd047a1ff445a888725554ade45a92b6a573086c11e52b7910e17d295ac2af06f54ace28384aaa563467c44252af81e60a32956c50f03014aae2fa90fe9f6708141018fb28f9320843e452a9912a1f92953c8b510bd4a9635e845ea547213c950c525083d4a76243874b25394a7e243929d8a5613ea94dc12d09554a6603980a70e714a5e2fa8887116a4a5642792938a46107a948c12900f54a3e3e4882110ae107a946cd3f00fe2d5a945c02d00f14a269328854a50f1af435c84fea50b0f5c1e992838d7a1ae427a528184fa19f42c6527f83ba01b2364c6c90d01476e016804e8fb7476c061471f912a1f6a389c7130e3e1a0293ec2290c9549ee15a82b700cd49e61ec83d30ca21604320526da4da01e28b7c703041204bc2fa916f00f549de1ea83db24e70944127802aa4db45bc2fa51a5805a072c8d2526b8dee17d2932c8710ffd498e3a5879ea4c3215c4338417079612a2286c50d0a33146492cc50b0a2e44f228cc50d2246140c895450d8a1a148c28c911aa4af0e348b3828d076a0edc0da83e3081e00ac218845ca4ab078c079806ca4a706c48a8488d8a3e107a27ec871111913e627e83df09f1479631a862d07dd475606e845c954b1ae41aa91e48eb71ae43ad4a9d86261ba439842cb849a0c2c165819514ef029c0154a37856a07924a1c24d128528ce54e8a7714661d8451b4a778ed21dbc5524a2f811e1f2e02687cb11661ed20b1ca2f02c6475453b523380e6057a90cd2171219484e01a91e180f21f0445a87b7009946d6200918980f22f6e3e4882110ae1062425c84b07a129ee132832e93730e1c0188417072a263e417884e931700c403c8987882e26063e4882110ad251e15580c092870d4c16546d18d6e1b4249bc6b7236923d63e1804f0f7322943dc46d58d6e0ac42de86d4918b1adc36a48239046251c173894290470ba417e89b8903308a40e086408e7b206491f89110e7a208c19088c506fd1cf647a923f1046260439e88c5926e208c3be88c524b1260649b881907d60f6c9328964926f48fc40c891111ea48fc41187950e7b1cf446b48f5a47e208c40c801f24aa24dc47a816d24c2244447e852b09660dfc18d80c6926f495491f8823103224dc462891106421df41bf4937a47e208c40c91e1122123d691f88d2918b0fac1f184fb24d613d2411c819104623149398936919f1f34465c8b5110d23165ed88f524b6208c4628071013601cc1f5815f07c613d4070815d06a60cd426488fd11da2454474817902f61ac437088d3119e1d0446591ef24ad23163af88c314fd208e038809b1032244441188f500e6057c270925b17b62314112878d12f3243493688ce918b1d7c91388c38d6e4622411cbdb122a23d403980d502ba0d4c47486e10d6220644888335050a057c2648979044a1d0429588c324c22314469882324ad25e63af9275244d23d65ed881911ea25e44c0923314652606112881907d60f8c4c0925509fe261c91f8914930f1da491f86bd14f6243493a89109303263c4c58769130e1adc93a921292f323d41128bdb07d60f8c27d9255130225e43b5898e91eb2f6c1f583e311ea13ec92c48f580e2498c909875f103201cc038809b24b2494c90c89110a560cec0a283150f1a02ec05c82d511d2243447a88e5053a1a248a991e7a3ce0962909c071013629ea49bc93714652f6e40c807117b6484c04d89110ef648ca939c91124e629325edc07101362f6a919c071013648cc29a5275856e4622939c07124e3018404a526b80e60d3492fc0e102b948de2df924297b72f6c47648f9869e1e1c1c04819903201c404d88fd246e497c47c88cea4bf49ac05d925ea4b301cc0af925891f301c404d807302e2494c1a6815d01c211b447c526b80e2026c40c86f707d60f6c46992658986498292fc81900e2026c47e86f707d60f6c25e88f5093e14948315237903201c404d88fd11da1dc45ed923702f605e4467925f11a52066038881924c60fac935926507020d3c14282250dee0f6c038927102364984262844501361b444868761122949c6935837f0a6a01c40a0926f8136234a932d26b044a0ac4157926524aa01c404d890d119e1d8448a84df24db11bc47c5265a4ca494a90ac34b242949ae40c807124d6498a930c07300e249847af812b1fc149ae3ce807124d3026c48442c1848a03e41605267848a0b02932c81900e6)) (q (ReplayFast.packedGroup 6 0x1efc03e43a388d20e8a2aec5630ab94f5e29c858c908b155443c8844a7ab1ddc399537b881a4dea9e9c3d307c2185a9e8c88104dd4f3e214845ca79b02fc0d553a7881a4e9a9e5c5df0c9a185a008c01110b94f2622c80e4a76b11f49da53c78aca185a9e2c6a30e654f0e005808ca4f31d2c93c53c183c2019a9dfc74b09e94ef637982cea777036c06f802aa77345d404753b78e3e1f4404753b58a0612a28c7c413231d4ece37e85f4a763086c00987cd0121004e3fa85d50436004c42053af8f6a20e41cf5191843646449b453ad902222129d5d34b00cd4ea61168ac4a74f00d48c953a5a5ca423a2afc18b0abd4e8e3ab828ca74321dc43f539f80624e7621e8394a73706240155399890204029cbc5f5079e12aa008d1730902004407f5395901e2322008c01110214e4e2b883a0a72300d4026538f857607c29c6cff12717029c0895389805a01da9c3c44d25854e169b59038a70716043224013802607b29c0c035011d4dfe20883b28abf157c2be8542a6fb4a647f8537b806a4de61138090a6ef00d40485375843a347a9b9d17526d54dc605380c2a6df01e49b6c00101214dae10d8092a6d317549b3c21b03dd4d960f0806ca6c713ec9b0c6ef06aa0b329afc22122f94d760ab9211269300240475319804a0302987c5d125d3088431352cb8b020ed2961c03d073d4af68ba8090a53b086c940c091001607b293ad17524a7086c8be51b190fe21c43845153806a454610d8090853f00b414f5111849a4c625ebc0d501e9233631a91b0917719bc98748b987f64d2245ac3fb083122ce1c392e8915b104c96148a58d66494a451c47717ad228635991508af71acc2bd45778d6615da2bcc6b30af10e561c3839487270e1c1c94397870e0e5a362c6af0d891d0635887408e871ac43a147458d621d1239fc6b10e7d0e761c4839c87470e241d143a187120e8244fc5951b9d0976121825c84ab090c12a425b8486096a1cfc389073d226e19b91529123093495e482ba5960fec888482188264a7240ec82b10391fc641587f0901f22b440747f990421fe23efc8210fbd1f5641087d4908322d44204879913621e243bc8bb113d21c645d88b890d322ec43b485b90e2233240fc871103d2166452885a907b229441e44279166109a408c8b3102100564598014909322cc4484847916621a2331c8a30cc521164508662884f216421343d1908e0f42421c84507a1210642183d0902721241e8481190820f42137c81304dd203e408826e8f57203c13740158f5600528bec40722f948be35b92748dab1e6436a52258d764892910c6bb245d475621891d4845f1ae411751eb856a48822cfc59f23d547a635d91e8a4131e1c90451c98d72472239cc0730e71469e35c91a6a35b1adc8d651a98d6e46a28dcc6b723712f7e35b8bdea3571aec8d5411580e60452088c0730221045e0398116823301cc08c43b9871a0ee21d8c38d076145561c6915497770a745dd42d3849a0b4a168c24d05a11d6635c8758822701cc0894435871e10d2045c0710115021603880848da71adc36946cf8d6e1b3a366c6b70d991d7635c875c8b1f1aec2c7515b8d76456a2c8c6bb0b21162e35d858a84af1a5412b458d8d7616321dbc38d076d0ece1c683b28a870e442a151598d7a4562044c0710111455e35e915688b71af422d44638d7a118a22ec6bd08b9118635e84609bc719cc9404975867625d244ac6af1bc521be44a886ea6b7098c0605359809a4d5e3e087b6a6ab10441f7533989164ce29a9c6c1170d4d463e087cca69f0f4c1ef84be912f21c444b47c1916a1f0241dc03d07121edc3e6883b009a013c0478091073e033c1a181af053d1f063e0934ca69700fc9a5534d840201e29a5c041051945fe2e88626853f476c026829f22fd474e8e981cea387470c2f9534780624d1a9a4c02d268d1ef641087bca68f2f6c03b53458e0612aa9a1c03723b54d0601b9314a30b09bc3319185101d4cfe0ef828ca67b0dec152933b855e030299cc4890d014cde00781028f5b00c43d652cba596100c2029128a66b0514561485f90be22d43f18180a667078c14652eb82524baa998c7af0fb92056137882b10291f9615e8b428fb322d43ec47bb8f761f92997c12d023e404a996c02501894cae3f287bb009947d68fa885e9fe707840d54f619fe63d840908f8e9fe704740958ff2a6531edc993c8b50f814c961b98b52a6470dcc5a75321871e0fba98fc02d25f94c7684886fd2135458e1269162a637289451c87671461218e43188951065407e80f8fc5024e3daa80fc123025e407a689c6ed0eb5344638185f49a1b344468687671a2546868d0823ca6334af42615309869a4c240b252cd86d24b32167c24d06a60b3a98bc7c1116a1edc98ac0ed00994c4e094811f025a3da2988c993137e08dc4da530f8cea179c2c7864a88bf1af4335845ea61b2d645a7876716a94c2e12682cea61309dc1bd525f86ae497a983c68125b60e441f753058d7a0e3c22f530386d208f2947c407251d20064108800a603098c0d152ff88521a0297ec1cb2319227e44f8662a5f74a3462b52f1a5e2040a97cc131014e031a97bc01b03494bd600d81a2a5e71e7461052f1801e07c2977c00503e14bb6222844325b54bae08f8f668f7722543dd52e9806215343d652918a3612a2947d2910802) (q (ReplayFast.packedGroup 6 0x7d424384bf098a21b437b85fd0fc64adc856549d905a04fc0458487007a023c3e687d10fea20bc954886d097e10dc1ca8005293a50b4856486d8a0214ac43654b1813a46eaa57c28702c952b628781532957102c01e8873889a135c43994a98faa4d42a53c5d510811f5e416809d010e46ec09890a71fe2052c79680350fad4cae40888850be51f5e28d80ed0fae05fc001932aa94b135c22483b2a5bf104496f54a38442024aa50c21b03d5527e2ea81fb03d952760fa949b843652662ea81eca92f045ca248112a8fb010c4168071285642b48cd947ca32710348c9549587e604e4043549390c64ed2436c86d0301524614b86c4a91f089c8be548d898612fc35186e50d01522e37783550eb150eea1d87cea9130d4c08b548790e21c1aa42d3b526a2520e3ea8866a903052c20680930c4a225c3e9547f82964e02948c43d252151f685583bb259551ee03080c2a8f30384230533388fe499a0edc1db26654d6e079935aa8ef17548cd547588122042436c373216121ae08e8483029a135c435886d0fb220f407f8009073d51ce095924688a311448c2547188865052a37c00b231551b6234817ea8d710c49525469826a519e0538116a8c7518c9a053afa68200dc201844d275d51961f781170de20b32a31c7b7264e4e22a2bc4550869515605493a588a610d29c9c1990055207640e86629f1b10149c9482d9f1a20b4853812b274951469b084fe8faf12040a580ff0fae05fa98bc035262d50ee3dc9314a85f12040a593b701fd491e1c49246a6b303cc9a553578036069a416cf8d1d223a4c9ac882d213a0e34a17811b023a3fc4039848d014e045c39c835326ae00cc01a94551e594d5e9ab83f1285e046c7c6811d1fe212348478031105a42741c6807328a250ec98a8f2d00863e34a179359211e00c49ab83f1023604747f8848d014e1ce408b8353105a42741c6807328a250ec98a8f2d1d223a4ca2ad457005550be9ab83f1105a42741c68f8d211e00c403b87bf22ea45cca17946100125134a2a5461a89a0232a15c38d2855517e0a9850f26a251760bf9439a5521f429abc82d213a0e349ac8f8d1d223a4c856908f26ae00cc01a8f2d2872046c08e8ff100e61234053938b022e00ac1a99457a80206240799434a8734d5c019803100ee50fc3df90ab22ea4b2c857840d28b650be0a5942f26f94dc609a9370a803026c03453578062500408d9357023a3fc4246938b014e045c1a98073071a3a44749943721564c54796804303c24954015806d031250d6078828ca80350fc855803100ee1f0c3dc87bf22ea4c5479680432596500485753e7808e0a329a8c40b02a6023a416cf8d26a2423c9f38407007a20b4018944f1fe212341f88395086e131438a938b014e045ca19c353059920b6a1c882ca6a33e34856908f00624d44a199434a89f00f4203814b023a511e047917700ed50c62e885f2a7cf101c01e811b28614d667c69359215a0fc4a23838d289e423c01893e70012515c08e8ff100e61234053937d28a24e2c08b835311220b3426285e3086e0fbc1ca8411105a42bc8ba945b844e024aa2cc3f10e4e1114262545780620fc403b87bf22ea45cca26937d28ab024c1e5840d081603fc85790a91fe2514e2ef918f80e6463a9bec14702964df29f3d08f0062513c1c69359215a0fc49f38077023a3fc4039848d014e4e2c08b814706a6514404787cd105e0e5421b8891098951461fc840d07de177c85753e78f7e45d49f3544fa6b242b408d908f006201dc3df917522e6046c9f38009026a3fc40a580ff07964e12a26c21b20714f9e1c683f127ce500485785df08220fbc81c807304363fc40a5808ca88f3e349ac90ad07e24274203803d288e423c018938d0f9a4c9c4178077072a047421b8ff1091a4e2c053944b898a045ca24c3531121511e84e9433807a101c7c6811b211e50c60189430a6b350cc84e908f26b200d479683bb286e42aa9acd433213a423c018943721560eec79680ed26b1511606180c701aa510e15480f4a88303b49c8543f80621534a1ed41900ed50ce203803d28664e343e69327211e00c49a6543b8f6a50e68ba938ca86f08044595435807a101c9c6d3e7011e051c0a5938ca86350c403b5433823600f4203820100f650c63df9175011e052ca17c1351fe14b2e20892caa85b0fd4107808aa857177c9aa54298e42230aa03c69f280d509ea0b917ca83b1134a0e5247887a491aa12c40b02ae024aa11c073014e03040c8802aa843030435580c2a83f1ba4167541d880a15c41ce541b80f250669228396a82f1f349938078a82b178ca09c5e10d014fde018821b27ee45f2a08c83d10c1503e226839ea81b4ce434085e307dd4fb632685df0aca4fb2a05c5db108150261ca804d258b10dc96253838bbe10443269382a7cf121c24690a91fe2102c9f3540785561b42a02c0a90869500e01281a4a80310349bc5329a6524d0a9fcc21b27f245f29ffd31f27fb49d43da53fb874249048be53ed8abe4fb29fcc02d27ef1f349fad32727e707e403c53f1892a1a029f7c87f10d215529f6c3f10c264c86393871526724c8434053eb86a222429f4d31f26534ca494553e782ae023a9bdd17526f54f960ee8066a7c71c6c34053e187e24f7e3908612a5031f1c3df87af22ea4a029eed25327b71f34993807aa7b3) (ReplayFast.packedGroup 6 0x324061824b28bd54fe9a5806caa7b340c6e3859b1b9d54ee2e883ff102148e601a9238a96752cc20d5539828e13daa9bd34901fd54d61fe95312a67213c9c2553188fa0ff4420552f811e0004a8c44c7807a0e82260c4c107ae131a9e1c1fb043608f43fe87fb0fea45d49e1949eaa5b0474103807aaa574c9c8ba951f00ed54a606f80d500d1549e01894ccaa4b1fdc2565523857a212c3fc81ee90d7100c226886a90c70e5443184a8a6ef0fd4043429f805a00d49bb808f23b601341a180cd046606bc14f426181e6098406055218f8e1f4c03c951f8002023aa8ec5d503e1546e01b839eaa33145c21e84172a2f263c1ca5515806201daa89c887083554460d8859703a5543e0d181a50b62227230ec5c317bd185630a83d90c3954361d4924d050e163a8e4c6e309be4722a85c4930229542626f91c90cee455a373c02b24e606f414646e58dca1b9c1f75507856e03d2a82c3450e7d540e2ca88a0aa03006c0d454ff843a07ba965c3bb00864b2a3d6c3870f5953f63709266a6170d2498554fb8d1e129438454f98db21cfaa7bc2ef04b11de63bc83590c6e08baa7ac6310eb953ce8f28758a47b042416744d587fa105491e84d4a9e3100420c94bd012153be2ef8618a9db1b8c3ad52b388fa4acaa75c48708260fbaa74c3ff0831539ea5e917ca9cb3e34a71d18d116944463dc9110a9c31fbc4045489a9124e2aa6ec1cf29ba1552a6fc3e90c2d537643487eaa9b70fa425f54d98a564efaa6bc13f0115535624994d382624e2aa68d4cf13024e12a67c02d299b04ac03b54cb87f614949a094c9a5be105a9dfc413277d4e3e3fa93270baa0804420807908f600149c78116a5df1fd499385d50402210403d807901f64bbaa63c6b70b8d504e30e86170dca504aa62c84f082d530e9c2814b27734ee442654c18a3e052ca5fc4012902105aa5ec7d510ad52ce408884ca90321348ba9380a8ef052c04753858a3e105a9bec84d08294b7e3de8856a07340e41d0527f8e4212f28c6c83d10a142be4c08076a15b13f4855c8550831429e016909d916a260403c508f8902210281cc59723193fc60b5823c9e5b45d43fd4e9381e649fa748c52b098520b610d9175233e464c3ebc00b293d17f61c692de80a752cc796909d00860e3441685fd023601c47488e93211e014c1e983d707e60fd485390ad024217547f880a7271600ac08b818705760d4c81c81fb03e2467c442947721560eec92a83b3076a03842c2c5850519014e84794b31e5a4274021838d105a17f408d8071011607d481c87d7297a42b402994812156029c9c283bb259600ac9be90af030e1f343fa918aa97b20b42fe94bb823650b2a40cff1105a52cc79685fd02361f5c81c821b011607d4847909d0086175402990ab07764b2c857822d290232642b6815f081e0ed2029c21b28ee22140299175012552e6295837ea32345d4962509da32242729c6c49302c94646203803d0bfa046c416942d215a4e347f880a7207207ec8c893b1057611ec08b538d8bfa046c416942d215a048485383f3011607d49c690390f9a464407d8012a96720b4a5983f5215a17f408d83f3214e0f5c0908ff12716029c08b82bb028e40e49b4c1fb006a4da410d87af0fa602329cec02f273952de0fd8407232152d62ef8646a967012c2fe811b105a527604e8086a8fb1f54425546183ba075c8a7945f814a0a32a26c2cd0de20fbaa04c1fb28ed4a46017843d2522218c1ca532b8a721a02854c5d503f64caa436c815116117f641685fd07e6429c84794090f9a4a9c43690a9256f11f4948486da89a21b441685fd07ae0f540388e911d264adc7f880a72716045c1a9815928c203cca2f5461905a01c47488e930182098ca2fd34b27360a32a26d4090f9a4a9c41685fd211e0fcc85381311fe250ee2409290a81320b42fe83f3214e423c43687d7256e3fc409883d7014e045c15d92c5213a0f5403880430056061ca26809307960f3494888650f5e07ca962c03d25894ade41685fd07e6429c24087d7256e423a962c407011d21b68478f2d005e00d4a1d886ca22300bca04486d9e5a1f5c01a94608faf052c8888ff08bfb20b484787d70bfa3fc409880a710da429c888938526fa1f343e892a72552517c8548509276a4b140bf545f8bfa3fc49c2937d0f9a4a9c41681312072022c0538493022e0aeca2f83cf2521517e3fa81f526cd4e16053882d02621034203840b215e4274854838d0926463c9c581170bce056c166537da70a44464168131028e054c9c58493215121b63eb882d211e17f47f881312072022c0fa80a7091a045c15d886d28be1f343fa942d26d242b2436c5fd1fe2029c41681310e72123408b835326fa40e404581f5079a1034203840b222242bc84e90a910da51f446587e2a8bf20b4098937d26d517f60a585fd2152120c205949d0f9a1f443ec882f10de484400180090a1e517c26b84690729527681c85fd2152086ca1245fd8bfa429c976c48102964ade21e929110ba21848b991c101fe000c1ca45fd829620b40388e911d26121c81c92b707f2103420390af213a0e341f792ed0bf94ade4169039027e022c0fa8487029601c47488e93293a42741c68043081e0fbc2e785fd088a110ca0a92db215a42bc1109481012615b43e683b511960eec8cd90aa8bfb173c416813f0116)))) (q (q (ReplayFast.packedGroup 6 0x2868278481024212a403d84371f4a052c09095d12b6a05fc84b80a101ce04f406155dba09e086cb0495db1f49584612f81dd0345576e86b840103ea5834ab890e1270a21348ba813d0126022c0a395daac1b413c0fb9096ac1307e482755c5a1ae57d479c904f21e6195432b83ff2c12010c1dd82212b8a43849c2884f10aa213444b91752c1a43a420783b50ada176c312560f84760a6411e560da09e464c00685db2a615716afa8f390776413cafa8f390442010c1ff852508362154426889722ea024c0a3815321d2103c94f95c50769582e09c808aac13435c87990cb07fe00f48278221012221668ba884d116911e642c8478ac0f144c874560580d217040335603916a4fd442751db880200d40e591daac0301e4993884f29d11cae3958680abff123c27a55fd898612fc1f7872b0e32110c95d55fb84be077c0d155f5a09e00d4afa55f98262021aafad0d708024544afa90d6abef556c8a855f58802556e8ba955aabe710048a855f1a2a23cb411d55ef8d024b6c1c894eaabdb0f9c32555eb8416022aa7fc5db29fd4b7e01b92df116957a64269175291d579e01e8f8c910f221c25555e587ce00aa42cc85910a1578e1a9828c829f00e40a7808eabc314945af55df9f4a07f484b55dda842111c06155db87ae4e2c0a59008abb3010c1da55d7880200d420c92dfa5be013a8edc41925be476a9bcc481029604023dac7b522ea4de2aeac221234601eaae9c1f91f49040e15e8127020502360a581810fc61f843ec9175012602341e5800901fd574609692d4ab9f09940d155cd83ae06240d155cb814a03c406255c9a33201eaae3c5690ac21a02ae2c56d0e7618a2ae1c5050839537e1eb94deab830a5c12d55bf848a0cfc40a55bd836256ee29b857aa07300bc427884d10a220bc41c87b920720e5aadcc3ff08354b1e0398497058e4b1a961c407258556562929594a33b17548ce45d98ba21764422555991921d02aa5d54b2ab11c7e2b283f5041e4f2a1e8c5d503fe0af41e888130e3e1ebc081800f2a3956de9c3803d295352a441f4873806e21caadac481024203faad9c12d0a1211f49a255b183f6175420d87f30be554e60178394a94b11f442391750a124d440a9803329494b0e41c9175007a4b0c04784492a7117e61f883e90bf213121d0c037074156be1038078a8c704aca3155ad81c21172ad5c5650c2946ae2ce91aaaafb1494076957cab532184ad3d1c1072556963918614a4ff121c295927ea06700b481953e7808a4f9aad1c9811169568606a84f6ab3f4cb40d4559d805e5102acdc07f04255666a70825aab2f0b3408b5355871a4d528c2c5372309565620f88510f725102ac8c11d2a29561e06c92a4ab030a0c13980f4aafb01443dc8851083d4d1e02f94c898a31a9435186a1268e314425c94c9ab06031a963d2c7022d484656d8acf08ce2b42819c03508020136a64804c98a3561c9a3872b0e4e1c7435286a30d4231447ae90331fae560407391e1806a00b48f0503381ce42fcabe83f3027e4be425f80c72066121c0509149242205348b987e102fe144c8994c51ab0e4d1c39587270e3a42fc35286a30d42565403095911fae04fcabe908906fe0da46285591a1ea5604ac883c922655656393871d0d4243d49a3872b217e1a9434c91bb1fae04a4ac0803100fa1f0c8e080310d060e5cac88aff166a2df4149859b2b2752448fd825aab231494899558f8742463420c558d8a4a26e2ac5c1172866044aac4c525082d561e9a386a50d461a84ac2c0c52b0700940d3558183ea06aaabcc2d9165d4d1e38e86a30e4e1a94abc9346aaff101c9615347a1ea55fc9a3811b01914d1e7eb913308024d1aabfc13f019155ee2008416aaf31cac393871d0d4a1a8cabc90f5217e55ecabe81291fad55f608f92f9206555ee0738f5d2af61ee442887b522ea1edc993802f00ee3f5c89983f31eba00d4200808f26a2105c0a591490a0240cc2438139097d55ee0e38050aaf31cac393871d217e1a64032805f21ea46ec7eb8031025254543e191c1072a2d9c566847109722d7aabbc141019155d6273835b0eb955ce04d837f0a6a55c61f98143011555be03285c1078955b622e88a2aad706241f283eb008200aa693cb3716a60b5c5a24c1585e20bdc1728d789823349cab48c1105ae3052ab4cd2705b60b846944d2f8b0208a43224d279826349c1768d2e9a6755a469f8d2d05ae34caab4d5691a5e0b8c694556985ba0bbc6935567a11a081482240d7996a32e42358cb281a7035c069802aaacb00bc0265563806201e2ab0c40101211f2e01a87cb0121557e1258251018d557639284c0aab7213420c535da2e645d4205935caab315341cb55578c9e53baa1ec0312879555601e94f0aaa7037401555518b0e0ee26ddc6bb0d72192a6dcc03501192f4e36c94f90e122f4643888c6979f2f3c6dc8bd108d62f4a6dcc46f08da37025e7cdb9179e11dc6dd554f8802024a8aac58722a95536285841d87fa1072aa5c98f083155264c78392aa8f081c855554587d20f5c3278612a9231a2ca48554384b21c34aa0c7b1118131f62cc8c7ca493205c45b50ab806249226f0c3e907be376e35d86b90c81376601a804e9baf08f4947926521552f662d586d291472f644518dd708da11a46ed4dd79bb211cc6f048a388ea228c2378dd6a8bf) (q (ReplayFast.packedGroup 6 0xf5c1f486188bf30fc430a85f90c355b762148446a48b01f49228394adb70ffc1fd8f46adb31aec1dc56d7877a01aaa06c3f128195b5609593b4ace70f4cb39503987f600dc81c53f5a7ea5532b69c3fd2da3120c408547588fa176ca3a53438f861ee43df883908064d0c2cb83a0ad9f120c0a68100ad9b092c1268330ad970944126811681b7036c06a80c0ad9300c48c456c7887a42aab61c0a702665b0ab62c0a72d87099406353f1892e4fc284dd41921355b061ca898f931e107ab5fc3fd2a315af61eb96bb87d2186ab5cc51307fa261ab5bc6e90d4a48b4a508732ad6b1fe442b56b383120692b58c3c707695abe01481a2ad5b097c0d556ab87a60f8430d56a98d7a038414656a7851a0624ae756a5865a042419956a38e4653b2a63c6bb298d5a860fe8f98ad3f2124426569d80624fd445a569b825650f2b26c397131e570a73dc0dd1cf54cde3b19336ab6f0b7cb26542f824250ba009c1fb00254dbe200936e90e7100c4395569880e56da60acc152ad15a661fd9384a96f00f4a5b5697805e4c52b4ac2972cd5040e2408102ac6b46a4b1a5387880e4e1a8cec1fb23394f261ab8164884f01149e4438b8716109a85dc3f52175591e14b9646ac770cf4b1d44c7880e131ab15c3412c5556f62cb95bcab831a2cae05551882255428aac41122a92f6634e8bd8aa0f0364a8354fd868253f2452c5971149470e8e18396a9af0fcca6b56938f1a48bab46c0d92499157e2f2855ea3ab1af48ea51eb8d3647aab39c3e10c31588e13281aa97232e3c5ac876f172157769fa8418ab130fc4b115565891a4d529fac98f072d4de606a8164a6e707d42a2861a9dd70dcc11e4edd83f242aa768c72d218117c61cb898f29d1127624e85f089af11f426b4e97844e07ca73dc0d908ae577272dc6a90ad529c6538864085ff0bfc7684e3f80621f76200951885ff39ec17f8e3f0802106442787f503f24dca17fd3f505fe022c76884011cf659a477583f31dba1f5c9c242ff9cf60914121811b027a04c409f8e971cb63b741b493790fba207c0fb82feaa6721349c254a1826a4a629face7b27ea07d49b987af10aa106476853f588023b429b9c245048e528295ec0372ac946561fd83a0a183123409d84c4a177084404450b182a64daa7c6c03d080e3e348ca50a58aca06927cccf9921610ade15b86d093034e144c09612a13700c49f95043806254627fec0312542213c99388cb105e01e4b4683969f33410c9518ffd1f32426c01893f49ffb014c2008525082e42947fe814b00a610049b99042a14b04c402984012b12014c95e90bb07e6410c04581f5109e21343fa9175214a4304a37d46f232542fe20783eea14b21348ba8053257a42ec1f99043091a100485290bf0faf21348ba884f0fea086c3eb9150a14b01c4a1590a4a57b59cc20095330a3e1fd4200904303f6086c20d9499109a002c95e5691882e5a3ea53884ead1b17bc8e8568b816600aab44c02f2b295a1e01a9350ad0b11f425552e582564b92b41c21316155a0610388b2a5770e3c95d5341906e1ef49a0544b87e604fc053848d2896534ab3fc20f0c3559f655a846f16e159ee34e86cca14b494c85247c188321f044275679a64e4a8ab3bc6450c860d6c2f3967589ce1d6aa89d17522a1529625483fd2a25520620594a4a77b1004a409384821f043c9de5673a85a42fab38c21b08021064a78884f001659be3fa949eacdb029c08c53eb8816023a8bcc21b22f24542324c31327d5190e32483e10c8559aeb2391fb292159a61fa808aaccf029c088539b871a011c9cd540f8806503ab32c6dd0e11598e03980711ec34c4c7b056618d0e166cb2fc2a10d8920661f683e3103208b2b2ec8171005596e13281a8acb3230c30956578b7e069a480d23f120159563b684a30e1258fc45e565386a208a2b28c05f0181593e34e861cac9b209c4038254ac971a4412c482990521c1ab24c5bf236d591e3458258ac8b1e3c15888c2ac8712e429a56418d321b32b1fc80704b158f636e9266ac771d94b1cc6d90e8158de1a88646ac6b0084b19d407236e069ab18c21b11c148e6200923927114cde36c833d10061ec492e88c10e821424384496f82ae25ba0f7d19f22e607bc0f583cf266d58be38488711151256e2cc895aac571b843a056278d3e58aa07fd62701fd58b601c803b101d58ae15586d2ac530c9426256278796023ab12c7210425588e3968618a7bb07e49ee5621871a0e3cac3561d91fe23f4015561981c60eac92656078eee230a8d9c2b10f0646caafac69d17b93e369208f8cabb70c741bf40a1a1ae10040508fa5209e576c20c884f109a4c9c8ba821b26dd5716961884c8143435c20080a12b8a57d479c807107e6587424681392c0e051c0a9873921d2009c05580af082620848f2865b09fe4b2c9525607a1ae100405095db209e4dac3e9917524ca213410d823d2c32581c20d561da1ae1004050961d212e587e1059570ac3b435c20090090296576c82783690436586e0498f2d0479586624383f306e60da487a90970e4a14ac0a184c2ab47568c03d5617909e22d2b0ad2890479028605090e0a6e74dcc42640a1a1ae576c8279385109e213499391752c263e94050936aac2704ac03d40a1abb6435c28f9385109e4c9c95387d910ae1f9c0509009028e054cb04d4d521d1) (ReplayFast.packedGroup 6 0xd9c9ca56b5823a5ae403b541da83a20f4bbd5331ad6a105270ec0d908c1386e0ff97da9ab34cc407e4d579c3a386c1464cd99aae33642cc8d5890d7143c435580f896a031254ac66b152917e60189327105e01dc1cb8395023617e2bd3c5e30eb1477e39697a68e57138422e47198e321caa337c66f23bd6016c028052ae8f110c05480c29e1f0994ba34dcf825604747874d039b9e372c2cc8d02820303f4080800f079e07c2c06c11d02523fe2c05d38d022d6026560859715ad4d260a593492b695d1e1cb83950a8a10dcba35807825e491a2fcc545086e17e2c02c5291f31600eb8d80c704a20a32b71c51113154ace018812f2dc61c049595801877e1732bffcb6708ea2acabfec3e909895ebe2ed97aea72342ac018921308024e4298bd31700ed5fee1dd83b2931f263c1cb5315906e1ef498a57f982ee28babfbc72d07e2186abfac671088d5fce39685f8afe3054c96257e3a2ea5f8a9acc06b26b201babf7d4070da21a6c0d357ed869e191abf5c4652afd5fa6099938aaf5f00c4bd757e78496093c0d157e581e24eaabf1d4a1028e4b12bf0d1c110a24a82aadd55b25895f7e0a597daafbb045c0578680adf7230c368869d09895126a50946928925beabc9c24b2f2505c603c9327109e1efc8ba840124264e040b8957aa3ef47dc03b57db857a547400780fca72311cc4c553898802213c4268851264e45d43dc9389270205a49c857d981ce5bca180c6ff06da0c023e0c0310f815f5e39d930d0ed21dac5be573d8cca19bc35c973cafab04bc0919012a07340e445a57d3af2a225cbe8c85529d15f3e44e81a6af9b010c1db57cba7ce11641dc4a2f806a28babe4c6b90c852e0e3b98b82adff5bfca74429f8f6e1f3414f57c78496093419557c5a80e069abe1c26327cd5f063fa81ecaf7f0fec20a57bd909e232cbac541b8a8a506abddc6b70d721e9abdcc20125155ede9cd828caf6b0bbc58257b3878e2d92bd8c3fb20855ebe20697ad844e4a069408078af574fc408c53d980f21f1c3df87af22ea4f629d0c6df2741545ea8b8418af531f3c41e9386a7b35e4404841ef857a048c0f793d8a48b00c425e84c3086e046c92246238d621acc31157a7891a04ec26156f384ca5bca1bbc3770e9e1e9ab7dc1352df55c96b92898aaf4b00c484e57a389660cbaa36c46528d95e8608e817eaf3f0fa421a92daad0b1424b4256ef8e4a5bbabcec3fd0a16262abcdc031236955760a0955caf330d241848890af2f0e440c5802a8a2b14541b98182a347468cad7579587fe5e222ecc0312a95175e2eb85d8af270a941464de19bc24a1abc8c00b29315e3e0548446af1b0af4a7f578b8c6e18fc2e357898ba21892bc3d1af05a55e1613180c8af074a9427f537d87fe4df2a05d40b109d5e063f98414aeff1af435c84f88d930a3499f86c90b8d5df6381812709555d5e24194a6aa6310f428b83872a9a213cbab9530ad1f120cb47577b90a25532bbcc25104960302b1fc34b06f9206eb1f881aaeef0aeca345775828e5282bb9c42922ae0302b7ec6a7088d4c6609e826526325bf2bb8c79d06fd5dbe2268a3caedb002ca8e5703869e1d728e9c47d294d03ae45281b101d6474aaf7c5d503fe5c0aa92c7110e3a57ba419d52510651bc637882d0aed7065401557698b120ee2bb3c82f273949aea6b975103ea49aabb2c18b0a854b262ea92c8aec707dc8c5576183ea535abafc2bd023e3102212c42527413a462438e90aebb16041dc575b840a1c0cbacc5d10be94e5e1028703025a4e5ababc3cf105e4a9cbaac3930bda129aba9c7510de95d461f9813f09895d3e01280c6ae9b0da4ba5c21d2e9307dc11e5747818e00940d457458b2e4fbaa33c13128cd4fbe29b93ef0af15d0eb309741910222bab9fc4e10a6521de43b887f1149532e01794caae7b1cdc3d0573b86d2047cb84847302f942a623e90a8ae730c8c0d3573788de2992b9ac84d2a995cce22380c4a93f467ca4f573185de5a52b97c44714b55cb63fa9498ae5702ac0155729ad2a2df2901d20303a55c9e125824f034d5c961fd83fd20b15c7e105971eae47094412580c4ab83147c83751fba3f65702944d28904755c861de8b64ae3f04f4042571d8496093c336867d0ad6069ab8dc0f1014a030ab8cd4a11edd1eae0ee81d7051908660309420842f085c10c87aaae2f52847af5715888a1a02b89c133022d338611c823519c15c4606a828ca5630814981525581e2029407251c38a9a17540fd9255000a470a92ad4092562527a2c2c3bb24aa16141da570f86a208aab7bc1f72ded5c362978dbeade3176cb78530183ba4c02b85c025034555de1329576ae13047c96a57078416014ab81c6ff0be9460e0fd9182ac531204b81544ba5f204c41f9848d29ae58a4a25570584ca0cb2b81c12109515c0606a80ab0e71582e1f9960aadff54ec42656fd8416573a99fc1d9267d5bee24684c4ad9f07dc08f82bd29fe4cc4b6756f991961ff21e8c11f07a15bde1b4811f057a08f40f787fa9abb0da415e8d5cadeb029c09880c2ade7029c09980c0822b04e42468114acdb124cb3656f1843a1892b77c13b09815bb61a6837aadd704c4b3356e9825a1424ad991f525a955961f99564909321244425469891a51a2b73c24b049e06a2b72d66d02895b8e8cc807cadc3120409284aaadbf))) (q (ReplayFast.packedGroup 6 0x2cf413e827b0452093475e8e8f0802086c3eb8d5d270a393c12e8eb68cfb19f4336824f0496082c0d481a303c215aa61dc369137d2fa613d8271049a092c19583310e460e025dac07117d249cc0198bb500b12fa602c827b04e22f341bd827d071a00745f4820f013a08a461d838d049a092c47588e711de238c16b82371c123a3c01792de98773a6475484010fae22d25f4c071049e0944015827d04e2092c0d481a303ca16d42dd8a46979b0274b8f4bbd97d201fc5724bb783964b7a5dac21b29e12ece126824b172f2cbc59f82e316ad2cf610d9554967301c43f24b33840200b48c44abd909e54ac4264171805a05c24bfc97f157721344464ab9909a4a82557d1752a6525fe8ba9173269125ce13d827f049a0944088938d2d95226e0fe97ae90e700b4aca44b787e250aa12ec1393065016639e8059071a49cc25b8e7104ba140401993510ce745d4426957a80b3399425b825d0ce63814297867f04fe118c7328e710e7a09ec12694691c8e05840a6844d19662bbc4bf80588ce712dc738825d0a02093444d8e6d28d2391c0a6848310e512de3398e05096e39b444dc401049a53449de8e1f028e052cb758e468ce71cf43398e650fcb0e3402192728ce70fec25b8e6d270a215c12682510faa1f7c9a492c51c8e051c2498118896f097413d82710496094429583811d0212dc33980e7301e0302339c7e504ba140412694691c8e19cc72e836d023e226c490813f1c3e06143f193272a2a3982490cc5705c63102339c27d04f609c4339824d04960504bd19802913709f413d82710ce6092c25c84b3300512de138825d0a5619b43688e8104f60e0424387e50e7a19e413f8e0501ea03b44908e5d113623445588ab90ede1da455d8abd096e2ada490c24d04960db45d98bbd179a0b8425c8b9691375f1c04f47e58fca027444d47e58fca3a0413d82710702097439e824b124225ca4c1c13b3065248649087e504f609c41c0824b013636045578e810e7a093c1258251005601545da8aaf0e7a093c128802b080200cc1b68e5d02ea05bc0479175109a092c4468c3b028639b2490c27b04e21f941c0825d0a021cf4125898300b201841c689f3124239940b789f787f6105c8c8884c93071f94740827b04e20e0412e873d049625ce597824b11ce19e4336827b04e21b4429985351672121c3b7876916762cf459b84b7896e53ca3f2c973013a1f924b9c9830fca25cc4fb8e7104f609fc125816502a6327a557c24b13e927de030972292e7260c73887e504ba1cf413d827f049610dc5578e6d13ee391c0b0814d12e6016464f4aaf9666046c0908aaf1c8d2cce738873d04f6093c13f824b04a205940a9948512e600cc0154aaf84f609fc126825102ca04424fbc4b53065260e3f2825d0a5639b439e866d04e219fc13f824b1cc2111c21e8d8713ee016470280f501da2eda02cc05924e51f9612e866d0cfe092c3f28e6d1cc2111c21e8b32913709c413f824b1c0a03d40768aae8fcb093429594691ce209ec13f824b1c8e05840a68ae684bb260c3f2889b0a4a097245ec6912cc9097613d827107021d7c1bd82d51c3e09341258b43166a30f45bf86dd0d2239dc18e8c530bd61c1c45e880704b939de569812b023a39b4c198e4698a739dc1008b0e987b1c941908e6d02562b4a44dc7e51c3e260c126824b187a397462991d11cda147c0958b43166a2b4c148929516fe0ca45879625307256dc44d58398cf219b43af872f0bfe2deab12d1d11cda147c4c187e51c3e04ac5698c3d1cba314c94a8b7f06525b9a94ac24b166a0a441268b431cda19e4336827b04e24a5444d875f0dfa1dbc3b28e7716f62df45c086cf0c9a1d6294ac69123cd47464c187e51c3e30f472e824d049614948e886f702820cba8e8cb7f0e4a1cb47408e77252a232c8e84c538a4a2d3a61ec7e51306093412582d5187a2cfc5978b4f05be0b8c294851f16122d5c74096251cd930f64c18525049a092c5a182d716691f964c186790cda09ec138824d187a0dec72e91bb1cda147c629873726ee04c43f28e46b06f2d0c59a82d7169d34c65648ac705ae2b2a61ed71f130730f44c18d3101355f1e138827f0496094409e955f81ea030294bc2112cd134c6336867f027a111caaf49838136149461e827b04e2050c1f98d31306639dc4c1848709861bdc39283811d025f1c0fa85d5252d260e723873d04f609c4127827f049609447388161029a260c060802b306b015407a5833891a5b2a698c1430e5a0844b664c3d8a4a30f2629c24d0496314c6988d9d05ae362a698c24d04960b741778d7a98a709341258d831b1a0b8c6d54c3d9cba09ec138837b049a092c61e8d831b1a0b8416f8c53306234da61ec24d049630f46bd82ed05d6311cc188d30987b092c16b82db05b234ac61e983180fe026ac17d173020560b606182a9018d504e1f894130e4e1852bdec3ff2f7960ae006953aae27029c1639712a93304b4a4c5829886e5b0ac13c52f0f4960963e287f70a3612b23bac70106da1dd2973d2e700a5608e4178f0eb04304a45edcbdb00f5607e0538144b03b0474801581b8152031ac0cc3df0989605e06380252b9d4d062a29341072d5ef60ff851f0e065ef420a51df87e2477ac0ac7210c29604e0539712b023003c0f9577b8542073aa4cc70309594e56002949886cf) (q (ReplayFast.packedGroup 6 0x41027fcd2a1109e21348ba87d92b6a2fa420087dd269200047fc808f308f029c09898458926051c08955b5a08254aeaa6884d22ea42c620090b0a883100420b884d22ea494c82053fb807a1d2c20991798c8e190410a856d27f542f6200952aa167102c8ba8811001a4d422c2c0430b09424eada8003288140f610081f920813e46000800522f12fa6849805317d23e44018984523693fd6021917a97d3014c2008be91fea10625f4cbe929ae42ca7fac053080240f410787d721792fa6029840100a62fa485e942d026225fc7fa4be980a6147c5f4903caafb072cabe4587841e535a2a1c18b0b0e150ac22c1f9207920c69938830b0870884a78537ba9d24dec426404d87f60132c20c20f0c2d60fe5388228b07b19045388d12aecf4e9cbb387ccb0770dcc7cc5825887a04acc129526b073544c3df54a3881a528a8d5c6332355484e016820124255eb610097ac8e7311741d940ab808a02ac1d980e10e714f3e27093ceb01f1004aa5800129e15fe6104820321115fd6a0380c0a4834904abf4edd887a3b72be3c8392afd5e8e8e586a70cf6111ab9cd73903495cc631b83590eb15cb61499294ae27006c0354c15982a19fc3d556c59be637dcb6256f986ae08c26fbc7691bed5b163b08db29bef1dbc6fb562b8ec21d9c6d55625855a58faafbc4072be14e7e3e191c1273d4dae3e6936aabaf10dc92854cd891a04d425f5485adaa04aca42886700021f24a6655b7892e5c4aacbc1e90209001e003884eaa57142c20b918d270d5296282847d2949214e3fb88532b85542e209864b0c8a1d2c32d53d9840e086c9ec54e3adca542a85fc49300e60e3485f532b891e12441f484130e96193caab86170c821c6c99554d1871a0ef44795315a73a00bc01a9314a98b14d41bf8b4ea7d708449dfc7232aad4e360fd821b27665be4775407d805a01f29b7c1372bd549fe1f8927e8a8306fc2a0858ea69b052c96253378f3216c436752f181b20ea407a946b0b1e01740df802aa5bf0ac434d879b0da14b063b79730a52b0964a7081d2852b0a5412d4c418b6246a243bc6b30a6e21da61cc0a726b601cc60a867f235e4d2c61c80bd01e20a343d58189034e00ac35392ba9873029c8d794212de6111c2159596982b1994bfa467f8cfe19b42234c11982230546208c3705b230e2620c2eb05be3102927c50d16e22df42338b6ca4731d845ab51d1afae2e022a1c5e10a854646b9687cca317121c9df924f104119ce3399192a2a74d5c03644e389c6136c1f7509b87e21c84aab4ff3805a100491c93892ff255ea776c03527d53b7e34e86d08ff307e4b0947df8fbe1fe49784ebd80b23a7275bd4e3232939361ec83d7069e0d2437a4007a64e4d3400392ee9c7b09f41388e3d1c9a15940f24e8fa9d2213c8c487f51cef00148c54e7188264afa726c24f04963932736c0311c9f151484d4e4d841e06a2723c02f2bad38f6127824b041e068a711d5e929d1327ea7494bd274d2f460fc97ae976b100401a95f69657177c1f894ea963323a447282d711d92c0e5a08b3105ae2d221e5c8811011016602c821b07952226427884d264e45d49b74807a9e200048da43cb87962ed402c880703f607e471e4807976a0f2c04d827d04f608a45818213164a201c932885511121d7c20f82d5176a026c581824d1632092c58b82710a3e144c64f8b1b063e23e45948b2b117a2f44b154c9f8ff645d40b9954e9113201c3fe932704fa09ec1148bb5013609c41c08b1b193e2ed402c837302f201ec720480780b22ed404d827d04f608a41e58b03042609fc11e8807193e3bac28f88891dbe260c0ae4c9f80b20dcc1e580591dda314e2008be98fae106a403c05907962ed404d827d04f608a41258b171606084c16a8b252c1e08f45f4861f049a2c6419b875f18a62c8c3c287970f222cac5938b290db21cfcb2388071191314e3af861f00b22ed404d824d163208f419b82d51606092c58b827b04fe05e428f8889158a0594194874b16522cac3488bd297d3195432b85930ebe5a54593878b0efe1e5c5948b2b16461a4499b825887972ed402c8c53193e0f2c04d821b041a2c0a444c23d02e62b92253c11d27b90f2e64f8c53176a016413e827b04e209fc10a88890dee1cb471185291dd61ff493292a710aa2fa471b9385079612ac253811b024210dcb628d5697d3016462982151c463bac3fe9327193e01ec08d820d17d1388e64f88890e5a1c8c37b8c53176a390476f851f0256584c3e293270fee213c25583cb270922267118c9f041a2222711cc9f18a609341258e2300f6046c10683309c47327c02c821518a6093412587c724ca08f41af8e21841a0cb2704c20d2b11361e1fd94c49b03042c0a24c9f80b236041b48bb5193e09ec138837b01362ecc3038b529b032ed402c8e211b02361c74793dd023604744b98e4c9b0f09f413d87e5013608a4b184d81976a388402c8c531c124a2c3df91750802454a64fc059176a314c13e827b013608a49604c53976a016462981f903ee3882629c1f518a622265da8be91112050471b4889976a388c5f4811b04fa09ec138827f0a3e04cc6ab84811111315e1e5886298a707e402c4c3d841a15947f94bb5987a016413e827b176a08a410d8071049e092c8e2820f0346015c03189dd24e530f602c8bb5167209ec138867d06f6) (ReplayFast.packedGroup 6 0x243ec882f22ea0e54049843728963f6424195972da145e603a809aa2b300c4a168f749fe700f4a724ad18062505c9a84aa980a64b9481d8ff3028e052c5544abba68650f2554d4a11fb11c36017941925151b3601e840722f119ee36691a90d32184a29dd4cf02564b42258c401298510b604783a5a2ea2aea0e6c1532945037656d81cd15aa1a1cb3086c51582164c2ca8acd15ae0e94469842d155211bc56883a922b2586406e9796885b0acc0dd806503c90e9656d8acf242211d41d49159155219ecac341cd95b62b649248ac72922164c0e68acf242211d45548acd074a2b042cc8ad707520ef21d2c0d90566019407a41cd959a164c56388d511a6073456b8599158210b429d8e8524fe2aa4060847708de02945698ad1249a12c425783a507dd10b60ce8ac30d4e2b1c34591cb0bd617fc56e82f92c8e1ec4460870d0936111c216927f018107368d58539158a54348e58ad10c0617fc2378ac315ba2aa417c9647078e202402580650fde2b040d78233039949fe03283c6836b06d4015453d8a7a00aa924cadb033e2b0493f86c50d124924567527f95b6164c2cc8acd15ae492446a88d324220ea48f480dd03864e4a924c8d511a602f405b8aa9272611bc566961915a14446a3c91d508b610bc08c508b82825fca62bc43d18ae5462844c3f1090e1c8493f84c3086e4d92842c2652b9941fe1c39474a0ef10040a5955a8e9f1d3c1ab84faa0db0f64a6d506189720c8439a50538d165244a4388a8a0831f643fa97daa0530af48034feb9b160b5c6d54f8789c251e2794c43d2b5212b2742c67b0cd2111a741c0d51d03139c0b04e7f82a6052c8144d878b5e190a696d1d500560ebc071846098a304f494b497fa39a0b34053849728c902ae055906c8fbf1f7c43348158926534ca33815b26de5132055c0ab20a50a7e200897e85370c94c0d4225827a57aa055c29f080234b483b92a1109a45d411292c5011e418400080ab2c3e3e62112c14702966132055c38708020a7c6969077015641fc1f992a1109a08942078487071a0fbc2e7881122ea053c42b87e7109e20bc292813f1d0639fc1ca8397086e1a4c21d944b28aa13147f58c510296047c242854b011e024c0c0817f0cc600ec14d8339102934b6200829f015641fc446884f109a1f648ba93491fd6124ca6981472a5d1f0692893272082361a14fcf87053e444483b429fa0da414c7c380310f820fc414f8f29080249248428d2d2f4a5804b6290608f833a043e09060853f41b47c3905300623a0c73f84012722492414f81f52ff220bc7cc81411e1d3a068368f872a66414c018944f1fd65284a6681470a0227da3e0c225071a02ac83f8487081e0fbca99945520da414c7c38e811d0a100404d87c121125054a2c96c902825a82844d08b20da10047c390530062195c92494e9210a2d949c483bb1e511f06055907f090e41b48298f87044a12dc3e09088aa673e1c8298031086e0e548e08851254241b2628ce811d0a42246289414a6cb046c9285111a0a64e7c7c3812b2a2a414a003c0072541214e4179110815702ac83b906d07fa054c4298f8702562af49c24853815641dc8368505099214c49b28feb07fa11f40988853025a3e6494b90890baa42cca994853815641dc8368505099214c49b28feb0262029c569809d10a64ed421b80c300c23162429d06d0156214c83b536582a6132407b812126ba057c3f0885d15e22fcc0c09685013601fc09e8c9305e63e62998c04307764d92924c0312a964222055c0ab20d9102608e984e8157414c0558feb2a9a213c99395911f0e04fcaa6884f070e120c1fe92492a9a213c9939591285a3e1a055c51307fa612c8308409211610442648225294251a42468135028e0d4c25b905321120594a5f80ab1e520eecbf590851d2f0004aa54409a0da144ca9d8feb08125ad47944409aa763facc25906120da144c2049331071a089405380430056061ca3482bb0bb63a5ab5ad4a1028e52fc836553b890641b428990532a763e1c01896b4aa77414c1c3906d027e50b4844937daa764df2c27d35d0f7e5642c26d4a11fd5612e85e906c809b00dc0265041a0821efab62d2cb21154926a5390889a5b08048444d29826250b217bcd2d1a520bf417b8d849a5334b469f82fb1a5134b617882f505da34b26fbc6dd0e0e49249334d798b364b026a6c1af0466073a6a5c24b054e0a3264bc2f905ce35e2648cc911a96324c2698d549923353464884cb192d353626684cf1a9937ce16c82f305d635fa6dad6c51be637dc6da5849813a4712bf5d351297a553281ec1fd20795b1639d96c4ac571da4b1548bd85c622f2ab2c0732ac94c3e206930e8a8715842a1533785624cdaa44c0a729110a5634b8294a7d70fd49f55455891e51526f0c4131bc1495601f9254a8d71a74b6e53c981aa4f229e7c0e1279d037606e946a9d9b0164766483b880e20ea697c4111a5d57f62f58dd6ab6b0504afe546580e6519292bd3e724ad52361f4948ca76307ec9d854418dd60fba94ec63109e9425e053948918713e560298f95212d42de3a38640955f0fec557935ea147089cab0504190725faa7fcc031289d3e567ca90a30a4a51027cac4011ff23e5481e96c89ff356d45f4840f071a100403892a1109e21343fa91751ff242dc24383f329ae0fbc0fa85cf253a))))) (q (q (q (ReplayFast.packedGroup 6 0x31861548c4305fa530c1bf94d7034246ec633955b069a31c429580f5203e017ca9e85cd1cfe3182633cc4300e202f415485012a1a46eca6b8195306a5a2a621c2fd017a310c05c942d0e6a1e543c98c7118ce310c05c942d0e6a1e4c3c782fd08e2320a630cbed00c22afa621c0b9288654ec17e8c43158a01846164c4385fa02e4a2180b31886021c1ea80b919ea2b32621d40f05fa556c14280b9288631b4621807100c20154630968b032a5062630c071017a00a4a7c4c4398c202140308c4298c302f4038819529f201545644c47988e54bc6394c5d98ba31826e3cad515b6166c5604cf580e2017403094bb0055318e7ca81f71f052b7e5698abf099e2b7a62dd37718b50bf6aad834d18da046cb3382fc913f227c6e342fd817a503ca9d82fd06fe1e743ca8cf501661e6c63194d7023601c4045808507aa027402f805527265ad2631c0bd281e54ec17e837f0f3a1e5467a955b1c9a0aa40d080bd18da503ca9d82fd06fe1e743ca8cf500e21e6caad8285032a066c631941529f1393605e811b00e20fcc262958107ca021c02a94da99eb046c7b08c691c9a191c67a93e103420fc430c4e4d87a6606217ec11b2ab60d34a9d940f18da02f41bf966705fa3d84260906d269e1c843c9864719eb084c67a8e4d03fe047c7fd937502523d7a7fdc1291ee1393655481fb26ea3fec08e8f9699eb33d47ca42fd98da556c1a6811b2cce503c05e807122be1304726838d2886010cb45968500c20bf4a16949d025a3e5217ec11b098217ac0ca808b16e256a499785251a860bf46e15685823652ee0ca8084a93b3e5408f90229c9b046c8af8c6d2ab60d34142940f293a3934a5d96849c9b01c4059834d050a02f4125808b010a0f541eb8b711c9a015470e968b086a09ac0c58680ad0b046c05e84c100e2599c0ca94f900aa01740438b5f16e256a4292932ea9f309ac059824b2d165e5c1f283e72c425042a4ec11b00e252741ea809d0092536c042549d823652728afc071023602f4a7c91bb29ae54340ca968b00aa457aa7cc11b06fe1e4c3c78c6d2ab60d34b3394f92d0a017c04e5685aab60d34636811b2cce0dfc3c7879329f201c4059968501160f54b5a939300aa0272b5acc6300c20272b42c37f0f261e3c636955b069a046cb3381a1203e318aa7cc11b055201c4043808507aa06840cd819529f2318ea9e85cd18c556a65548be91f2a014cacbc51318a52dd62828c5296e30f4c1eb84fa95df2dc45ba8af909962bba5bac4cd099e2dd2aadc2a906f554ee1a5822883df07f40f755338a1a2b4a4a8c95112c154be1738c1a92af011c208976892a325442388956a98731b405980b9298554361ea83e5097d33d6c068cf4a9f35054b4554db832a5a2aa67c40d0ba25eb2a61c9652ccd31a61ec97fc988b306462282e718d152aea558b4705ca2c52a55c2fd05d22c1aa43d2eb00a52dc65c08b7109a62bc2a3ad7cd076610441c1544dac8a1e6c260541983ce305aa0bc5650b994c76a0b931d1f29505e38086ff21c142d6bcf864698c7318c7fb8121216931f615e81fd1825318e096811f204130266318c4305ce305a5f8d39b0b1928562c485df0822503c32349d1990631f46044965869a463227cc4f917e22fa2411c82313a22854172896498bb300c2cc8c5ca82b017407a5411886a1bd4340540f8d720d3cbc9538981665e5cb45838d0b1d2e162cc8b84a31b04440ae4dcb80ba0eb4024489f913e372a80fc06122bd343e8c68a9699eb047c7b74c9183fe3e22606c7611a1d2ffe6488bff181a0b9c5fc4c9189f2407c64882fd05ca33d29bbcc030b36318295bc9610b3624fa93fcc7f0b2e302a088d80b022131ee63d8c4905ce30728c6c59b1355456625284a314ad31b6154834906f531ae23388fa97ef0d241664bf197e22fdc63584d318e92fde26784cd18d92fc65f98bf109962fda81fc46511f506e60dc8203041241ea0dccf7f040a3f3a0dac1b9036940ee36e834129f2231c0fd9486a06f06dcb7c4fd98dc2497410e95049eeb4adca08940e9e2f22d472fd18d2afd2aa655490349cbb00b49c44aa9a2b240ec39e903f1cbe397402984010a4a4a84427884d264e45d48dd8f75155226e4ac895151e2e10dc7ec811b091a52849b880a729125c6c0a380f3258a0a349cd9036a2b34564029524982a6142423e94aaa2f318dc1155159a06a10049c2903f109e213499387d90fea45d4a9393491eea3f6409895f9010a4ddc1eb81f51f2a534ca33814705765db4047503fa2f240ec04e903524923dd40299415206e49fc1dd888d053e40fc4278fd90fba10f4417813122b20e4c2a68f94a4ff0274a0a903700860e349248f7500a645e481d927f00da0a7c7ec8131284550569248f7500a645e481d9699007a0a7c42697eb1fb245d45f48131014e6114962527f813a010c8bc903b00a640d493f84490766103c5f493658fba4d0e00097eaa5a3219c3f3817ea4ff039c029840122f240ec28f903508f310f423c9384a493014c81a803122f21f7481d5179a06a014c8bc8f75249249fc81b838d081e4a84427884d119620bc8ba813f25a250b47ca52d187e601c424383ef0b9e10049358815086e3f641ca814b2a3d49fe24392a1109a45d49a692c51fb2051c09f938aa49345e47ba8be902a6014c200838725425fac427884d0002) (ReplayFast.packedGroup 6 0x30046808cff0f221cdc67d84bb08e233e2614c2d5184f09ec610c27106f52ece16a827b04e20dec126824b19d60b8c67749b382223b4c1e686531d9604443298de30cda09f413d8271043a08ac6688ce50c06338c2ca86d319cd0f36088827d04f609c432b80591da6399c76b822b043a3344106837d1766014a088c3cd136638f40884bb386d6337a467d183119e4542088c9b3022209c413e81e52e3927663b78f989367016473383cd167226cc02c8eb3043619f401e95f693672ce4127824b1d9a0164759821b007a101c8be95f10fa6071c93281a325625c1a1e6c8351846086c02c83cd1d6600f420392532be21f3433e93270fea3b349ca95ae879b20d408883cd1846016413e827b04523b2c10d824d0fca01cc4d989d91caa0af4029820d1d9a30842a68e9c879b20d41e68e31176a37ea1e6c835022201641e68bb31d95308e02c8e309843460c442888f22ea467c3e48f912b5d2ece10d91a4906b0164733467d849e092c0e391ff03450f3602c8e12822301640888e130ca23b5c733864d0cfa093c125821b006a0f3404895f10fa6071c932823d06d65c1c0d143cd9cce086c0888e130ca23b5c326867d1d9a0f3441a8c210fa63b145d98db898434e7474e4bb3828e093408a814b1ca90f361e6824d049613f493285f5276608f437b86ff1d8a0d7c0298143065d19f6766867d1cce38c476b8e1325161f1c932821b1dd519f633e8e411c3e37ec01a95f322ea2134949467d8cfa05c47024b47807a2d1a33ed79b0cf92d1e200821b22a24f643e680052cdd19f67058401005a4f62088c64d1d9a194408881e12e4e1514965867d04362d1c7188eb31d3a00c420393d8968f2d1c714979b1d312d1e8be88cf230519f670f8e651cce5a747304111849e092c0f081a30cf219b413e827b04e209fc12682510cfa1cc41be8229168e01fc02c81111cce014c72a821b1ab92d1e138827b06fa01647338ed71766014a59dcb3b05ae2d1a5d9c36b1765307e278835b01c21d6c33b8462983b0d0c066880c89d313a46894c1b96fa2dfc3b08b80970b2e145c34c1983f608047bb4ac1958a2b04561493f83321aa41259393127e240460bc6f52575304e2499812981331a4ac44c0783ce2b22602c34b0701300e273853097ff60747cf4bf9869e1d6a50ac34f0f060e024e8c6ed232d25867e882072291256e2ea938c92a31e7432d494d82962af249fc3ed2bc924061f583e5005522de0eb96b2913f4bdc035405b84ca016a2c6c51f226d133e1ed83ed0c350eae1ea83e70c350e9eb558b712d7613ea1c1c79d0701016e154805b05020dea19fc471121d0b0619f82c085fb133c1a3963885d30ba4b3240f5891e13ea02dc0f50b26589c07a8c43017202cc17e805b07060f6c1ea83a727260eaa1d3c2fd016602e407a805b0b1a0e9c6e58c5a8b1b0aa463682fd016602e407a858d00b654ec0d09415180630246168c1704662aa202dc593238e016c0328191075b25344a7802a870703d462180b905fa0e0c1d5cc5b24e2371a1d3c3a724fe31e21d3c3a7180a165460343a78b32166c63b4383a986310c05c858d017a0e0cbb884c101ea164c05982fd2ab60d34142940f18da06841d383ad113e22dc02e8049075613e46388bff0b32312c64082e7183d22de0cc80bd29f1227e4b0895b127d14e61ee95ec875b1aa412591e90a724f5c1c683ad075218ac9c983eb28210e9e35481a10b1a03d42c980b905fa31748f693d72aae0dfa1c1c58d01ea164c05c82fd13a20e0c35481a10a724f5ca77856a87070bf405c80f5074e54f44e8858d01ea164c059955b050a54eca078c6d017a0aa4a0a8382874f4adc480438384d60aa412594f92f2e00a42a0838325e20e9c85a458d817a0bf405c80f5116e208ca9d86a50b1a28542c98191238e016c032889f12a24e2250ad53b05fa02e407a86a510461634a9e901f15b116362c9819f13a247a429c858d142a47b2411c79306fd03d615480f50d4a208c3c786d0904703d445b8c4301720bf4411809b017a2b4c2388ace916f1e541bf482385fa02e407a837f0f26320a07ac2a91046310c05c82fd2ab60a14a078c6d017a065407a88b724de53e245bc05500ba2b32411d4c3188602e417e953b281e31b44118545116e30a45fc8c192ee218546098c210bde40f47c14c19817a311461484c1188e304c24f8f7d18fa3f82609cc4f03ce30925fccc6d2a760bf462180b9281e208c45b81f7104602f463682fd188602e4a07953b116e31145fc8c7108e2306cbb88c20981f017c07a48b78a8a02f45548c1d1866309460c8c271826303c61186dd0ec23e647ec88b722da30d2619caa918921854619837e98932aa40fd8f949867194c6394ac184662b0260ecaa90a8a0aa434f8bf903f63e5430a87990da12fe6610879906fd208e62180b905fa54eca078c6d10462aa45fc869f183a4cdc63d8c2097f32aa405e8bf9183b312461981e718392fe60cf8bf918f707ec7ca856518e707e47c94bf9984a30646138c13181e308c5fc868f0ec23f64453965e904702e417e8c6d18f6066405e8c6d05fa02e4411955b050a503c15480f529f201746044c71989a32141738c22986b4bcc60d4c29985230d41738c0e988702e46214c67854206bc0e94c6185423532621cc43017a0dfc633944d18c1319e3c997710981)) (q (ReplayFast.packedGroup 6 0x30725cac68b04b2200c12186af172a329c6b081af18392e5634582591006090c35786bf173e06c460e84771abd248e318861f176224945ca8bc912462ebc5e28bab035e166462e8bc314161db432f94912e8215e262ec62d09c613be040809a85472e6c182834f0f0e3c44277829705462ec2277cb9b060a0d3c3c384ef247e328449285350a6631743a88656994311bc29a853309be1d445048c5d0cad282e23b8cc3178913be5cd8305063a0c7c505834f0f0e3c442778ca11b221704106865a99430b5467886d708ee2ec45e4868b2ca9282e5058477124513be37586ed0cea1abc5cd831f060a0b541a787871e2213bc78a8d991af632945e18ca104861a2c0d681c104b2357c60e88029e2b1bac376867508ee2f145e48ca10eda0704055821b175d13be36b86bf17360c7c18e830505aa0d3c3c38f11173e13bc6618cf188ee2e52661c47717562ec45e485990d161db4251962f0d8913be37586ed0d5e2e6c18f830505aa0d3c3c38f111af633c45068bc31b3a090c0d8964b08de200c6ca8c1d1abe18dcb81865709de18241f74b9b8f0e0dfa5cccb9908d62e6a5fdc1b103662fea651c027018131be661816918dd328631894f50b220e342078bb987de182432b4b9f9952329423b8b9e90ff06c435988a5110656fc06680d11772229443f88050d2a096a5cec8a510fe201478a8b9d194611dc6504f158d2a09641708bf317ea11dc5c94f11854a0c5c1be4f0789be2fe2776c5b307793b5e92596ec9da719040e086469d6715042c7839100553a7609982609d33177c32686409cff110c22293068a2b039c28a4e778ca6605232ec6530e1e184a2adc20704364f642ea8005000207b48b891508aaf155c32e855a9ccf086c8264987930e3c32732c031273e56ba700c20d0c29373e01895ae98131cb460449878236373c0948f071c023c2478984010062399c732955d1e2a14a44c34e6580623c4c2008501130f261c7824e01880201d404b872d1e1238047328e67886e5632732c3f1098a121c0af8f111c07054c5764e019c06380473283c69813562466f8c089ccb0994672820d0aca06ac2e094129cb317e4b0b4e4d84ca5d3c6f14de99bce37a43b78da69c6f2dfc5be876f169d37c62858987930e56ba1d8c6bd0d760ec26f7c1f50bf136b66f78df10ede36b2714c27704e605922fdc5fb0c160fba70fcd5d0c31382e02f80c49c0b00bcaee4dfb9aba08341d54de3841a596a6e5c3d50449371e1f38391071e0f742b385a1216e1a026dcc6a3088d35ce387871b2575357638b87292575355e140827303c934b6018872d2b12184c0fa941a89d713acad64d25836618844504d21869a0592688c1af046e073a216c4010859340620087dd270a00049dc4cff8926044a67cc2072862221444791750f92464c00095ae99ef4c9cb094cf5826a1234a50948902c933be26c82150e76191a676c043077601b2675c0a7292d214e4278851014e04c4429485990b24b12672c0a919c9339e22983b899cb05041328443018d31d63b4877318e9037640288a901b9338ea94816499bf0fa4a2c947099b714ac8444cd380e234b2668c21b238532660238589076920ce381939d087a20ca643c1fd231132162ea81ff1a21320e0fc8e7727e5320601881250902218a63ec7170d0131ee2ef852f0a6a31de209864f257d0cee121833b23023122117c3590dc653b4117873316561cc2639c77729d931c615886ce98db0ac43cd8ede98d30d3c6894c5d87e22cacbd384e298b70994a644c4b86ae5c42624c69129ed311e34e82b6988b0c9c8f849438212250a071c0e32aa5034e069805a98871a54acc81d2986b07dca7f4c33818603141328144985b12d42234c298966111a600c27d04f609c413f8d57024238da5fec12b023a39625d9c5d1081a212a4d9ce3116723aca408d1771dd919f613e827103ca5f9a088c1110cfa07e441a467d8cfa3b3408881fb106919f602c81111cce38c40fb8c5100a519e602c8eb2879b0f34bac44d78a12135a268c221081a57c2118c7610ec635ca088c0591cce04447698231038e088420695f10476000401a803d0ffa384c7599327167201e4718436f87fe1744311917504424c3c8c98093047a583c36c833d30561344b169558846320d41b7811104fa09ec02c8ed31766384c4d98ec50cfa08c433c8e9c8cfb19f432a4679ae4e044476982210cf209ec2a285b11022194c30185ff0eb23b5c6908d250ec2348a408c40d070e093476685d12862221444788110f9211ec2408e5528ce549c7184bb383963b2cb9385450aca3b34a18888522ea4e9a4d9cbb3136638c25d9c24d28d23954769827d04f609fc1258251027e46ec060806104620574110814b193126ce74e824d28d239541258251006242ac03c84370f8a031c954814100a6052cb9d43cd89fa5f421b7c83500b22ecc1b4805306de0d7c08889b30caa164c76983cd0ebe09341258bfd065e1c943c8878b1d8a146c676966b1a152ff608d813d2baa38c25d9c111136619541e68bb317fa16f43cc8cf697fb164c029875f049630043af827f049a092c128879d1852334c676831d17fa05b44b28c86985309fc12682512d2a336c685831d181605b44b28c8c980333acb4a8cfe97670f345d98c010f321e2c6804c01879a26cc5d982d50cf219b4126824b1852) (q (ReplayFast.packedGroup 6 0xe3423b846b1256561c52a433f867e58725fdc46912692f8e2338475125903fe007800b22e645d407f4be181e2109a15fc277057d2f5602197fa9793089caa7492192420b5c1778c4e978f05047264bc580e6123425b4bc3804e044c188811884a30944ac54bc1a8724b525dfc4bd017e130a5dcc0c92f1e03025d8c5651f4615147de8bb11f8e10f41c991c110a222325d8c4012542213c426882f22ea0e5c0009477011e5dd47b64bafa3d6543a5d6d35f297a53a25d5d5c52af503fe0a580fe84a3094405795c6973f3b4c8f48640973b1aec35b8d0297371e3c6384b998922571a5cac21b20a122e67d48f3d1172433a5add7ff16b52946140858f14e1282e0fc870c8a7b0e4429e49258086070c2c748c1881611f49d844d1840e13441108001234522f637186990eee1cc243fc4bb2789210e15688f88e571d8436c94fa8e13166c63046db86361e4c152963e8af70d2c95a45478dd21cda277c69b0ad513564f6876f13d1112e980802526b50aa60ee806f2e260aa40d1443980e600fcb95438bab4e210a19cc42b088d0bb606a835b09ce058455294690a610ba606c80d509fd0ace157834b18960a3406c84fe84771a4412c94e11a99085e070872a814728246e98da3053a0bb415982e91b12028c10b8dd5065212e45ca966a842f028c1748d891ba64b046d140a39ba60ba46c4868b05660bb45048da3053a13541948dd50ede028c2778dc91ba2479c19c40a39b460ca46ea876f0622364c36e83370d16090c08d81f50a020a743578d050af6200c40287b1102e2094460963d06ea22f43838481033a37242a387b30872028c254886510ba49941c5844b042e08ea2bdcda30d160a7412c44d59ba60ba46c4868b05660bb450485011b460a746e8857b1baa1dbc7cc8aa910fe3414492849b096a14ac6db8be900a609643d888c10e12119c36d84d4924b294c5288b6b00fe027c0a28057014e453a43fcdd309de166411b8dc91b9a46ac6b7457b89722e62174c2b3124a374a159c2ed1412374c6d18a0b1baa0acc6c4876f05d215ec0d08dc88af759840cd8d0485d31dbc3428c65115221c40b58cbd0af62f5405e8db7094a53ec17486d71b260c2ca19457b82d615ec65e42b39ba6368c5058dd50ede0bb414e966b1ba60bb45058dd51ba2368c3b78685053a2e6c65e82b31b9209644028825067206746824339853a16646e691ab1ade08dc19c42b384a6374c6d18a0909de34141598bd50af711d4237887f1b6d0ace159857b16d52e6e632816b1b45282e6e88a090f22282c6db84b30a69282e6e98da3141231943c88a0b02d632f2505c4672e7e36f2176ca091b46374c16a8a0b1baa2e6c63282db05da364c6c486e90d4a37443c891fc9737374c6d18a091416375416a84b91ba22e663c8920c972b1d7c39a86071ba1282e17a82ef18ca3624492c0b9124a2f52504cdd31b8a28242388db69413374c6d18dc508ee2f540bc80bb18c9249605f84751b6d248e06d933e90ff4f3c6de486d8622250a424c2ad06f91bae156837a86730ce41ba44ef9b12374c2cd8687054235e46ea88490dd613ba424cdd31b1235e46ea859b0d0e0a8416a84ef84b25a54404875f0fde37442778d111b9a35bc31988491a92181c32b48499ba6166c6c48dd11af213bc6e682a10d0e096440487ef1a2235bc31981c10472075402580ed17aa560411546eb9af237542cd82a105da0b5c1758c651b2635243248d6f1a221fc445896610ebe1dcc6e28dd109724832316c2a5062e0dea2bdc0d5181d13ce34d933689df0a6429b81b10d2a0964401880910fa21e43f788a50af615540e78d110ba2101411c917f109217d2276c487098513a69f383b88423007c060416da302592a066c34f0f0e461c5cd831d1e22026c03882110102195c066886d09b631a2066c7871736026c108834f1e220c7406684ed0102196c32b86370c62187c038838105620ab41478277230e0b5427785b309d202742c9804b09e621fc375816d0c5a333243fc47708d62e640b68ba489e713cc491892510fe341c5d6846f1a1524966f28be108de3772491ccc1173a322a316cc8d173a333a279cc6f17c513a631684e923ca4d5498244ef8f0e195c038834f07020ab48c384ef09d2479400e806d013913be3c3834f07020ac48c38bce89db2e6c18e83050f0e0d3c1c0827724b613cc8c68d21004e13b427791e490db328c8f246eb98fe302c63c8bfb187e198634a929489e70d3c3c3918717360c747888759194613ca066c661019a0d3c3c3838104ee461c5cd83050dd605941a78787019a19848c38b9b060a139c3a884f3141a11dc49246eb8eb6139c27886eb178611ac5e046eb88de11dc6ca4661869e1e1c06683810562461c5cd8305178e19843ad84e709e2366c2368d968cc32e6c1a78787019a0e041588305142609dc279875102c913ce37586ed069e1e1c1c0925b2e0613cc5dc40cd97360c7418280cd0cc221b46548169189921b615888f88cc31e1c5cd8305069e461c0668bc70daa2efa151c2b11dbd03361a78787230e0a8c3ac86312e621d6c5cd831f063a0c1416a8f1107020a3c1568923019a3c1c91f8c5d08de2822066c6af172a33a464e8c371afe356c6be8d7b019a1a140d783430b32282c3b6866110da1b125cac68b04861abc12c8803172a33cc6448cdd0366) (ReplayFast.packedGroup 6 0xf9c1ea867b1add36462cb89aa9adf23ac4e4c9c9152d30de15a8c4e93931b0410c48eb8b260864014811111d630dc6db83ab0352478c35289c91ade36442ca8769151635fe35c86e3257535be5188595144d27264758db7186e164c1d591e3139200a40d4856d0636368c6bf8d6e9b6f30dc475856d0b260864303820d1b221654544876f0cb2368c5134d91986e23ac2c98d911abe365c4874c49852231226d1d625241214e24e4c9cf0b2a27226cdc3e707ba366642182ad180a192a6c8d649186f23ac2c9838d186e165c1de8a40986f164c1c683bd133923ae2c988eb0cb124fe03080c491d715a4301856d11d6358461f85ff04320e441c7893f0a72476461b8bb71b121664650c1e7142530deb5782a511f1127e24f8958927f23ac30196af1ac217fc10c8637186e0a94b1f8303127d30de5db8599153e30dc551493f804600740138ca1127d23ae2ff821923d623ac6cc85931b2e210c50548eb8ad236448f585ff0c0615b41c8838f1b3614e48ec88df11c6079c4754d9b843218dc48b89130ec2243a6ccc5930432364c6cbc38d00c60f026cac913121e1dbc4774d939496293c3b08a529b23164c32c4571871a3a6c2b88eac9b1313544ed4d7f83ee35f61c690510ae241125dbcbb7135d35be1c6908d0ae242626b0c0292a1d357e52085951495356e54b8a8d191316644d54c7f844e43c2627c3e707aa487c367869b0c252eae5d58a90987f273c4e58599132530de3b28a30976f266c3b789ac97572a3c3b78a2894172874525876f149d1486290852921a1247654c8a970ede28b245cca7515321db454b48378dc620c654d8769152d1ef654d8765153113f62db8a468433322410c8fa909fa0e344188f9902521ef2418c21909fa32241c68c3f0f7b22e486d42198f7a13f410c8c890156027c0fc88de8f930f549e347bd8f7a20c410c8c8907ce0f547eb93c709fa32243de82190052027c47985c10b6606923dec4fd19121ef47818fd5189e40e47e147bd81561ef43e48bab0cb613f408880311062313c10c8e6d075630dc6ae8bb71db11f263de811109fa02ac418821907ce0f547ac8ee9141645323dec83104320f9c1ea87bd1dce3ba48a68e1f17551ef627e80ab0062313c10c83e707aa247430b86190a8a0e5c41b87c90f7a558c97e96a11c32385c6ae491d89fa02ac4188c4f27fe3d72418cc4f09fa32244188fa91e0600bc9a080ab03f60864014965b123920c605582071061313e644838d1f6e433c63f8d5b189e02aa6adc38d09fa433c6448fb71e923b0475f821907ce0f540558a0b9756357430d8545141531fe055838d1d8232247db8ebf175620c41038c7f223120c664484fd0432027c46f44fd871a20c46448fb7175602ac86780311d823afc27e91191c9e37ea27ec38d106232247db80ab219e00c4ad787c709fa356ca0491169ab70e34418821919123edc5d5802903c2573a6a4c4070ab5341e22494509a0b1f643fa8e1a98770af40804babad422476055821918763e62418c0ab175620c410c802703f2270c46f90ab00c210dc48e80c508ea501c4e74bab87ca0f7486d83fb0a4a105c42691752ad24b149a690ed028e40345d594a10a6930ee1bf8c3a99e70ab46024cf1949633762358a3c998724a423b8a4a97870e3c1c6890f08ee11ac468958711f520c6644883119e23dca418cc8910623f0c2928c891f865dd44fb483199123f2c28d83e507ba55a47e88fc30a6a2eaa10cc83119122f0c7e5851b19ba10f41c68fb7198600a41c7801d004e3f0c29a8cf12996587452b8a3f1ee63c0c223813304312f0e6618141191220c45e18f73071a3edc678d0771f852f0e6618391071e32244188e431c821c641f283d5098614041c68fb71786051c4fb8fc299d30f541c8838f0e324302418ccdd198607d41f283d507220e3c1c68ce91d7e3b0488184011062442c38c898b0a024912418c38d19d2440c0fa8cdd1062558a674c1f519ba558c3df91750062330ca2792c5028e2f0c84e901c97870f945e14c3f99123ea47588eaf07aa04ac08e8ce921ca403495d8c3f088a430266eccc319ba43dc6788c891f523ac475783e507aa008c1ee812b023a33a4872900d1cfe30fc8604cf199123ea41c690cf03ea568c86d4ce999123ea41f383d507ba046c08e92c7201933766618cdd041a43d266ec0ab19123ea41c690cf080a156a667c03d15a11f2e01687ca999b1a940d34cc381563e64644836906fe026c4774cc187aa0224aed8086997b08e452385bb135532a64f982e31409322664480aa85cf0b9c16c82dd13a50b9e4df82e71469329e65389bf05be27ca653c2d905ae26da652c0b911cd32861f383dd191b1aec14282890d7249f2644cc8d1912196c32b861f1942372c7cc4ca185aa0da41bf8a1d240e17042d385bd144e266c5148a31193b5d0c4524c8d98a20dfc7cc836911de50b403f81f7137d32265238c89121602740318061135624cc646807f139a08e41198a2d242a2792646c3d5004e022c4af816902ea26145168305057e2592644cf9906fe0da451647c18f82545263fc5651bf531e60fc97a498df15949e54c658b6623ca630c38d077e23ca62ec38d0779313e88b96812231313651a8a0305ae285a625ca3d2c4224a261fc391071e3abc7588718986f38646fd8f5c981f295c52e8c0b871e)))) (q (q (ReplayFast.packedGroup 6 0x501c4348dbd0aae2a226dec2190ede0b744e49361142536de7318e611bf536562d985b1141530de1b9821895172a2c553876b14f92a2e3b88765150113f627e891c936b1dc43b98a9e9363372c54f877314f920c601380c48f9346b406241c18db608640e08ea71d4a41346ae836b21290706044821903821f2412586a5106226c495d86e30dd226d411c903505b2284c3b48a18936b26d44e78607152d26d63b489b513a926c6731836b1d1920c6125835f038e0f741928d5d0d760a1414486b91cc63a6411c822b26211f2604481c7056915762338a60856b00a42b281a681131f2404481c18d321adc1f383d507220e3c01183dd004e230ca03922f04e24c84b994089856a1f2404481c10db617ac10c83e707aa0e441c7838d0aba20c43bc915d06b2185c2e394ed0c92066c4d8877314ea137c5328467132a296a4d8ca87151e284c500853705220b5c34a8a8a906308640e082b50aba20c44d889ad0b82292a4d8c76913621704529483187ce0f5430b89b5152d157615a87c9043217fc41887c903820e3c35c86e31d7a157215ac2b50382266c5168c298b8228725cac607145926563518c288f930ad40e082190f9226524e4caa30eca2a7a4cac2b5038208645db89ab0b7a2672044c1c1011226544d5864d117d26d63b78769154e181c54d49a98432372c3b787652aea2a8a4a0c219146a28c43b0876d147255d4512491b923a170450548bf844e2e52252c21b209102260e081e107aa1294107809d011112960f088bf094923ae1b68373206922fe0f085c1013223ca3e4c56507ce0f5430985c10b7e282a385c0991b290ad60e0821907ce0f941ea838f056a0ab438587c906fa0a1413d834f06921bd42ae86130b8216fc6c947c983820ad4385820d07ce0f5430c85b507551c2e15a82ad038200a4385837d06360c7c3e485ff03511f261f387c88e170a1413d85539aba0dfa252c09912150ad601482b51356181c2ff81a4856b070410c89af1356193415a89ad0ec21db44d889a5069e1d7426f89a111f20abc237891a856b07044d5864d135e1b6c2f583e707aa16942d882b11352186c4d385370d1a154c43c88bf056a0df4b1f91b3139226544d8862120a10ad615882d5063a0c144a089990dba1c2c2528edf133d070647581c1136a30dc1af82b4986f086448e8c37135526d60e088eb0db641347528ea70432357484a836b056b26ac1568a2c83831b6c8268ea51d4e08644da81c11aba181c84a8db706d626fa0e0c9b503820eac15a8c7fa3d6358215ac2190db6413447582b507560e441c78bb7054e0dcc51889f3137e1d843b682f91472289484a832d154a476426f86a718fd265e2338a1e856b0dcc51a41c1936a23ac14781c10db641342f582190c06265c15a82a7175636f454f8a351512280c345836b0a6e2a2a6dec8eb136a180c4cb82b5043236f46e58a310eda28926e5c76f0ee229e26dec219136a23ac3018997056a0a9c36d904d1b7a0e441c7836b0e0228c44f990df0ec20bec1718a391296281425a86ad23b136f636d820d2129368e31b8658932f23ac14781c10db641342f5821913522edc4cd89af134e22741b585370d1a265c545c55310f61ec412c49b591d6086415882ad135a26d44d7876113622a2c06688da951723ac15682a52d5d26d63038db7132523ae0e086db209a3a94753821911d6357484a836b1516181c6db8993137e272c6d19625241243c44da862113a936de36d8ea51d4e357484a81f720992a2e10c86db209a3a947538d5d212a0dac5458a2c98ff287c627c46714412a2e36d909507ca009c1be834d069204648148a1091d71b6c826821907ce0f544758c4f0c32184c48e8381033a2722475c6db21aa23ac1af838d21920fec826803d1cce4544796823e91d723ac32c8a8b0c6e1b6c826838d219243541fd8219007a399caf88d8903ea47ac1d54a8b8db623ac32c90d50382086429c81b7042a0e3486483fb209a3a9475383e707ca0e3c01e95612be21f4c0fa9265075608fcae3836b0dea4254162822893930d2c10d899491d7070436d904d04320dcc4cd88f9180a14e463f899483830e441c692250b1e07044ca8e670db7164c47589c91b6e36f430385ff0db60e44014838d151e48940d246db939236f42ff8607022223ac2c983e707aa0e44014802307ba2a2c2cd86db0d721b8c9908d5d23e206a26e4c6310b151b6e2ff8607022208646e587691b92374436d85390cb11b6e01486db035137461c8838d0d76163c6ae8dcd84ea46f26e5c391071a2a4c91289b09b930e441c68a29244a266a545c5ff022208641c8838d15061aec2c5858f0c62357413a828115160df43b48a269b7b0e342c9839111d627246db8dbd1b92162c3188219077a364a6e4c38d151e166c5418eed148536f66db89c911d6164c10c8dbd151e2eac54889a90ec20ab447c8a929b7b0e441c6858b07220e349128631135a26bc3b089b09b6f164c1c8838d1b6e163c13a88c49b6f164c4e480291b6e181c2ff91e3034936de2c988eb04322a446db8a930eca46e45144db791d62a444e4859307ce0f546db8a2909e6186c06689069b6f08641c7838d0ee229bc8d6967b126229642348a631adf137c22d4a5187ce0e441ee838d14a127262c988eb07220e34546858f04ea313c4e44c8999122a5a475c8eb0b26) (q (ReplayFast.packedGroup 6 0x13bc10c8089106e4c7401496492e71222e01485b10b7e5ce241bc1c1145916e610c8029186e28742e181a689ab16e426a472f926e291a33dc38f071a35ba2dcc21901120dcc55044d584a6022410c80290b72135439a8327065219ec0d486a1246220dc397467b89aa094c0448735065200a419381a289ab16e412981c1011208644da891d153e02841ac84d503ea00a41b688eb06460c4410597391406285c2a29647066e17dc401888b102e1fdc1b990491eee12acb70933289ab2a7c14e891d07220e340cd819d2442280c5448bab0d16165429b867b0ab10d6610c8a9f0ed22a9c04481c1123a02844e982e706b2135411a89c703fe079c81a8a17026e45921acc3590c6e4aaa173c9d304322a7c3b48aa70d720a7435781c1123a04444da8a7d01120e44014838f135e06940d182390d5215ac95d91d90b26167436b8a171756091419b82e70362073c3f48817101a499c0f38d89029218dcaba898c8b7316e448c493d8d3a111a48cc0890722246434d8dbd0ad524660149407034e24dc52745b984a6022401487350d320c9c19481a9072215ac2dc96ae84a724644b18253280e2512129c02704a6030448c8963005246b415b869b2cae257a48cc9190382252c10c87730a6a256248cc1c1129608641f28391071e009c4f7891912c61dcc3b4895912d2257c35c916b0dc60444089893d0e324aec8b186a51292251416b814b1fd924660e0894b13de022410c8391071e1adc48c89590ed6257c4b481110e3222f248cc1c1129627bcb4989190966254c1f283d5071e0e34b7d8277254a11a44aa49ef84320f941ea802712ce13143b78963188e5fd24f0c46914c9276e54b8a9b0ec22a624e3cc192ba6413a290c02905625fba18bc0290d4233320eac34b2fd907060ea802706fe0704aed831718ce0f9c1ee8520838307541f383dd03820e04290c34b069e191c4f741c186fe070401495fa83ab070410c83d513b607541bf82d5142a022cab883210632330413a8273051e0ab4290822b0c6e14d45ca45218a6a164c10c8521138e26944f089f9047629f2660c2bf04320f941c783dd071a23e41c08b95069a5e0c2984a1583aa330415f837f13b60704044821907ca0e3c1ee838d063e03345ca8657142a0e041a697830a65285618f80cd07ce0f7413a82730452192c2d38d9283ab02244ed837f04320754aed8317063e026c68741d583aa026c46f49db856230140e085a50b7a285429c89da9a1f009c48789130ec2245c674c0c1055e23e2651c4e7154932461c8838d1b912946aef8201192107061bf808903820c7418c96af055a0e04602865b14a127b64e6887b950a17bc54c46db9a1e2a122e5c391005215ac13381a28383172c0e086db10f627b41c08c0514a329444f7c8bf13c927b61c8838d04ea0ab42c78d5a90f7022432d46db913a0ac490f833106920e022e5c089004e0c7c18b865b1532030410c91ad230e2a5c1a787611535075660c80a083830f540e081d52bd63e8a0eac08903aa196c4af41d59d4a3a9c08e812b200e437cadb8ce9088a4aea0e0c35f0432046c18e83070a4e022487790d50baa0e3486483e5070a009c1fd841b109e215c42087e70302051c08c900725de12047d1957121bd022604481c703aa07041a591870b960e041528ca3063a5aba2e5c37f03a90eae15280c083830eac36d81c11cce238a0e0c1d506fe1b6c1d581c104324354294809b1cce4a5c09b811b011a401a1d5c3ab0c9a08b42e5887b075619340ea8219117e27b44f487610eda27bc4f0834f2e06137c4ef8381055e247e237891e98cf4cec1c04b95972a319c540876114f9319e3b3876d154d2e5654f8aa30ec629e24edc8bf13b9172e1d58089038e181c2e5487b83aa0ac404481c700525fba403c5bd11e50eae1f383d507561c2e2b286128aaf24cc23a8a5a875702240e385cb03aa59140ea831f1b9a02240e3860d0db617ac1c883dd071a171c1d58591296a0d2cb1f8f11051e27fc54286950aae19ee43d87b104b50eae04481c70c1a531c0ea831f07ce0f541c8802307ba009c1a786e31e220df413882af26424f1406242b58b7a28720eac2b5041a0ad40ea81c10112071c36d8219137e08cc4ed8a2d02220eac7538d5d146a358451887611b4628e21d5c1c70b950ad604481c7056a0eac2e5c02921490eae0e081d5056a26fc36d81f721290ad60e083ab056a083c04486db0bd608640d08a270aae21ec3f8867b13b6172c5188c6700961c2a2e5c3e707560f5415a81a10c2622742d285ca8cf71b6c2f581c1056a0684513855710ea21f41f383ab07aa184c04485531452229430f86590b97070415a81a1144e022436d85eb0aae28a443d87f1038e0e34a038a310b960a84a88804b077d154e1c8838d0c66456a1d5c1c117290ad604481c70052480404481c704320f9c1ea8029034e0ad4301867b123909b602982bd2001075636d904d07ce36dc1ea85530c26411c32683ab03ea59fc7bb88bf100d07460ea826d03a1154e6db81c10112154c5ca81c71b9700a40d245539cc2398c2a94db78db615948264c37943a36542db891c83831b6c10c835f038230dc82684fd1b6d36f62db8a4e89fb365427e4db7871a30dc82281c107ce0f541d581f5208e59fc7bb90a70112071c01481a7186e070436d8db7206a0a642f581d50fd6) (ReplayFast.packedGroup 6 0xa640d7853729b916c6197833b0b2207d40b68c7f0ab2227452082f314a626744ee89f519220a6411d859714850cee0b682190f7a27944c2867b14ca1ad40688a47126e26aca038299035e0cec4ff4591865e05b42ac894f065e05b42ac89c3306223ca27ec6030b610e6e1c784b512790d661c8838d148648844ce430d86224d820b6c2190ede0d7c4b1891d136209b40b6898906b20e6c50986ef154a0d54b9884df0eb23624533863101a22eac0d9826d0ede4d841868a0105220cea1cdc2190ede086427e822d06be0e6a27ec26d06be247431b839b9b12243cc1881e7139d0d6610c891d07220e3435986b51756299c318859109be0a043ae416d843209b44d8835f123a0d6c4d484e729ea18dc5d58d8903660d6c27382190ede328c50982dd048a26a431b8d63071a307ca7a889514ce05b417682190ede2fec52e416d817602fc49a8bbb1402033c0b6432f84321dbc1ac832f02ea24d2197c11b04320d644d8826d05ce1dbc197816b13110d6608d802706b2311ca0380c686b3046c01397f4865f0d6c741431786b659d20e0c469147905263e48a2c8113070404481490236009c0638c470181094e54c877114e90706a03808881f720dc98d40898292046c0e0821904a60c5c5188a350ec21db451c8a2505ce45940a4811b03820c5c10c8253146a28c43b68a250ec228e41738089123a028437e86ff071a2814197897b1282307c3188a2114520d641c2838d1fda423402980fb07365a421acc149023607041298a7a865f281408d83e507aa03e47f69003065e13140b480bd124d0c5e0a4811b0432094c4d8826d05ce45941ac82530292046c0e0832f062d0d66132831791d60862173c3e5004e045c651811284db27243b78769154d094e129831701120c3c0a481c10432092c3528d7f004e046c1f281170dee0b9c51c8a05145a1d9c0508265071a09b41ac8fff1fb60fecbc092c886b30e141c680fb023e423481a83fb0baa4eb496443178292046c0e08219004e0e3406380c10d465a3418b84b306b21dcc41b8a7509ab1ae4371811125750d66510846b14490c5e0a4811b004e031c15ac6a3071e111a129c1490236070410c80271462094c15a84b3018e08640e082e714610c3e35286e9061e1cc2173c26511d50ad61c78db9152e022439a814902360f5405082b5064a022c60c89ce856b046c01380c684a7046c013883714f21ae4371888b02224aec351922a8293070410c8391071e094c26a82b509fa05241738359097220dc35c831714f2222c088871911d50c5e10c81c104a6135415a84fd02920b9c1ac84b9106e1b8c35c877314ea044495d83170b8228fa1acc029123a246c6ca81a685cf022410c84fd03820b9c1c8856b0d422462173c149005206a415a825304320b9c19488ea85cf13f40e08089123208620a4c4fd056a135412981c1011208640148949123a02841ac8bb702920b9c3b786ff139232445d5859d2e722a1c2cb90948b3b0e4472d42e7843213f4044825309aa0ad44a4835905ce0c8c475414984320ad41ac814904ce23aa1acc089043213f40e0825309aa0ad44a4891d0142067c0cd83590ede2a1c2f789ce8293164c044821909fa070412984d5056a252448e80a107220e3c5db82990b8606842ce82e717561dbc37f86f90d6606c44e489cf23b208e450981cf048a0cdc3f48817101a079c9338d89029218dc4d489888b8700a4b9c88ea89fb022401485ed09fa5f142d8c3910d3616c42b544fd8b860ad426a82530112086427e84b9117a1f2227ec5ed0382022410c83910052501c27e81a68bdb592439745c38b86086412985ed038202241c880292e7213f634d84fd0ad5170e12985c30e5d252610c84b9064e1a949028836928b29d4445c773152d20de41b8a810ed229e241bc7730ed62a8a3e4ca9b0ed629d22f6c6b709aa0e441c7871904e2230a2dcca410ab30e342de83bc89df11d449342b584a600a427782b50ab216e4193832903511566129802909de0ad4b9c82d50382289c04480a10ab227cc34a87c91462170e44591b68ab30c9c1918a350bde26fa15ac1c109de289c26a8253011208641c2838d056a28d434685b901421bfc37c85ef0bda42347438e8b137e170c518876d144a12d450f87c90336266c2cd90950ab228a42d38a1c8ab314dc2ac887500a61ecc1fd842329651f26513839100520e344f981a72c8e48844048a2910f2165429b85588b870ad42dc84ef09aa0f941ea80290b8612f434e9407246e069a2e1c1c109de13541298027096a170c44e87c88b8700a42e197c48b7307042778219123a20dca0385b8906f00a4b1942b589de135412981c1097212ec5128a1f145a070401482b508e228c48f197ce856b070415a8471146113be26a82530382022410c839109de20dc25c86a10e6228942b586e314721d9c51685b1146120de0e0808904320e4441b891d0d36251241bc1c10112086461b8a3501421bfc1c890950ad61a6c3608a3089df094c0e08089043213bc1948837186e196a277c25309aa070404484ef137d251661b856a89df050c4e344d584a60704044802909aa13bc51a8735064e0ca40d181a9246228b22e1c5c3143913be10c8089263a1bdc0e0802909de24744a28c29186e5ce24a2c21901121bdc0e089198cb62472277c21901124c741c888371116))) (q (ReplayFast.packedGroup 6 0x4ec60182e8858308ac06880cb154624ec4c8834d07020b0471440cf8456034406580cf154624ec4c8834d057e0584160c4e108de29aa067c26f01a20b041a780cf057e090caed8e8105d325b44b881e712ed0b06068826f004e0eac47c426f84760e341df826f126608ec030890a84df09bc0658a9b0cf65cda147c46f126509be1158a968477291c11580d1043208ec4218d92848723e413a834f22f108ee0658a53003a034447c82af00da0274479422b81a2032c158822b0ab223e4529422b81a2291c49b852081a308ec10c816d14621db4512853302da0864518876d144a08ac4f982970486032c51c84df09ce28844bd80d1140a1b74171828f08de249a068c0d102da28c43578219123a032c51c8391071e1bbc8ec948b2e62187c3188d8917560d0c0d9826f1102540c2338a270d4e287a147c16d019628e410c8a310eda289426f8a2109ce0a3c05d8996851f05b44bd8a31045627cc14b86910582252a115c0cb02da28e410c940714621db4512822b12960a3c51082e909ce25ec0b48927017a265a174c16d019628e4a038a3104321db4512822b05ce0ba40af897a85d305b4a038a3104321db4512822b12960f941ea8169124e02f42628530851f0e3c065816d1472501c51882190eda2894115894b071a137c60f915712f605a4493422b82da032c51c80bf143e28c433d8c4e81f30d24152830306f9033e1a7920e819705b410c873b01962e544ed82e90ec228c419780cf0692009c1bf8381060e4cea067c2190ec2280436c86b107ca0e44013838d14260d041bf822b063a258c08b80cf135a0ab49108d9b180a0e0454789e9069a18844c480f904363fa2067c2bf05c61a44149828f13d206bc0678381069a2624160c81b0581033e1218273055e24d4b258803183a033c406428f85260b8c121834b0aa6301454782af036224d4b258803102e203416080cf819e262453384e102c108ae10c876114260afc50082e306821a4412186d90d620e3c1c6855513d20d2c2a98c05151e09d414782ad055e108411589ad126a200c30f81b124ba1d1440684c9019e118c533455584321d8465089ce88430a3c12c432f819605b410c82e90ec228c4197831906fd0cbe15282190ec2258c1c082bf069a016c4c4816912690ba610c80cb0e762e540b68a35153e0cbc2108a5f05d213f623a893885d30f941ee805b05d214ca210c73b0432032c4ed811102da28d419786ab06760a941c0433b87ce0f941428349182d0cbe06582190e76276c197833b0b82364a19dc21901961cec19d432f8196086439d832f067731746c9432f935e032c54f8a030d160a5c10c873b13b60e342c9832f1512364c2d38a91077e14dc02595110fd21fac43e8869114a155430f85eb0cad0cbe06582190e76276c2d98d92852b0a0413a83808197086411d80cb052a0cec52d94070842280c34b91b925be164c1978a4e8843086406582950676296c347823b23724b7c2c98a47065f24dc2d5821915321ac436c89ff150a26ac5468243052614dc197962114ca10843d9880310ea096437f8554865f10dc418429595321d8c53a40cb84761b5452784fd0b7208ec36a82190ec6032c136ca3f067628ea065c2190ec608ec15886b1071e0e3451f91b90b2616942df8a43133a06c4a0389f504860a4c1368a3d254a58847c380cb125225f414a8347230109b614982190ec628fc34686d9084209b43d8825905aa5dc2136c5370d62220c3318d25048609144ee89f5140e0c0cb1f423b82da28b42ac8a1c82db08640b6873b0eca09b43de8559149d05b61af821902da2a9c197891d153e1644544823b0b2616546488baa847705b45538219065e0d7c54f829d0b222a24505891d071a08ec31b85b11b12220c3f883bd0b8234445db423b82da2a9c10c832f13620d7c54f829d0b222a24505867b14d224741c6948b142e11bc23383bf077a24e452f804b0b4e170405e8bab176e08ec50145b1923a187c31b86311b122eac0d988a08b2308641af832f14160cbc10c835f123a0e34776432f82da0cbc52785b718b90cbe0b6832f15310cee0138c471dbe0e6c4a3432f82da0cbc2de8a4e865f05b444e8a4f126e0c5e01481a684a716f4b3d423b8b2e06c416b866082db08643b8832f02da08ec18b8a8b04a65cc4333923706750c5e11d832f02da17b418b85910ab2154c529867b2e62199c36b86ef056e48dc4ce8a3b148224a451e8a0714860a640d8868f019e1ad42108245066e46122c8c31704320e441c687bd14b62a1433d915d0d1e291c5328a8d126e1ad42108d910a6e501c4ff82431892200c40487b310f21be42aa431784321a6c15b84fd0f7a296c499867b13c108ee197816d043208ec2c885ed0b620c5c3de855914a50c5e1f383dd071a19ec6519575062e1b5c2f785c30b3e13f432245ef87ba31742ac85ab2ced170e30f8a47133a28ec5208a3d140e18c43478421048a21dc52145b1926e294c18b8667246e291a2c8c2190ee216c219dc591067508ee197816d04321dc411d85b184a659242d8833b867629b427ec4fd18fd16c610c82530b2316f451f433b8a8a00a4be7423b865e05b419d9649065e05b419d859103ea31fc17985590b62164c2d285c313c6269c14c823b280e27ea2e1c68d0bde170a2f6c38f0d3a0e6c4f784468b8726744ee8a43046a) (q (ReplayFast.packedGroup 6 0x70452583750a42154c52787910432156450e837f063e09ba2acc769046e294c3bc89dc8aa707045258a41071e0e34066875f0f3a1e14b308a1d14a6229c11b887d24ba2774b1d85530992290c22d976f2b7914862908a4f019a1e7450e8237047227744e18553148606842cc92c113e90dd60e08a4b054200a400e80270ab2148452780cd0f3a1e1450e8a5306ea0eb425d872b871e1a9c6164375867a1b64066875f0d0a0e4417a8375104e209445588710d8a1cac3838593147617ac8e54521819e04441ea87910d4217fc10c8d7f14a61da450e8521013657ac1bf45598382292c520855910f2205c5274879854200a400e8027019a1d7c3ce87852cc2287452988b11af20cf48f789f506ea02fc17a83ac8ab3070452584bb947609b6233847518950706280838f071a1e5c13680cd149e5a4c461892904ee4a940e040cf9216156406784bb11e5033e43c80ce8977242c1c683bd003a0efcb029621097523562ff85b30ad51f261c8838d0f91234612586a50d0122f617589ba914b1b8c34c93d48d5f1d8c15a872e8613192450840cf92160c2410c80cf0f161aba25dc90f18d623da19fca1905b2275219bc33d066e2862184c309097623bc19f88fe912b251451644bb819e1a6425d88fe8abb17bc607962108e215722dcc6a30d3217ba26ac6870b2a1b1225dc30911de033c3b5890b09aa245a19fc773121d0c26067833f11ee1a8c25d88d507aa021c1c8838f112a0c242dc88a507020a143408719235d229618f831b055a5aba2dcc8a5019d0c2625d802707ca033c184811707aa021c138827b07021c942dc489587220e3c1bf88951172309c34048b984f20a141bd48a58f26242a44ac3e5004e1ba438881171ec1220e34c8d7e90f3033c40bc38f1329201e3518d7e8977033c19f838f11ee1a8c25d84468e130e441c78d5b0db61aec29c86a123b914e61c8838d101a162a19fc029003a009c19f85392c3a242c06786e30d720e441c781110d021a645e14539819e0cfc8e488fb12161564233890e867f245c48580cf07220cfc35085ff18ca15aa19fc33f100e23fc2ac890f0a720e3448188f30b36205c47187091a4a21e44834709902e238c2ac890f0a72240c06788830fe21c2446f831f2ee1205e19f8559121e0d2c8c3847511a115662ac88f2900f08640678767121e242c40384ea867f033c014801d004e1e543c7833e8a73236c29c890b019e1e4c47985c10cb114e646d80cf07220e3444a8111244214e440b8d7e8a73488c29c489591b60f9c1c883dd071a488c32292250b5e23ca445ca9b0c431884546483783fa2aa240bc0cf0d4a1a840149209063e06a235ac28904fa35ca341ca870b322a0a067c913019e1ad400e8c6100ce01ac025890b2c42222c41b87970f32205c2de962717ba1a0c452903f134a29b44fc8a250362165c44a48a58d6a0074630806700d6242c41b85bd2bea23da44ac2ef2e5920de41b890e9117242c35a801d18c201ac4838881871a21e62d383bc90ef0e3432983bc906f20dc35a8c610052009c00e961d00ce588423588fa906f1ad400e8c6100ce5884067806b12160e343ce8eed077a164c41b88ef019e244c15086b5003a3184033890b11f6240c43b8d79194a235243bc2f50ebe1a1436288a910e21e1448b872b08de23dc4689695017a239a43acd7d209921a64d68595134d1aae1c786ab088d20ee1f383d50c26068430c48378d6a236a40dc1b12ef5172e18e83e707aa18642e546638cc6313240bc69b003a01ac03385b717b920361f38023003a0f74013838d1da63acc32047e9819a1d7c1c8838d13fe2a5cb4a8593244a1fa2331c6631951202635b86b90f41200e1478a648fd72a5c3f4ca8d0b2a2a1235ac6b512151f260dd85af0b1d1ef613b828703c917be60785ef08ea11cc53c45ef925e17bc49a472f8f7a24b4397892a8f7b1ef4397846d14ad1ef6530847314a91ece3cc87870f631d8c398c7b10e62298423b8a668f6324bc49a846b12591d8e1f2838f07ba0e3422d92a501c213ea3aec38f071a038423147598d221a14500473188de11b453c472f88d2119449746b58d6a534237cc6212a091abe014801d004e1aba35ac5c111e51abe5e1961c82db05b40668a34819703340658aa68d2f0354690468f8526310a331c2ef05ba27c232ec33705ba0dd2160c27f05810cee1a7833a8bdf11c460540ff823a03fa2f6c0a517c1170e2f1865c8b7f07dcbc645b997fa30021c1c2af070516c635c89d08b4b0fd4b3f4591808651d22aac2f3192d0a563ce829485fb1d8c17e45218f2a4182275c6991735108621784ea8757104464c40cd8dee03321a1c02d10750d060a59092865f101c9fd42e983fe5f7a173c3d726550b0613b97ca84df1e74ab9424387b2523211dc12125d908ae295918a81a31adcb9e40cf9226033601480cf01a2086411580cd11722e5442188f9038b0a940d140cf81a2086411580cd172a0d3c45c80272bb63c4467440cd84de034406682af180a08ec1c6956f003a00a41de85a7038a0efc0308533071e561c08880cb122e1ae41a784e724aa0a32066c0cb01a2033c066893b04de08ec12195db02d225a2066c0cf04de034416095db019a23440b488d485830344137823b048700741c683bf077a55ccb0240cf84de034406782c105ce0dfc12195db060e) (ReplayFast.packedGroup 6 0x449cab490fe86b3033c06880cb02da0f941ea8785098604fc04d41498b7205242d981c0829316e41ac814908d70344065816d03821ea454b86bf0cf6200a1acc5b901a2032c0b681490f410cf64d5881b1519094e06580d10cc50336ae1907f1099032e1298359019a070406586bf0f65094e06880cb0382094c013833d0e0e0f541f380d104a611ac353861301960cf401481a9019e0c74acd446b81a2094c0658359019a11ac3cf834f0d720f941ea838f071a111c26181410176308495d874908b61cc2235c359019a032c12980d107ce0f941ea838f0d6e1a743c18471088e130c0a0813518424b7495d435981a20d6454f8a9904a60ac43cc8ede86b303440658a7d071e0e342358a692b0e0d62235c0cb01a211ac53e435988ee24e219ec3e507aa0a5605f84c30d55032e12980d1071e0e3463681c10d7e0cf43558295153e24e42378a690cf6116c29580ca852b094c63681c101a20e3406783bd077e012c0318295152e094c0e0838f071a0cf435580cd0a56116c06880cf077a0efc0258063052a1afc401433d81a207041c680cf077a0efc0258063052a27fc068825318da07041c680cf077a0efc0258063052a0cf41ac8a97019a1d7c1c683bd0b265a521acc0d104a631b40e0838d077a0cf4066875f0eb2164c17d82f906b20a5cac94359819e258cc1889ce867b0e3406783bd077e012c0318a99052b164c3ce82950b4e16cc15f837f019a032c5488a89281e0b544d781b10526280a129c33d04a6034427e835909de033227ec6bf03810cf612980d10f060ac41a7833c86b30d6454f44ef8f1217ba250c1b70c89127e24f8a5f12ce128453e449fa2b2127c4a9433b804e031419d92ce84a7094c06880cb0f36070435f879d0aae2a5a1acc4fd14bd0cfeaf4888c84a70704067869104a617ba181c27725c5094e0688027018a1adc1f383e504961a7c95d86f50606094a19dc0270fb5094e15880272e46031434f833b06f508661c8838d0fd6489436d41c5871e0e342ae8c0f0bde29e4232958714cd05262db81c081f7018c0f240d1819e009c1c681c10b8603440e2833f043203ec0a485bd04a60f0444e893e867f03442e181c1019e1c14030833f0e421aba19fc1c10b86034427781c506b2033c38280630d321ba4b93877f0e220cfa374c3910b6e15aa341c24d0dd21dfa277c1c1071a13bc1df45478d06166c2cb8a8e83a31a840e844ef8382034406780610f16151a0e2c4ef06421c2441181c48e13033c0e08063013907162778321019e03442e181c100520dfc3c7809b013a01fc38481c506f51cde789829f1ea91c26067806106b20f941c783dd071a0a0c1a684fb08c61cc22e0c09d019d13be0e0802709de1afc2e086b701820bf438894068b8303440e086bf0a8f170c3d844ef8382033c1c6866101a2170c357433f80c21aba068c1c1004e1afc40b80c3019e034403f809b019d0cde19b80ce81a3009c06881c10d7e205c06143378b82365a0e8c39111a9034615a81c10d7e02fcb2187950f1a13bcb21878d0f2a1e443af82b50d4a02fc25c80cf064e070435f85c300520e3c1c6870901a2151c39b83370dae0ef41df852f0b26012c03184c9104a4a941418287045206944138aa9067e1d0446488ab0fda07444d6899f053a10fc36248258992164c014875f017e0c9c12581a51b8e08b44128827997a4c42412c33715520cfc3a088c90fda07444d68be3133d1c2612583e707aa35cc30b8565033e1c2474a83691ce90ad639f84b903821afc01382b5018913be50f84ef1461201e067838d077a0efc03185c68eff1adc34c92ba8ef30c7c1bf476b994e281445e89f08ebb033c194959a8e7f070401387078d7e03022e1c1c1071a170c403827f04e2493435f96070cfe12cc3984705871a0efa35fc0cf0d230e3433045c38382033c1c685c30cc301841df45c38d721b8c17e88308b7331740e045b5934a2684266896a8b3b15942e145598d223124aa087068aa74cbc02945218b3a5aba09bc137252d12ee3ce87b288e70af44dd447184f60cea1d6c2210062509a1bac28507010d6644a87a704310a4e1498660867b0e040b642fd87220e3c468426f871e5bf2136c6a11afd0706523811104da070413782fd0efe220c0b642fd83820bf451f426f943a28fc529826f05fb292c6618a3f071a11c451d968d19b909be3b5821900520074013878b149e09bc17a82ef075a27d405c8929017e11cc51d426f8ed608643c58a4f04de231c43886d900520074013916d147605e40bd83ad017624a2137d63b05fa1324265897d0eba28f2136c1c104da09bc1a7877d230e291c08885b91afd09be13681c1147e294c523879304321d9cb228a4a84db293c066826d0f0e291a136ca4f019a070451f876319e21e6452341c1948e07044ce835906ea292c137875f0f3a1e443c28a1d149e294c36c85210b6a09b437c833d13b909be0e0899d06ea292c0888219019a293c1378a1d0ed2294c6bf86a309750dd63cb964884db03343af868507220e3c463887104da28ec35384472396126c2f58704867b0cf436c80cd0ebe0e3c1c6963b06ea1cfa290c33d0db20a74066875f0d7e0e3c1c68a411abe1354453887d24ba3494b1d873f13ba0dd6264861f08b640dc51e84d312f909be3c88391071a48841bf85351b361cb432b41c1819e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a1c02985a7079a21544269265112e0dba26ac0cb117d12ee06584bb01110d660e080cf00c2133406580890ca20cdc86c85a7109a45d426a84bb06b113561c680cb22fa4332266c1c1066e0c9413685eb039e15b4065838d219241342b890d50caa4a3c30f841906b2539a23bc56d09990e160e08d97019d05b60658089071e1a8c0b68446864b09b423b8385064911c633f81c4864b032c04482d5039e1d7c54b89cd064a15721c2c0cb01121c941f28391070a0e3c1ee81110f221c4c7538e9f25063a843288ea31d5a1414238435984da13541ac89ac89ab032c044875f09aa289c64e899a89ab06cc06580890ebe08dc14e89a709aa5d0445045b58196411a2d3c0cb071a53a420c83fb219915c606580890f0e0d7c2f583e707ba0e34864865521aa413432583fb042a585420c455dad2a27fa266c807038111de23b89ed05aa09b40e7856d019602243af84cd0b8e066c3f48a9f2d2a280a266c9ed0416070406580cf071a43247d184cd038e018c9948f36899b00a48eb44778052070419b91d6839f070401481f5039e074423b855d099a21ea2aec1f5005206a4065904f03ee09947ca4477839e07d40e880cb01120e441c784771d523aac389960c88ef07ec0fa80292dce06a423b854783fe2aa2266c337034909b62b681c10fd6151c19b886883a3032c04483e707aa186c30b8ebd0c9e194c6b985711d4d073e0fa81c1019602241f383d5039e09b40e784cd038e07d40e080cb01120e3c0e8870f19125f9c2b28ea72b8d09b643b8618839f13340e381f5005209b4ae781ce88ef07d4065808907aa0e441c78713064e3aac04582011c4909b60fa856b152d073e0fa84cd038e5abcbf3856b08ee06c406580890ebe0a840e787f111621b1434486850aba09b452d80bd102e1ec22aec1f50196297c35594d714a1073e0fa81c70a4215ac0e78d4d197a2794516834b259d13360fa84cd0aba15ae0e083370b6614822aec1c1019e26ac2dd8d96899b13340fa81c1019602241f383d509a618644d585bb1d4a3a9c6b944fd819602243918e891d1a35ca269c1c1019621dc04444cd83ea0704065808908ee21dc25ac593019602241f383d507220e3c1ee8c890c321a84391819f096a376c4068d730efa47643b58e88896b032c04486b50b26070406785711ae609c407d44778b2607d40e080cf0a42018c1e3447188fa4df2104c129041201ea235c0cb117e45f21acc23714610a6645f9794851f12d45164253911627920bdc0cb07ce0f541c890d521ce437c2b595c30c32083c5d8884f03ea33da0b6c711257505261478a9681a3032c044838f07ba0e3422d92a501c21d2494f40cb8e1213f406580d106b205b414c87a502f616e423586c707aa0f9c0a4861310120e3c1c68ecd25761d2422d872f07220344065816d0b7211ac363838f06b20a643d291d902f60f541f381490c2620241f2802307ba111c5df95b504a63e5214cc29902f616e406880cb02da11ac36383d507ce05241ac8613071e0f741c685010f0211dc21b84470a5607042d58641105611c420b884f109a20bc8ba951f072911c61c6847088ef13f41ac893306b2296c23485a6853305ec2dc80d1019605b423586c707aa0f9c0a483590c2620241f28391071e008c1ee838d028e11dc26987a523b2170c22d84cd053226bc4cc85b5133e0b7477084472b6a3e52266c55d09a6032c51284fd08da249a14cc55d0b860d64269847702f616e406880cb02da11ac36383d507ce052430983e5071e0a6411c8a5b14ea42ac22384cd098604fc7e7429985320e4406880cb02da16e423586c7071e0d6426987a523b205ec404875f106a4aec36b85ef0c420b74331865d0d1a20a2331c14902e629b2310c0d102e629f22f7c173141915761c7838d0b86116c2ae45c3819603441ac816d09a61e940a385b908d61b1c40483e5071e0f741c684f70aaf1d24952827f2575134e23b85b901a2032c0b6846b0d8e0d641c7838d09a6116c295972e89a7157406880cb02da11ac3c083e507ba051c22484ff0a0205ec2dc83d507ce05241ac8613071a07042d586410aae134c8879147224e1884a7397be8aaf0d6454d447788ee155c2d3c0d1019605b4280817b07aa0f9c0a483590c260e3c1c6843d0aba116c2959109223e397cbdf455d86b229922abc477086e05ec2dc80d1019605b423586c707aa0f9c0a483590c2620241f2838f071a1e9425e843d1db64aec3a4845b14c911de1ac81c10d7e11a4499417b89fa033c0a4835901a227b41c7838d0b72032c0b6846b02f64a94363880904fe4aec22d874907ba070438280e1253e111c04d807f2e3505ee0bd8359019628b20bdc359126611ac1ac8a6502f605d42348a7508ee0e6c52d446b86b20344065816d08d61e82277d115228a42f489644b5846e279223bc95f06b316e41ac85bd03810d661c681c1077a0d6406781c1066e0524014983103490d661ac80cf0382009ca3d85c086b3070419b814900520d6435581a686b307041c686bf01a2032c0b68651071e0d643d18501096a14ac22d84770aba13bc01e8557220115762ab912889df52a41c684ef0aaf08b411389e9123e277a277d387220111de06780d1019605b421b8651071a20ac1ea809b011607d420b96c1109e213400087f522ea5fac1c68f9120b23e44a47907c88e3) (ReplayFast.packedGroup 6 0x9e0658089003a00a43cb83e70f020f740e0838d077a16ac32086c7004e1adc1f2838f00fa3e1c22d92a5253e09fc14392bb0dea5c3c12990cd21b2438c72f888c80fb007401480cb01121e5c53240298e1200740e080cb011216e42de86c700fa00a45328a7508da119449980bd14b501f600e86b7019602241c7838d08b6155c3b14029803a070401485b7034d009e00e81c1019602243c78699004e1874b93801d0382032c044878d0eee1d8c35b80cf071a05b4330872e804f007434c86830d6e070406580890dd21c3c27e860d05fa1daa011c44f08a100760e083e707aa0e340688023003a009c30985a10779009e00e80d1019602241c8838d0c9e194c2c5401d8046007406881c10196022401388770f51009e06881c10196022443b807d03821afc4988a8f003a008c06580890f4219ec2378a6280470074068807d09fa008c5148027049609344fe82d7141d009e03e8023004e29bc06880cb01121c6c1f283dd1ae635fc35e92831526298c2658ea2804f01f40118a8f01a2032c04488171d7a29646b986bd08ce298a011c0d10196022435d8ebd1ae500760658089003a034439187210f2a22e42388d72803b0344065808907ce0f540a487870c32184c0e2801d033a356a00ec14907aa0f9c06880cb01121e1c309883b02f60d3c35c81c10722008c00e8027071a1f242c58eb30e8e09f495d828f039e1cfa0e2c14907aa0f9c06880cb01121e1c309883b02f60d3c3c486b903820f941c8838d1d4a07143e4858b0e8e4aec14784bd21be127c0e7c5cb256a0cea0e2c0d1019602240a4878710760d3c03e8391071e2a444fe81c505aa0b8c95a8a0f23b20a3c19d41c580fa2a3c06580890ebe03440a48787107627f4a4888a9100a0a5c548868504b105ee06885eb00fa070406580890ebe0e441c785930ac616848ec8a8f152227f450786dd05c6414a0a4c1c10d7e03440658089029220ec32985b882930344065808907ce0f5401388310b72194c309879f0e560302068c1c101a2220403e817b152203440e080cb019e02241f283d5071a07143ce8a6f0292257426184a3218a434475b8f3300c21eca0a4c0cb01121e7406781491396070403f92710f650716068814900fa28a40e086bf126205d406789cb306225720bdc0d100fa05244e580cb01121e4c3c88a6f02f61d744ae417b82f228a20a4c1c1066e00a40fa856b0349034603e81c101a21f2454640d181a201f40e0817b0292372a068c149019602241c8838d070a148436d80d1038a3a9cb5789ed0b1614e43a382fc838b01f4546414983820e341de80cf00fa17040318149062e05ee2d08a8c8293052403e838d0196430c04483e7208e131cab4883f21a61f54197935f21b105260bd81a10382033c1c68807077e1aec030814900fe07141c68a971266257c237816914ca3e1c4c2414981960e340a48f9b038a100428080cb071a105c427932704ca0824846414987f60704067806100fa07142808417109a20e40a4839c838b092c1f283d5038a05b414a417b8196435c1c680cb219602241f3904f0a4a00f4ab4867321d20cbc87940d181960864877407d819615b40e9807d01a2028413690ef02f6073c06881d3019602844e640d181a201f40e781c1019602243af83e707aa0e3417d826f139e274c0e88619033e1a142d98993078206c4150965f0096480a137c2fb01a2032c044826f0c9e194c30190f110ea435406583e729d2213c99387f50b4a320c7d1426f80fa20ec068c07d049615b4065808904de0bec6b98ea70ca6159406881d084df01f40e981cf0ada032c050826d21de27340bdc1a101a3066c2e3407d83a6073c0658089019e0e441c7873f01a205ec7548eab00fa1c4c03f81311f2a40248e7847282f7034415a80cb01121c8439184d308e235cc45c97ba81a31cfc08d81cf01960224067838d061201fc03e82fb01a2194c86a90c92b463e8a068c0cf0e7e0c2403f807d05f60704065808907ce0f54013861301a23a94753826f00c20314353872b25761e7c106904d061a1d1c3a4909521e2439cb67900728d205ea137c38d07860702068c3d507ce1c2a03ec73f0236074c0e7856d0382032c067802701423aa4755826d1f4a43bc03e85c7064a3ce403080c50d4e1cac13792bb01a21cc2192c56d03a6032c13690ef0142073c39f811b00fa171c1c690cb1d563aa40e08089005a371c87984052312435a03ec38d0196432c0e080cf038e018c79c8037005a23d403e4309839e032c044875f139e26dc184826d23f65242184c1c107ce0f5430c83372d5d09b606581d30142073c1368c89033a273217dc26d039e15b40e082fb066e180c61f42fb84da12d40ce8c88851f0f9c1ea86a30d4e184a0e9c1c1071a0c94776856d064a2a5c0e789cd0342067464489ab036227fc06580890ebe524445787ef114e497443e82970a8a5a5419e81d300960bec37b85f7111e20041ac8a2d051e0b5c18443598ada032c044875f06be1df411e8a9b11161be432f857885f727fc0678a9905f6257c03f809e864b11dc0e0838d077e032c04484cd0ca20e3419290450b6a169c426917508d50c960e080cf00c2133406580890ca20c940e784bb09aa0d640e080cf00c20da4065838d1462249cafe823d08de430cbe387fa86b3032c04484cd0ca20d640e783250ebe)) (q (ReplayFast.packedGroup 6 0x3bbcb4c89f72fd621340a38efd2cda20e42098493073e5fa468345b3807a0fecb4c93bd2fd621340a388392a361124a658f631f42124c20984ff01d703acb3644ef867e013455c917524a63df2075d7e926c1013627780eb00b20134446884d22ea4b140a383fb0712213ca53847b0a3e314c01e84b10b66213441c957f089245d4962814707120fec42794a708f64a9c2ea85c30a3e314c01e84b10b7e17d455445bfa9a6082c7258fe324aa099409e84132b9a112c9d184fe809b00f4258851f0c3e0fec1c49699109e2134428882f294e45d441c87b90fae11ec9628147009a534c782404d809a16cea698fda89df13bc07545a3ace241c2277c5a309dd0f9e0ff83e68b4759c47358e6f20920fec20c8223109a2aa48ba84ab0b6513beb3885a32091061e0388131014e519c9ad948905764d2ca8e8187005503ae2df80eb0a3e1a7c27789f7053e051ca6a902c8d3f16fc075942d07f64e1414f884d22ea04c49298fe48b7f1c7c07585bf0e3e00f41fd9385085a0a7c426814722ea20e48be84c7042a15b434494d309565bac1ef83e926c2192a344d2531fcd16fe01e97eb0b7e1a247ab45bfa99616fa075c0eb227e0fd401e97eb226e138c19290212282052c2dac52913ed15e624885e707dd03ae38f80ea867f0cfc2bc85b50a3e1a7c28f8c531f091a461128aa88af315e428f86910d3f57a4adc46918af2147c4fb8147007a5fac25883370b973fa4a6a907c8af3388c2928578895704c411296c307ae425a19fc4ab0b6a0cfc01e83fb2d3221348ba91511f0916d67118fc8895716d425585cb22962abc84045cba85a172ca168aaf053e04c47f245cb853e04c481744ab89560cfc2e546898a3e27dc0a394d50e6d12ae19f8565285a147c1fd83892d32213c42684ab22ea494c0988fe88b6b16d471191428b6b1494344942d2f7e2154426926522ea314409885b52e9a16ca344cb3d20e91a0e1fa90e089574a9ca16811b211e12042e784ab0dee169233fc28b050a0574943467ba9423dc2331c7d90fea0402330c413090e4a0c1f98071096a179c09f8e7f20d9197e42788cb1cfe49aa32ec5df27bd0f9e08f83e68ca75a3caa64621aaba3e522d3c37f1b3e0db62d380ab06da2aa230ec28b050a0574bbf45fba5423f14426841322ea20e49a692c52afe3da40a384490926158e2b184fe8bef17dc1eb95f88bef04c4053949715b917d621e94988be704c42f7c0a719fe41ea2eec2290c8516fe14f842d028e16fa2e5c03d0a3e27dcbf5829f028e451ca6a903087cf4d340a583e681d700f4bf59139116a21348ba934d01d64b122e1c3fb071211f4a3e97f08b83147c62945bfac1240222ddc703253512160988397814e522424240ebb08e408a027c5dd1081013601b802f009a465402780eb072d16e620984bb0b4116d6a4790b88b674d347f04579807a27dcbf585792275169e1b4983a8b47532c78f45a18826376c2c5d19707dd15e60a3814b29aa40922b8c2c32ccd15ae10d8888812f025c5b245638e9614d4961401d803a5daa21cc01d0871157600e85fa8aaf00749dd40d3803a034a071c01d01c508be00e822e8a7300746694521803a20520dac01d0369140e00e968a89fb00744bf44e3803a514a26ac01d09c5134e00e8b2a899b00749c944cb803a503225fc01d24e512ee00e86e4896b0074a7544a3803a53ca24fc01d0dcd121600e946488ef0074a304473803a463a238c01d284511b600e91e488d70074466445b803a45821f7c01d07dd114600e9168889f00748a7402b803a00aa212c74b0a5d1016ae783bd2e250f9e82087cc87cb1cb472c81f52f490f7610695aa87ab53a442783cda64e1fd464143c38062580c1d2caa9073b07f4bd2439b887a0e4a1c8cf6126690e3e2a0864a801f086c007438d845612fa111ce230baa07fc01e83fb071222d4a78884f109a088c46594a7107217cc2fa919b098e55fc2a5855111421bec2124157af52494a007c2bd0906055ca1287cd0fb21fd4007810482ab07dc2ed82210b7e1ebc8cf87f50fa6204c3fd88932946464ca128485047a583c31381552c5a0dacaac438586d634da1b7c20f2c150d66427884d0fea45d4a37433da9d20cee427884d0fea45d48c9800b2ec50cde1d29252865f194419743258bbe193c19741038436494c3e687d90fea040c007c00f03d50c5e9db9398861b1bcc168430988fa141425542fd887a145c43142fb8ca64f82174c4332b8d0b8635d97c885970efc47842b58e962e7a150c47b29a50a5e2ea81ff0be50a5624394d8851f5774a8b869327dd09be097934484db19ac24c42599bc606ecae7425383f246d2124c419109e232c6424247803a29da00ac247049200520ddc1bb0b4647a2092c15708160494a23424d885e10c4a158bf084331a9c97f41d3827e535c038848d038507462978b7a839f047c17441c580c232d20e1c01d014e519c089948902ca035406f82cb0181070687c850321f506fe3b28769171905ee01e8407285e000ca27416da97a07320a4c3f11da25122068c2e305c22b72067c01d037e070c01540cb803a344ca20875a81130fecac7407daa7a47a46814029823a4f6c9a6402785de156200ec0cb01120074014879703821e6c35f8933004e0e6c516817512bd009e01380cb01120074014879703821afc499846914b5) (q (ReplayFast.packedGroup 6 0xa3e395828f07e2022430f8059009a0f94106872d028241347318c09283a1964748904a851f02242f1856503c216dc02683fb051e0e943889049025e2aa21d2c56503c216dc0268bad07490a3e2b281e10b6e01341fd8711051e2aa22f1c04d0bc61bec395812b20911cae5d680888bc7022402683fb0bc61c2c826871183f23a3a385c7c100991c26bd8804c8bc70134a7294e9000242ba1e1c1fd21310d0e554804d07f60a3a150c12b025242e2044c3430112178c15090f3209e1c247ca804d07f60f0a384c04d0abe413c02c93dd1d56047437c90088543178c15045f386fe2d4a2f1c089068601342f997a50bc6421c81e855f009a00c402c8e79289e1be47f345f3868607842b285e3009a5e940fe85b71551178e2c980ea8b4707842db442d95fe08e45a743438686168c1a182a181122cf4828803d0e7a5fac15043c3840660821a1c0890686013402882151cf21f0408d803d006201641cc944f2fd6026c7f3907b091a5284a448159077a1eac9ac4343809a0f941e140d58bbe0fc423980d4851f07f45ed4215809a1f0408d803107f622d4b648203109e07d4c118f9481d70134018828e811301340448b3d068502262f98089007a5fac14f888d085a213c4268147264e45d441c917d2afe131c10a84490ada178c7ed80eb209517ce02697b10df617ca383cc7900991c160fc96c88df7013401883fb116a1f04b4e9517109e046c0948545086e4c9c72693f31551178e3fc804d9c4601342f146f58e5a3802374c3f11da11abe2229470809b01343578051007a1bd4028803d2fd659c47bf404d87f61abc02686ab0dd210644269175258a051c9a680512ce25c5a37ccce52d8656dcb8a46f5afd63f3a374c04d00a23f5c29489f70dcf051c0a59718852f153414b46af809a01443578bb10136177c2b1865d06da0dfc47684d3007a2d4c32697eb1f991abe01e97eb00a21abc59e8f7e8d5f014404d8593009a0e6426983bd11e117ee3968141041a0994198833306920b4a06ac5df07e201cc24681352942029c1f7948902ca037c06a80db2de6007426694972d55158e10697f6809b158c01e8399009a53942f14563807a0144bf585fb07f64e14426829f007a0144bf58b3d1ebe3dfc249856281d71abc24980ea8dcb393455443a1841a0e82220c54f08820e4a32ec3f10c9e197236dc54d087a552236bd6711ef91b363a886cc8d8b1204bbe45e380a22cf47c2439f8bc60e7a2f0c5e12ec91afe2ed92e888ff033c759404f88fe013a35ad67d16f91abe20984ff07d2192a355c821052a051c22492412589158e41c957f089245d496281470826158a1d0c64f2b490d0e83a97b120a10056016803d07121efc9938839002a0e843598342851f0fec45a884d22ea20e48be84c7043e0a3a353c8bf01211a7e38787a08d17177c63b468991921d122fad2530bdf1ffc3e9438d8a560e322bcc3cf0af1172e3ab86468b7f11f428288872b8516d60fb810084470f0457e405180a2088c1aad4a1027e1234a44946907e601c40e982250a4222442da4223844601441aa85bf07e6089455483e71fb5088e02885bf07e60d541128aa920ee3924722822286ab16fc1aa90771fcd16feb38835500a2535c0fa83f324a6086c3e99265044a4c0c7ca410182960af408f81008b6b139426143558b0e0142150c4d320950926b38904880a301441248089967a4122028c2490b9617d4028803d29ca0a8442c8f172aaa02240a384490ada495410a803d00b25fac14f85b52dd604c40538cff27164d6cab590eb1d460f7c1f4828d06aa192a2dad6711fb50a8601e83fb270a5fac216829f109a051c8ba82a102621a22150d17d043605be2f78fe680a317d42e5803d049216fc1fd851f270a10b414f884d10a220e43dc84c7028e0274b8f803d07325fac1e082a1067e2d7c5b289510f2e2d245b3816f0b3201422d1cb3d209d0a8679a94d51e1109262da824907f60e242d185f3116a216442781470296232ca0494a705423f822f9cb3d20e5168e2da82490b7e168a2dac07507320134124803d2fd65394a168131167a41bc83a8fe1064a052c2da80aa893b04f4b8f826500be0322124c03d0bea172c1fd8389270a10b414f97eb109e21340a3882f22ea09241eb94d30d12153424e839284930fec1129253155209242f986888beb01d41cc804c8b9701d41cc804d07f64e14426883922ea215442d851f18a200f4216829f2fd645f4af384c7028e08542b6942d0262494c55485cb1fc6177c20983250c9602ac39d8774893b232c24e45a38b4644fa2e1d78528bd12762ea849d294d0e6e2a6839a856b104c15a45bf80ea0e642c9804c8af3145c21e975489df104c2bc439f89220fba1bac72d041a2f1cbfb81410b6e099473b833319be077c1ba433f86fe0db45a441d18466359a026c39f09de0cfc02681d12d3221348ba92531f0116de106962283a3074444645b38d72029cbd5936123b25b0c21597e883a3026c426917522fa085441c851f098e15b40d985b303c2012c0e8853509622d7c57f82d504ca16dc59a8b7d0d165cb20e8c6510c861d2c0e845b3909a147c8ba917d1072131c0d9856d013608540f0804b0b6614d42588aff16ee0b541328293166916ce32886430b8e1e045bd44b18a6a0dfc1b68b4e873f0cfc02684ef007a147c1fd84b10b66) (ReplayFast.packedGroup 6 0x1f4e1af8df31a651f263f187e7105e49841c990dc8f83029c84b80c68f672cd458782f905be2dfc4488b428f630f1c56647a3af8613323cdd6a927ce4dfa3c9c0a700e609ac13193f12912525c9f384cd0c291e3e394861a8f171d8481d47898e521a023c3c0352fd51e0e1df8b028f03027429795e084db193c136477fa6c258dc166477b8c2e482cb6f4775826259a23b5cdef25151d8e9f8942a85af2c1458382d716111d761e388f08eb30f1c9bf4749805a1f72278c4f107711d16944841e8e83027c2988afe8e7f10048ba884719de553a39dcfbd0d823f0a254c7c50fee4aa43df88470256054c20584a92da91cc63f187e10fb245d4a9b472f823e4d72395c49316e24d84a7147118436553a385ceb9053e3942384c3bd15d91c1e20f81f90ad51bee82b829f1fb917ce10d81532c35178e08f935d2e6912a6a3684d6894f41148468fff001e431a226c03108025e6c9b995dc8747255c146439988ea2db21c1d519109a0004a89433f8fba3df2192d1e90c850c2628688fc85fb0aec9b34003890210f428b82fd000612a2173c5df08260b9c1f742fb806207ba108d34b015a00aa0e4c20d2d5905ee8cc830882af1844081c4bb23e100de38b849880475f8c3df4015802a1c7c2c38022802b00540268e351c6200dc08180730926134c011856502ae304c09982652fd216dc161892282af00dc081807309a60e8c28d8325013612c2081c037002a01347b3810304ca3e740ab8023074630f4240812125223be20abc265041a177c1f884b50e5a0504ac482110bf613b41988333058a0e0a081c015009a3d9c01b8f7b00a6521c15e815702060e8a001c85d000660ba0abcf7b0bbe0fc425a809b03ee052c46988e911ba21b446b410383ee040a06ac1271ecd00de00a804d1f76013400a81571ef5005600a80d5009a55a48694015802a05ec01b80d5009a0fc42ef8473094e400206ac01502f601d40e4809b0bbe0fc41cc83bd11e212d417d80d502be380a17dc031009a513c06a9014839300540bd80750bbe193404d85650cba158c2f94037809a00540bd83f10bbe1cf425a906501aa21ac7ef4015809a177c01b8f1d0e7a411c0e483f1096a419400a906701aa3f7cac8811d1575005602680370392005482341c9806e013478e802d28c60e8a00ac3f1009a00dc78e85930aca4f2c0fa8407002a558a01bc04d006e4fdc7984037889a0e8c03a804d0732027c17d803703920f0406a9017023a50f456685450282197419f42fb80ea027c016844d07460fc41cc85df05f60f1402688f1275e178a17dc3f10bbe19342b2861305f61cb42f9c36d0be517be13994ec8393013498f93e90f6e07d410185f90e5a014a01bc03707e201342ef85eb0c3e164c3268d2d00a6080c0e445e3896a434a226cedd009a4fe4798417b87460134226817b208d113601183a3009a4f7409785650b46014a0edc1db26b10e8e011804d07461c7c7dc43a3809a418c026844c8393558c994870d21561efc3e181c90d2620e43dc93ef07464af22e1c3d70c250f9627785a0862f141c7e14023809a008c1f29062804701341f29047062e008c0bdc17b300e014a0bdc04d02f604ac7ef982924a10c5e01e8407009a3144029812d285a04c47ef82bd02960c5a12cc54104b115ce04e90ba8adf054cae843e587ca01342b790d127ee008a2b7c3e5004604ac9ee444da7ee4342202cd5724350f96026840527d6014c1b483e4880b31442024441841a0994acf4405809a014c1b683e486330c641a595cd04510f960fb85f4871331449e24365a3d20e921b0c0a9014e1262123c145011301cc123404f8ef653b2011c04d1f7a3dec7ce80231df2072c01793fd1bb1008e0268f9d1f723ef47bd808907ca014c0268e331c5e00f4203838922a217d43e687cf06c20dac1b2882f009e20f47e184412afe131c19285730ade008c7dd43fb8bde45421f2c09b0732083411fc3bd161502260268f7b0112013404d8f7b1f720e640fa85df007a101c20281c703ae454410d87d30f9e499441e84c70ada08fc1d283d308264efc7dd85310a122dea1d2d83f0c8908fe327823f06e63f0a136c4bb04da1cca1a1c64f00e2083c1a18d37082614c21cec0c5303e170a1a1cd3f1a6a2c248f98605097647c403181aa866f34d40318b08851f07dc831421583ee411a075c28123d229c2044c1f700a501460fc8836809b0cdc044804d167a3c62026c051116a57a402697a500620fec45a95172d3a21343499175107245f426381b304024fba028c04d00a202241fd85d9042a3c92028c05101d617ac026803107f622d4a8b969d109a1a4c8ba883922fa131c0d9948f27dd03ae04487071fe63c9a028c28f009a0fc42f580890c3e0144bd281f501d631bc791405180a2022404c828f0732164c38383c111e2134c78b844d1e410a3e147833790e60132147c089051e3ccc026808927ee3c7a147c0890e120cdc78c4089851e022402683fb07120d0c08d811d04025e947ed92a1014e4e3c4274343809a0144b3c9515183201ea147c04d168e0226147804d0112046c395904f00624a8cbd2882f03ea3c3c81e4089851e022402683fb0e161c44827428f8e560a3c0f085650b6e2aa402681290e560a3c0f085650b6e0d0a147c72b051e2aa4044804d07f60e7482694e50002321a1cec39d0099)))) (q (q (ReplayFast.packedGroup 6 0x4442a184110bbe323407b87ff239a05747b080a515962b24469801d05b20e423ffc26304d6027c1bf8073014e4fc49cd801d292e045c114828d26c20564298883101562b043a0925902520c5a3a0c531013e1d045a78239161d03de08880531f3214a407b8f610a6a2b4a07bc0531f3214a4131826b06fe01cc05393f12736045c146936102b214c48e840bd813e02dc327837f0822177c07b8d57017a006400b9501008e323430491c7146e50ac1ce80c1028a14d42718497021a032c28687ff0e5747447cc40bd81ee355c04f80b70c9e04442a184110bbe02f464683710236051403980a7089e4e6c8e3839d086e11cc29888130e5520c6beb8b908e5714c404f8053300a216c58744738a6a1cac2394371813e0dfc1b88827859a473433384fd814e044a1b8d66704ab3d841b68aca817b03dc3de8d57013e02dc327837f0bbe05940ae8073014e11cc9cd844f0c0a471c11484710a6a250c40c80bd15523e64294810f969e2c8c11a8b0e81ef027c05b864f06fe177c0d581a70c12181c0128021031250ac087833509fa051408680f708e62064298980515523e645a78b43166a2dfc1b882552cba58f227ec2730506209a087d42b0c9e044420885df191a043c1e38535013e0dfc20885df09fa0514086847310321ec6418805289fb13f4b3387b0821f043c6c080db23191d4e1b58b52842b1a7c9f187a0816f10442ef821514e202dc431809b10ea0ea413d88290a86051405388690ea6199c3bf96e52cda0f5c29786130d321c6c92748758822177c13d88290086150c034806b028a02c40398869089e199ca6f877f2dc91ffe286887f05dd08564318043016e177c10a80b501721ffc3d945c38b8621d416f885b00a50b7e43b82df2af121de59682eb167d216e5548be9294a216a43ac2d710d9170e0fa8477163221b210ac863008602dc20885df1bb6051403980a701121f949cd87d7042a170a3d9c09b00cd0bbe1778feb1b390bbe3d982ef05c636323d9cd7b05ba360a2e1c14500e61f9405384110bbe376c2a191af0efe170a10ac0b710c6051403987e50822177c6ed80a72736010c04487d7017610dc08d89430136019c0ee87ab08ee5bb40ac852f10ea1ecc29282d7042a49442878fba90eb14bc02988718a4a2dea436c05317d20ff4a528bdb1f1d21ae1e38b5a90d320a46ed97ab05921dfa3a9c1450bbe20a46ed87530c8e0d442e1d7ab2dca1a8c2e147538bbe1d349b087532dca21fc2e1486381325eca42dc1f91f1d216676982290c8d20c65f48f990a222d7a412c81500a520665cb8b3b05ba0bbc5964815904a2fa2250c7a90e8e4f8a068d15726fd02f6029836d16122cbc16f8b3e816f10442ef8ddb0a860344125826b016e29c441484a1102a029c05480b30d021d4c021809b1ec202f4a00819b07521854a6f84ff0e1e14bca99481581a2092c20885df1bb6128402180b7105229c4135854302261ffc05ecf6101791ffe0c8819b00560f6c30b40bd8136589c021806b00ce0ea405e9210894302dc2ef8411105203441358ddb0a86027c25080a71055128604f824b022620aa05bc0d10822177c6ed84a10ffe02da06ac0d500a51ffe131824b27ce09ac0c887ab033603c4b8d861707b602942ab8802816f026c05b47ef9032191a3c9c28d078e0eaa250c5df082203441258263035a027c05b41ad8f7a12840f240b781a2098c12584110bbe376c2a185eb0c3e1e4c05280a7016e0a347b08acf035a162456a8ad70d2660249f7479384c6092c9f38591032a1e4c4154591811200ac7b088d281a320542ef84110b221ffc0218053013620c4068806526fe1fbc05392eb15991fbe06387ef0c2618541ed844e81a3014c2ef80c908e22ee48d792eb0d461dfc56380d115911ffe2088d570ffd205620885df1bb6205440bc81703ae0774c018c151037010c40d4817ae4e069c012818901824d6ca1a48158b22104440b87ff83564d5c0d381f52e9e0f1c21b87ff2a7a3ef485590d48b23104440a827305020a0c413809b1062216430a81a9004a5d3c06087ef00ca164242cc411102a0a0c1408273104e010c04d8831031e20fe044882a8ab32b1c5648add1596248436e8558907734c47cc4837882220a43ab87ea9063177c41481a72e9e46bc3bf966710573d8456c482986b60d5c323482783ca069c012955e8943459c2504127904e049c7e54827825e048c81348258f523e642888de890471a8c8ee481580b210442ef8ddb102a205c02187ab1037029473d80f101b6039240bc09f15b23d84b3180a701824e6c8e3481580b210442ef8ddb26ae069c01281892e9e46bc3bf87b12cce30e408b83c70fd310849bf47b19ec220543d887e8902b036c14687b1a6b6027c3d840d5afaa03547dc48138a1a1eca406d43d07263ee4a498fba862f3ee418b8fba82274fc40894807a35e086610c87d290075b7407247ffa8d61f4a3fcc60b241612ec3f8c02103451fbe35196dc8fdb37ac6f387691b4d049e0938f728fd7104432083a909fd11d65c98bef08ea2fd23f4c28d27ce39ec1d99255078d1f4e1e383b28aab1f4c69985551b0a0b7c6c747dbadba4dfa128c0a70f2609448d780c685f31f6c17c8d8b05d636aa17cc2f905e6360a3edcd2b1aa60bbc69b47d7a65a572c95747c98f920ff420b88570fce06023e4c7c90301) (q (ReplayFast.packedGroup 6 0x15a42a1942b0b6214b416f42519ec20bcc56e8acb13b22b6a10cc0c7078e03041d591c70346006c3ed40e588ae0392083c1070bbe10440ea92b505d6007433e82f704a20b740d1801b00420862128c25105d6177c20881070cfa0bdc05a81d51bb60074a7783db0f46094417585df0822041c33e82f7016a075495a8ddb003a150c1314361962a2c141718b06816b02d4b8542638346031400d880682134d8442c4107813209440838263017202fc00e85690da621aa083c10705d619f41288543003a15a420885df1bb6182c172410785d6041c2aa94ef07b65b7c12885df02120512083c2eb29de0f6cb6f809904a2007420885df0e56041c27894ef07b65b7c2ef8109814e042427e410780a6046c20885df1bb600742b496e5028a20a4083939b06c2170c2978437102a2f741ce4361a46a1a2a10cc4110bbe376c2b485430c1615742dc84bb06c2086406242eb84a210442ef8ddb003a15a42a2854303ea183c38682e58ec60512128c2eb04a20b7613185df082207541bd4251803a0bac0cf88030cfa094404c82dd245a11cc16cc2d909620bc41728b3e89632c1c16d8b0885b32b2456182d915950b7600e82eb033e200c33e8251013210442ef84f108e652ac5648acb05ba2b72239c81715510bae401867d0822177c6ed801d0a860bac17b81a30036201cba742f79aae0ab40d642eb803a200c33e80990822177c6ed82eb0c160bdcae3870f09761b8c3fc963508e50bde05480c7078e10ac478855c85d70074401809909621cac17b879b15960bac563472b95521cac8f5881796a62c4411c8b008963200c04c801d0cfa094420885df0bd61d7c27884b084a310442ef8ddb0ad2150c9f88250902720643954803803a150c2b484110bbe376c307854503ea1c343b18099105512c65a98b45166e12c45c4476380e61d8a386c0591d7a38c43868e1284b706fc12d446b80861044318846b07711ffe5a98b870ed22e2a12dcf9904b61e6e58497b516290bce5658add05e62b0a395cf990dbb2e245c3876f16a510b65a18b4f05ba2dfa1b8cb090ede2c5216fcaa91f32601421683708207181c302810303550b263bf86ef05923b4c33742d785be0b5a356c3ab0f351a763d287a90e9a4b822e1c05310b621b22d9c5df1bb61c6c38793f10efe5f722acc41f00a5155e6cf82351ad5148e28e85111f8a5e6c86e44fd88224e6c08c93610efe191c164822889e34d84b1b91cc89631b740134473a37e2374913825a875f0ebc5e7442783664fba0dfcb91037e48e45aa43719aa635443b78d36846335d41188d7686b734346068d0a859b010c2088631234e0ee2148c41108a6123c1dc863109fd096e05581f71f3106460298f990a460952086c4912ea50376208863109e102f640c82cc816f2da45b3876116d5007600e8043017a02dc0a280b9011206443d940b781ba02dc088801d0822010c07b864f017a09ac2a1810d04d6104402180f706a6026c21340dd816e044400e8411008603dc05e826301ba051405c80890322026c9d542559b5a58ac6f687651b510376208801d008603dc05b864f017a09ac088854301ba043604d825481ef1af4b6c40dd8bbe044406e8f6104c6026c0ae88d32fca06442ab40dd84c601cc053939b008e0a3461c971a817b007402180b70c9e0dfc20885df008e02f4141827301ee026c29a88c501ba051403980a704b6113c1489361021a4d5427d86050a1a20c417c8f988523051429a96e52cda125c24a96bd08ba21fc927425b80e6010c08885430356019c3048607017650ac35693f081bb14d41bf835b1ec22b545638acb15a62b6c148869504b61dcc06e435b814e33fc28684b081ef02f405b864f06fe177c1ad835301ee05146c0807302b64d5404d85310c1218140d582ef903246dc166c8311f3103de05e835306b6177c023801d016e193c1bf81110a8603dc7b082cd013646dc29a8adb159631d441d42cd86a60d6c13980430c9e10442f581ab034e14d446286090c0e0094010942b018210841d980611062156207bc35306b60dfc053837102b6031c34e809b0a621434c1b872a817b177c023801d008602dc327837f0222205c08d814500e6029c044939b0fae02ec05e84730a6203dc22787ab100646bc35182cd2d7a5b9207bc437035646bc28681f50c0e0b34177886c817b02dc088801d0bbe011c40b814500e6029c9cd804301121f5c21b811b0c9e0dfc4a18d8126aa18240d581dd0f561e6c0ac80630b85011e2088c8c803b02dc32781110a8610442ef809f017a09ac131801d002e011c0f292f7191a1824a1593f1061a0514213401d816e193c05e889d04d6027c1bf81110a8603dc1428d570ffe09540a280b5017e01cc2d997ab003a0b24b5b868128aa204a12ac37f09fa09523ffc0f71aae0a1405b864f017a2274135809f06fe04442a185df06b60d4c21381451b0202d4039815b26aa007429886050ffd109e1bf825506e3029c9f8811681ef02f4131809f016e04442a180f70f7a06440cd81e501120e4414481b7028a05747b08ac5104e301a07bc0b70c9e02f444e826304d6027c1bf81110a8610442ef80f7191a0dc40a280b5017201cc2d9939b2f5600741468891084e204e29a87ff8a1a20c43a080aa81ef193c44e82630222104407b8145016a01cc9cd96a90fa503de04f864f06fe) (ReplayFast.packedGroup 6 0x23b4114922901550c262b485df04a324241f241ad808a00741eb80b5074206b40e48381069a22b20e4c2ad039106b605a801d049e011494283d7041a06b43028251060e355c2db4251882209dc139825f2a025ac43188b712d4a05720d6c01d041a02d41278045250a0f5c2a184110bbe185439487170d02114c27b882904a206b42db4251808a1044942801d049e02d410686150e52150c38b868108a60942183c41127ce0c1c27b80dd09e90c1e22c879285cf22748db81aa84a3097ca8087d2818b2d445c18b76816b0fd404f86012f65011600e820d016a4efc296801d18a2011400e820d016a4efc20885df049e031430d871706362fe418381aa818b00741278045041a02d49df85430822177c2b480c50e2e17fc18d8bf91bb60bdc0d186410d02006c010824d0fa5031600e820d016a4efc0228569049e10442ef82e7018a50ac634826504a20c1e15682e885cf026400e820d016a4efc022856918e20b5430f8307061250ac634850d04332e045be8b0f16862dfc60d8685207602aa062c01f04ca0862022c01d041a02d49df852d016a0dc400e820d0bbe031430b861b02221c5c02285df26aa00846f140c5803a083405a93bf06e20b9c20885df073a101438b85ff093260f4219842b0b1215cc0558265018a471c28c8740880b0074628801d041a02d41b882e7073a4efc04c8265065a1bcc552815f093210bc577912b227a3f4471f90ec873b007410680b5277e02ac2ef9355004201c404c88ed11ba573c202922886e3007410685430bbe01cca158047092a125c12793f12b8e1e3a127c20d049e09c413e81e52b9d0b9e00e820d016a4efc2ef82e70c2e186c08887290e2e0dc41ce942b008b1264338842f078e01121d7d30d2fae47443b98b8e808b4dfca80804525ee097c6ab9256873b008453f81a51aae53b2173c01d041a02d49df84110bbe0ebc2ff839d285660f42ff820d0bbe15cc173921f04e61096b51885885cf02643ff94ed0c7e355c12d82e716f50ebe00e8c51013e0f1c1d1cb6916be1dc45a4439dac6a28aa0b1c021175e058a1b8c89d248606aa17cc51d0a2207e47e242f39bbe379c2378be485d70dc458942e99aae1ef40f29167036e192a173c2e70a0e147483242e7a0de1444831402b8e8e1d34ae393e7005602b421883a284b72c0412d8b1085cb08d4592425b84662c92123c5132b8106465c38b8b0ec22e2205ac3d7003a08342ef8265032202d408886010c0a16dcb2d80470f7a355c0c4828d238e0ab4acf9787065902d600e8265041a150c20885df1bb602d439487170c1616dcb7395010d021d642148be7088102d61e3801d041a10442ef8ddb04ca0eac33e80b503aa0bdcae7801b0766091c99682af01b20a32123c411003a08342ef86150cfa02d417b95cf00360ecc2b496dc816b0074106861507560994208832d016a1ef451b91c7048e00640548738848f0f6c20885df08b614bc3d48aa5075e190205ac01d04ca0834196824707ae064430a83ab0822177c05a95cf00360ecc12d95070a5e1ea4136caa52ca6191a12dc56907ea5b746194247803a0f5c0c88265041a096c19883330692091c30085b72cb60b4c3de82ad031219ba123c24704b70074132820d0e52182cb2d80250431091e20885df003a099410696cd0c2a0ccc2b482f704a1064620881332fd252241e396cb076238a4356401d8a8610442ef801d00e20fd48e2820f2856096c0218b3901ee0644173848f09de1decae386810b4a09ac351810300be567a0c8c01d04b6471459c804307ea01c4a15820f285a10443ba830d02be09b412394ef2aae11ac620837f0a620b9403180b50a1a064426682f885cb104402180f72bb20eac749863306ba50d405942478822010c07b942b0976041cae38199048e10bc030937e84db083c1fa80710bbe1694136861685bf18dc2ab42dd84e61b4a12dd8490039041e208804301ee1f9401582e9285502ce208804301ee01b49bf819301c61eaa00ec1070136007405984110086177c0ea819786f64ad49f240b38c9e0dfa00ec107008600740cb819f0332026c03380b9016616420cbc107003a15a42a1825b05ba041c00e804304b6026c0cb95cd0ad2150c2ef81450822010c07b80730112029c3f2819310d2019c05d87d685bb18040938144848f010c2b480a9018a10acb6e855d0766008403181a2832f065c123425b8822041c02180f7003a15a42a182dd0222193c30186010bfe1d8c22586cf1ec2026c469846b04b50b7600e81071036104402180f70ad20b7404d91a9177203cc29a82df05ca182c90584bb235e007c06342e5ab9a177ca7796df24ee1f0414684f1105222b4608882485bf065c41f42dd820e00742b4854301362ee45ee82d90c16049c41542d98f5210943d041278822010c07b80730fca1d8a083c1070c9e0dfc093426391ba1cf446c823311c10946b858218824f177c023801d020e049c30081110ad2150c1724127803a041c2ff864f0132049c35b86b9037e02ac70c8ed91dd2476c72141278132007408385ff0c02180c32781110ad2150c3b18127003e02a4a1595c70dda098c44e825084c75c2c8f5825a824f150c00e8569020e18040888763013217fc301864f0432227413182d905e64d840df812684c717fc3278f99243217fc3278f99037e067c30086030222))) (q (ReplayFast.packedGroup 6 0x104435b86b901ee06fc0198ee52fd63b62023cbf9008b075442c402b850a00aa01bc54304e20a9499c87f1096d00ae20885df051208a46dd401d8a8610442ef801d041a011402180f700560e84b7380370a6a0b9c02381c907020d3c1a681d5020e0e9c1488788808f0e8429a820d2dce104402180f70a86011c3ab810701b21a0422995fe81b308341338729065a0d4c1d34047808e0e8429a85b703ba0834b7388b70822010c07b8543051a116416083b300ca036439487170d02123c05680e509ea48d416686b50a4e02ac0d682e5060d0366b5e929d0c29011e02385b6806f007401583a1041a14c42868037039203642db8cf307022c8c1a48b0f03ce2d0a06cc5df003a00ac01b809b285a0c842d24037803a00ac1d0850d0a6201140b18037050608640238b7d01b20194b3e845d085203ea06cc01d00560e842868531008a08645af804780860834031805f26fe011c21780d901ba1814a1580712801037602185df0c2e0fd4a004047841a5b9c208804301ee150c02380d98bbe169404d403782c6007401583a10a1a14c4022820d2dce22dc208804301ee150c2ef85eb0c3e08643d5803701b20ecc1dc806501ba1ca438b8681015a0394919810f26aa18145bd410f892a057a06ec61501ba18cc08780aa81b3010c06c8069075208a45bc8b7d16ee2c8c0d985950d0e4fba01bc20d2dce104402180f70f56177c031937f08ae026c03883f526de169401b942a8433007401585b682c70074106802b07420b9a083c5df0e2e0b1408640fb96fa0e6455a40dd8c2a18c412a40b385f207e418b402b8822011402180f7003a083401593bf016614d4127819f03ba075c06e838104f60d3c1a6839d09f5037610693bf0ad2104402180f70a86177c0b1839d26aa01c404d82510bfe0374196825f06e102ce02285690056007410693bf05aa10442ef861f0a6202cc638850d020e07740c98cf307020d241a781d50c9617fc10c81d703ba010c8e2853901f60eca083c01d041a00ac9df850d0ad202cc638853105aa10442ef861f020e0d241a781d50bfe314410cc09b043105ce0a9814b2009049e6658cc90ec2331a083c01d041a0114bf3802b277e15a40598c710a62104402180f7057e0e04b0882af004250ac08395c7085e10ac45141078cee46bcab640b3803a083401593bf0a62011402180b3033e064c093824d020e007c03892330136587446b817311d9093638b82c50659049e1068193277e14c420885df0a1a049c38b85ff2d461fbc0834127841a4efc8f5819303ae067c1968aa5024e28cc0388a23138a02ac04d82292451058e0888b3924d21f92059c01d041a00ac9df85310a860114208804301ee177cbf391a90a1a02cc0b187170bfe571c538826d145650ac126842b0766228c0308b7a84db0ec40554163803a0834022802b277e02cc286853129de058cb828411003a083401593bf28560114a77846b23525f9c298804301ee150c2ef8351058a192cae3824d0856314404d924e816710442ef80b30bfe109212fc2c52b8d093e10685df2fce0e749aa80212b9d049ea1586f3020d02ce2a18569024e09940594163938a288c4d18163080902ce10681a3065a008416986f3285500ae2b48411008a010c07b85df07b60f5c300860b24ee00ac12f8c7b0a6a1d2c769824f0da60b640ea82b3016648d43f5425f808a00ac30586010ad2007420885df049e1b4c12f81d524c60e0212fc04324ee182c30083d707b6104407b820d0bbe097c136819f08b60cb405480a52b8e0b143d5426d8822010c07b806b00ce20dcb5384592b41097e1fa809a849f0074022804324ee182c1fa841101ee083413a827303ba584412f824f055e1eca127c32d06661f5c0999786805714bc2b4826d008a1b4c2ef84110c02093c0ea835f008649dc30583f507ae0f6c2a280f707021e7c0158747004a06240cc95c7051a115c21a84371036495408d814705721494406850f21a50ae63e4880d21a2434c42f93b484db18041278569008a0074106961104be0ac41bc82af0a62143499696dd05e5093e2978569049e007402286d30c161804208820d0bbe1ea415c819f03ae09b419642b98ad2093c00e80450da6180430587a9008649dc1fa841101ee08342ef82b904ca03c4ae6832d051a2a94b1b42b9808a010c3d9424f8a5e011400e860b041a097c196827304ea09dc02192770c02104407b824f05710ec66d38d4f0472342215cc045003a097c0ee91a901e60ae2127c7a50d3a1bbcb7982d2816b177c6ed8615008f1ca463e4045803a01141d08046808b011400e80b50ae6093c04c8411078e0ec4478839d2855101611c80aa861320a43ab84fe808f14d4023430795562c4c2378b0c835b2d345aa846f1561011e022801d041a150c2ef81ad060e185c30d81110e521c5c06e80470d0103762088453091e13dc9aa84f5002e0372183c01d041a06b49df80450ae6093c1838099061210141c08285069a0e74456440589c6083420885df04f20ab4925839d09f64d5431b8262861315a410685430822177c17b861907ca0c6c3f84307808a06b4271801d041a4efc127809f080a0c2430e85ff0bbe0e749aa830702c623744768281115a02ac91a92288613150c04c8308880b150c2ef827904ea09cc04c83090bfe0dc41cec48f17310dc69aa816311ba) (q (ReplayFast.packedGroup 6 0x38c1ad82331aa635543b08d5081c7018c07142678df6415212fc50d2206433c8899343131d0956015850d0bbe1694298801d23520ef46e18d9f0ede3702015c02b041a07d400e8015013607940d6816100b60dac12a870106fe2d5a12ad0f9218a5e6c7d6424f80a63e2c2b5855880b741547bc9725208901067cd812f218900ae01585df2d56185405e801d002a026c0208aa50c62016c1bf8d990b6d09362ca842680b7092c44e85310a1a38dc0834041802a0074b5588b7099e093402d80b3113a0102126c015003a14c42868107169e2e043b28b7e84971554710908d00a63e2c01b979a835b148cc028fab21f6430c95990f88167177c0d49223071d016e2ef940325ee11fca9d864a806f092c55481f91f1500ae00e80150bbe15a404d803703ea08343078603033a07940d68545037600ac1b58b53160231c46e691e917090106298850d1836041a01bc09b017a007412686b9006e31a41a78041043208a4a77846d1086098a020c28704ea075cae6805b275500de00a801d0a8a15a455280370bbe01040e581bb05d602cc2988e36808300742b080410432075cb6b424d802a007404d85df019646a40e583bd016d01b61de806c843347a410c406daa7e01b415292f4849707dc0fe8f788083010449282198bbe0f4c30083a483df00741de41e7a0aa3de482b8e3f2089072e8818fb7089a433a0ddd0551ef21134822410f83763662083d10322163edc71f90ce809f10c402740cb8bbe0f4c3008b9e817b00742ef85eb0c3e02f41f883c13092072c309861b03ce041c31886370c6a2d845b480cb0d1a066c08740cb87822d844788b310d2a032c6ab810e820f079c00a801d017a0f04c2483f10bbe072c30d81f503ca02dc0f3889d237200741e0810683cf612404c41e5a2063edc867979d2225072e2b48561003a02f41e083f1002a17ac04c88f103661ae499c846d012d06ce04c81af113a31c401341af816e440c7db8f49222e476c05541ad9f62441c88690c9256642820cbcf2f2192072c82241679f1642ac8464163854e0ba20b0c0531f162fa4bce908c829b014c7c5909f211a1d24795410f96c2088c58e81af2e8a2d8a083c5eb004f2da45988b6b16921b643b2802681f723c405b80e598d211b2071cdc51b861d846e040dd8782025a05ed849003a0f0404c80d8806f2274638803701790366298850d16bd02f6196802a809f038c2314037913a31c42aa402b80a63e2c84f8be9211a00c4b26401d8bbe104400e864d0b0229c4015803704fa34ba01bc4110b023a64371864d0bbe29c46ed85650a8600dc160874b267e171ca03869926ae339c34040378c9a10442ef858114e23a646ed85652706150ca76804f18e61df4bc584a103be4cfc22b84e88057007432685df0aca1c7c1ee861307e200ac02c8ebd1c624b9c762402b803a19342ef85650c260f6c20885811d3229c46ed854300560b043a58751267e171ca03958326ae0ee4229939b0d9100ae00e864d0bbe159430983db082216041d2895723aa4e6a00ec015003a2f1401580bd0e5a00dc02c883513663af472a821b05f6014a01bc01d006e134c01580bd08221c54393801f090e010c07b85430d02110c9d240bd803a00dc269802b178a126c00a85eb017a092c138827b04fa19b402c883513663af472a821b04521b4c765803113d6279c4eb86c103de1a143619542817b007401b8bc5017a208414a925f0d1502f600e803709a601c404d89110bbe02f4b1a88ed121a1dbc342829d01560db424d85eb05aa08342b1954311ba239411c819f11b100de015801d178a00dc13f827b04fa016441a87e51d92395410d8167045225ba01bc01d006e0364390872d06fd036601b802b0086007420885df017a193c84d81d5041e083404d8196817b1044015804301ee00742a185df0c3e0dfc16a820d0ac6587cac4856918824ce425b80210e7a026cb088911121a23741c088f90d0a0d2448a878b11d100de05e8071006e193c9344037817a0fac0388037003a026c06e40bd806e1044015804301ee00745e283f10a86177c990935509161224ae3865d0c2611ac1f8848b008603dc24495c70c360c342d29339013614cc05e819b05dd02f6299848b008603dc24495c70b4a026c18680d904d602f206cc48b008603dc24495c7113a2314b3d81a704ea09cc3eb4037882200ac02180f7003a2f141f8849b0a86177c30f82d5041a158c396961f277e56242b48c41267212dc0af809b11da2374486891112ea485c34280ab17a648a431b89148057007401584d300e202643ae402b803a177c015803704e209ec0888e0906f500de00e85430822177c01b864f0cba376c06c4037803a00ac20885df06fe0834b0f9589013e039401b8279180a36ea01bc5df06fe158c2b4820d0a864ce401b84b7180a098a072c2bf1aae0ab48b38d98805700745e2802b04fe09c413d827d1c7a016441a8e131d9239540b081e5013e3b2c0e5814d15c100ae00e85430056193c32e87211012036604e85692672242425b402b803a0fc42a184110bbe036401580fb01ca4c8207dc01d178a036401585430bbe03ec2d2809f01ba4ce41868533078e1ec4135881881bb037425b40fb8056150c2b49339096e0396038809b01bb0db447640d9803a150c2ef85630e5a587c2b4809f01b24ce43ae84b681b3) (ReplayFast.packedGroup 6 0x2de45be82570a6e16541e5857681d737046cf87691411038e8f181c70782355c04c94ed16ce2d245b587692206433c7238f4880d74f4c2ef81a90a820e92027c015003a19e400b804f0c0e01ac8e2809d29ae038a072c36b1a7a1d9c6a040e38056005400e8679002e013c30381ab00d650b437b8071064e046c298850d020618e406980e30686335c11b8d1c81c733840e88cfa81a7415482c85bf20ad032e87e910d0b7e441a05ec3c11a86351c3b98d3480d700ac00a801d0cf2005c0278607035622740d28541017a00dc0f2816100d63364065836b01c5032e69c859719a902f601585b6809f177c015806d009d025e399852d0a1a1b8c3f6406d87ea6102027c04f0056007400a80dd00be07d410681e502c201ac071836b1b5e36c42cd8cfc80d743f488690c91f621004b71405f8bbe4f4c30b940325ee0f6c45b847f0749013e00a801d0cf2590400b402b8bbe005400e8679002e17fc30585610ad200ac0d0809b04a100ae00a801d0cf2005c2ff860d0a8a01b403591e30326067c05e809700e24714a16805700c6017c22d802b009e12e45e740978136025c55282d7006e058205ec01d00d6005433c801700da17fc39685310a1a00ac03190bb016d01ae00e80150cf2005c2ff860d0ad2177c03580bd0196034c07583e329ae02f42ff860d0ad2151404d8097045e096c01b80ab01c703ec02d40d3802a007433c80170ad218342ff806b017a032c2a294ed29ae025e04d87ff219e3e6405580971f6d032e39985310a1a1b8c3f6826c817b17fc39685310a1a314405bc09b16f5025e10187ac80db00741e080150cf2005c2ff809d16c901ae90f859f04ea09cca7685dc805714c42868dbe804f02a4ae340178bbe00ac2098017004e193c3a58044804f005c2ef802700d6186c106837e80d7009c00b802b082600742ef806d0c0601ac05e92150136043c131406d8bbe18641068dcd06c9009e00e83bd003a00ac2098017004e0f6c03680970c120fd42ef837f0136227c12c8d98812f177c0ea86151e220834424806e80db0f6c013801700560074065860f0d721d5c3a895c7043208440cc80d300d9009e00b802b003a00542ef91b9078a025c01385a5013223c405b84d5035d025e07183f5003a0f1400b91b9002a17ac30f809701322d9c5b081af0d0e18dc3188b1d049a2d8a071c01d0c02038a05bcb6916be2d9c3b681ca804f007401585610ad20f040d981a1012d005e0158413003a177c00b864f0e961e943d08b9f1da6190429596270b1e19a47428bdd17be561200bc1ef002a00742ef80170b4a009c015819d0396026c0728163016e13541d1419d802a00742ef80170b4a0fc404d81070a6a0e8a0b1ca4d14361dbc5244017803a0ef4015801d002a177c0b186010c0601ac0e580bd002e47ac0cf8a331016092a035c4e30826007400a85df00e2134c1f7839d0e163ad200bc1630c02009c05e8017013601aa05ec02b0826007400a85df07de02f41ce41638ad21584013802b082600742ef8ddb173e03ac3a895c70342058c0ce821107b653ba0d0c5df00e20fd41f241638056104c00e85df01d62e7c6ed80270136099c10681a123524d844094027803a0f1400e80150bbe088c0ee81b30b4a02645a48b69004e2c2c1068609039606ec3b8836b049d009e015801d11e2134c5b48b49082600542ef85eb02c6009c31b8b1d046a079a0b1c89d02c62d9c31b876f163a08d405541b3b09218042b48561003a00ac00a85eb013206ca0eec5df03ba169404b41dd844606740ee4223803a00ac20980150bbe08c42d280970132088c5a48b6911e208e430481cb07de0e8c3b284db16d508e65b081ab1616227411c8b670b36416a118c01d005600542f585610ad208c4300809d238a06ce0d985b111e211b2118c5690ac200ac2ef81dd041e183c04c825083bb53bc1fa8096805700741de802a80df4d5cac181a708fe06241d2402b852200ac2ef864f046201bc30983d303aa376c1ed827103ba083431692b522a50a4600a801d046207d4107820d0056193c2ef806f0c2605841e9865d04e20ef432782910e9a609a148c20f0136193c2ef8ddb041a042440c819b26b107760ee934b08ed09f6140834f06960c92037c01d0462083413881a1033a00540fa820f02c209f404d83bd00de2da459892b505c60d245a0427d802a007411881f5041e08340b081a10bd6026c40c9361077a009a13cc901086909c6118820f0056193c00e80dc8433573410c42318056193c30a955707b6177cb398ddb003a03ac06587472b8e08c4138821183ba064c10887aa84e300741de82310056193c2ef96731bb6185400e955701d60fd404d826780d60aa49a5425f806e351212ac2ab01524d2c26641c18a4a0702118c02b0c9e0074aab80e387ea0372015c02b0b0e038a07dd0550a224162071c0e3041a005400e81f503ca0dfc01580e301360fc42ef8015003a08340fa81bb02c20dac1de8b4881cb22741de91b7235a454a007c00f1ec9038e01583f1002a00742ef81cb01c6026c2ef861b29de13cc00e83bd01f5038e2ef8015003a00ac1f8861b039615a42b094ef013646a40df86b92672486423640bd9c5a3a6c2268eb4805702f400e80150bbe00ac03883f5238a50b410785a50a6253bc2a2850d04be0954279837f26de0c6413380e50462))))) (q (q (q (ReplayFast.packedGroup 6 0x19e436586c710b201b491a80490e1e1e3407a86808093005c2b2871f0c9a5514b729489009d00ae02d801f002e005400e871f0132104c0158049015a1d44326806b0dba47c401b93610f0601ba056c64d1d3216b43ff402b80b6005c38f8099003a1594326802b300201ae00b871f002a007403588a503ea4d84a03881900df3e2c84696c7213d00ae02d80170e3e026400a801d0c9a00ac3ff8049a2063edc8678f492d424e42015c01f0826005c32685df003a159442c82732cb209cc141841307ae0c2422f86d0803f005c38f8099002a00742b2864d0bbe01bc01583f10cba4f2c30981f501661ffca7682830502012400b855f002a007433c85650bbe19341f886130e4e1c5435c8681279602b40c7865d29da0a0c1df84610b8a18f49f6801f145612cc13c40b3a2063edc8678f4901561004ab18035307100ae02d80170e3e005400e814d005602cc05ac0170e3e026400e80b503361e0a05ac01703b2005400e805b0e3e00dc04c85650c9a177c9e983a50b5e2c2a03ec28504520b82013d313004d00ae03e802b00de016c00b8015003a157c2b2864d0cf202cc0ec870f0bbe22449b0877f239e0a0c142821507c64f4c0578049089d02ce03780ad802e1594326801d300100ae03e8015003a005c38f805b029a01bc04c864d00561ffc55286e323e2349a03ec015003a005c38f805b029a01bc04c85650c9a56ac36e802b0f424d8440c819b300101be00b85650c9a177c03781df03b216b41d283d30c2650a403e406f802a007400b871f0132016c35b855f0aca193433c80ad0d3201f432e8715267250a4a03868104ee09ccac18461112210d4259806f0f063e6203ec0ad0d32005400e80170e3e026402d86b70abe193433c88a5029a01f4387878d0d0202cc05a8783015202f488893f1022e02fca0240bda626057c0a28ade816b2244141835308c22bba059c3bf0f0243ea056c0170aca193400e80150e3e026402d85df0c260f4c1f8814d00fa1b2c036852f038210b203ec09900ad01be5bd98050ea603ea036c10909e20a0c164406b802e159438f864d003a0054ad593cb27a60fc44528e990b5600dc585405b802e005400e855f0aca193433c85df041a0f742b183a10e521c5ca6f93d31bb602d41df805b00be505c0ef81d904ca14d4035832b00da4cfc41488ac80db115403680bb179d01ae18a806b17722f5c9c5406d815a515a035c2d32ca6172a02fd4071186077c0d5405b802e15941d085df0ac61c7c04c864d00af14b42868b7a8057440c8858fb7219e1d247a44017803a00ac32783bd002e177c03680bc809f3d84013c14515b1006e7b0814501362b6200bc015003a19e400b802b0e1e1c8432786f70bbe0ad40278071238a50b408d801b00d6612402b802708b5006e0278071003a00ac32780150cf2005c38798490036017c1de805a80d73ad475d85bf1d71017e0278015003a19e400b802b0c9e1c842ef82b5285a046c37b80ca803700741de801d0056005433c80170e1e1adcae380710c1a1c6c16e86b704aa068c369801b1d25013e00e83bd002a007433c80170056193c391860d04bd00ae00a801d0cf2005c015804f285a0c841bf404f802a007433c8017009e1cb41bf802a80b72e7403e8d032b8e02a4067404f8056005400e8679002e01ac209804f018a017c0eb805b0c0e01bc18d8843016501be3039625241222ec8f880b280bf0314209805f0c0e181406e405f8bbe075402f8f1100de00840d340c58826177c30685ff04fa2e7c06287510042482cb088380809f005400e806b082619e400b802b09d6177c1e0809916ce23c40628b61009e2bf415691bf0f7a355c17b82e90e521c5c8b3860509465d942d840c58bbe15842b485ff0c160f92035c09b003a0ef406c405b855a016c106962510920d3c069864280b7177c03593d3063607541be404f832e166c87e8f431f621d24883402b809e016c1fa841300e2005400e8679002e0e7c26983890056083ca168c45035200940d591c51c16612402dc04f002a007433c801700b61cb42698037077a27043038a4480b700741de8015003a19e400b802b009e0314303860501ba478c2ef809b16922d9c02d810681bb104c2ef81ab034a1a94646802103160e7c2c540d3a44a19a433a8732818b00741de80bd81362d92037c20d0bbe055c037405b91e21dcc3b48b5f09aa2daa027c05b041e535c02d942d0236005400e8679002e013c37b80d3018a02f402d850d238a013c0318015003a19e400b86f7285a046c2ef802b00da03140698531041e478c08782df1a8502f6298820f23c615cc6ab94ed0179031688191130b7e442a05ec3c1017a03ac0fb980480b7031400a801d0cf2005c396804f00b607d430381e502c20374071850102c5038e0fa81e50336478c04d83af154a349a02dc015003a00ac0628679002e1cb402791e301c600dc0f2816100b61404081405b87e2177c30b8015003a19e400b872d02c2016c07d80e506d61ae431a8631137a5d94990405b870a016a062c015003a19e400b804f018a07d4106860703ca05840d680dd02c7016c1b58b5300c63682087c06301d5031600a801d0cf2005c02780e3018a00dc0f28161035a040e02d836b066d0316132852d003a005433c8017009e00ac0d4854123c6187c04d850d020e2c3c5a780c5166a) (ReplayFast.packedGroup 6 0x13482c83bb048e5c32065c0b50196034c06a94b12596451c11083bb2c3e07845f48ced06d235b42bd8da081ab59c405940d381660134b38910e819702cc06980b301aa032a06cc2212f2903561dd852f0a4a36fa069c09d019f14bc43840cb809a44142e0910e816b02cc05a8f7f0136412c01880cb2b2a3c82065c04d018a416205ed2cb20f902d605980b512c23f4420096c921d902d605980b51f9e026c05e913921d2032c7ab97e12a7239740b8957b086e06e428086208197013488780c587763fd205ece3f21d102d6059809b016a02f40628fa12d123bf2062c2072f3605c479a40bd87762d9205ac04d0802156c7d740b3816a02ca01cc2070ba208842068cf909a2464c987935f2946583c31281b12b7a00e41a393d0816b031486980b520ca449c7dd8031040e01e43e187b917a244a405e959d1e99031606290652252088488d852f0a3608b46b840c5a0ca434c88d80c501964c547a640cba24e4b2c87d92530f9a1f3c41e882f254e446c86981e121f610f428d823b098e0e4ca4c90150ada151402985c92de60184b8f40c5a1a6449c8328e651f7502f68328fbb25964fdc87d40b5a24e4194b0f8be906d208142ea821b278608f4b7b81470ffa40543fa82fd022902ce8329127224a334486940af8a660262056c1fd187502a6116821b1ad102661bf836d1b4d01061fe8037882e21348ba96868057051ca508172804f0134822401d8406007200fc22d164900768d0956280372044945401780625afa00acb0116a608dc592400f801e005c32685650bbe005437a93e106fd005600b864d0bbe0054209800f008a1d2c1bf874b0c9a177c20981d50aca07241c04015802e1c7c2b2864d001e007c015801d002a00dc2ef979901321df4022867900361c6c2af870f0d02009c1ef80af0081026600f800f002e1594326802b06fd025e4c186f880fb46a4173406f881e0b02036c5e7021901ae1f9868280bf15842f0404f802e542a024c0730a41011e28b8c568057177c10683a10e2e4f4c023401f801e005c2b2871f0c9a005400e85df07ba56ac30981f507a60f5c02291b326c2007c0f085c70b06009c015958300834c2408c402b832a10e4a07401f801e177c00b864d0aca184c1e983dd03aa1bac00f4027804e129a00fc017003a19342b2800f07ba177c30983d3008a46ccc00401b851201f2007c017001e193400d84d30e3e49a200dc015003a005c00f871f001e177c2b28563006e197432681e1298e157c33c801b0b8e010403993ed0c7a00aa020c67907e2184c39387150d024ce42b18037094e017c855843700821d6c015404185061184a02402b81361ffc0f2401b802e15942ef864d07e2184c32e804f0bde50a2007c0170aca193400f81e1298e157c38f8015003a19e42ef802b074200dc00784130e961a2c7698859246a594c00d87a10d3e085404d871b091e01241c896e51ec2184446985a080371a2c20980170aca0e8432694c70abe005400e86790bbe1b1c020810d0036012434040418f1a1c3c8cb874e8037005c2b283a10e3e193400d400f802a007400b801f0e3e159401583a1006e19340f094c70abe19e42ef800f0b8e01ac3a393610c7a01b437b871b00821a04013807322224fc42d980af07de10d430893cc804f4b4c01b802700be5b1c87c850b2209017e01b805e80db005c015864d001e0b62035c0170c9a003c015852f0f4d009e01b805f2ac6262c3df90fb201e03549ae400f802e19342b2801f03c200aca63855f002a007433c85df0d961b1c01385ab001e1d343a387770d02184c1e983db00d61912007c0170d8e1b2c00a801d0e3e15941d080370c9a0784a63855f0cf2177c74c864307a60f7c1f193d30c26167432486f70d020104035828306ae118405494052f5610dc855800f02cd01ae114934b050e02a424f40278056005c36386cb0c9a159400f81e10742531c2af871f002a007433c806d05061d34230806b0e1e1a0401393f1015e10d4a4b80bb017e454a013c015003a005c326871f003e07842b2802b074219e4a6386cb00da1d34141846100d61e3404d8f61004e05140af84f88083430c8628f9b211a431c020817b00f501b69a5805a80d7005c32698270055017e0078f8a809302bc434402b802a007400b871f0aca193400f81e1298e157c33c802b0b9a171c2c18049006e017c035806d152a01bc41186e30eae47c43eb81a680df2a54209801d002e15940f0864d0b9a177c42c87ff05060184952830909224f148f8958480db005400e80170e3e19340158049006e01ac04d86dc80d7442c7db96c7219d017e286852d00be2dec3f68de900c21b8ca768097278a0a0c335956c80bf440c7db83c9219d012600b85650b46007a015c0170aca193400f81e10e3e177c0158049114a184c1e9940726ae069c0c483a50b56016e04d917a8093005c00f85650c9a0124027c69903c2501c368922f04ea09cc8a982290b56190a007cfaf001e3de2024c017003e07842b2864d0bbe184c1e98e9910b216ac13980492e265fba024c0170e3e026a015c5650c9a083402f83dc803f005c38f801d0132007c01582cb09a500ae00b864d003e00ac00e83bf0aca17340ef841300b6005438f85df006e01b405a806e8057007c20985df002e1934015874b1da61a2c6ed805b0e3e026400a801d0abe)) (q (ReplayFast.packedGroup 6 0x7ec81e8c62821b508419c80c28213196c007865880731f1c01c87be820b226c554401f917e007a059c04d1f69010655b8b7308de11a45c3964f16dd009e110840d0bb607e41e692810f9a058200bc0b300b6005c013804120d2413c0a983872a9a5fac427884d0012074c3ec91751fce553c241810503d25b4a020d07320d24d9482740278166016c00b8109004e3c943c39068804f41a47c1851307fa413c2048fe7091a26e421b801b826a064a00bc01b00b6009c82480b3002e04940e98fdb09060ff4aa6800dafd6213c00694a6804f02cc02d801700360494013804129620e1c0a980b503a6057c08683bb196d04361fe86531fc9010602080b520e20eec0864125a0c6102c0e98fdf09060494b0f8052824b411c1c383d08083144c0204027824a009c1c383fd009a553482b884f03a65d5c7ee4125a0c6053c24181d31fbd006e059805b02e6126c297847d00361414a98819f20a210440a9850508fa2234bf5884d001a03eca9a401ba08e4c5478e8153081610f41c3847d024a41ac96590670a9a006a0b9c47d029e01349b29044829f52b482a4125976603ae3ea945a819f102c284847d2b66033c42e85d12165033e0a9847d2b6604b442e886722ea211c85987e726a2053c04984d90ba6060401d9505068a0d9a01bd37b20e9006e2ea838a802f016c05980eb07fa005c289801b006e3bc200dcf77009a3de404d8b65016a0eec7c04017816603ac00d805b019e142c00b841d109e4c9cbdc8f192a2a564409d8986802f142c00b804180823c7a067c0b300b6006c075809b019e0494062817307fa1764204813b1fc9049602683fd208a144c4dc8409086e5b0c7ee40178a0a005c78c802d006a049481997d91fb5040e0268f7881d702cc02d801b1ef6026c0759047081204ec7ef40eb9ef6418c09585090a5e2b4c09981028037016c059801b208e2aa40758f7683431aec1db40ebad72082200dc05b0166026c00d804d01d63de42898153297e3bc402180b503463e0205ac3fd0169006e04d8aa91ef608040a98ccf15a2006c82a80331e3a06840d1c3bb22f506867bd8129287e419a08ad071259641d2075c2012f39016e059805b022a03ac0d0961f0166045407590d71f2a0da41fe81f70be506867d289c721ae086c444954c81c7038c427419f94e64df201cd265112e45d401c4173827605ca075c0b32b2e03aa0ced35b2f6d05ce0af817315e5066e0539797012d0456059952b022905eeb618f9482cf144c0b3411580b602cc0758153022a05ec80c961f00a60656287819882f7074c08acfbf0812406409d811500a504ee246813b032a528208ac03102a6080c1b4812900f21f1495492ac81d703ac04e805b237602cc075809d02f607ec02d80eb091a528408a813b032b52249bc96f2822b02740299309259903ae059805b032a03acb0f81148333102c241811f0e625c220cac09b02f6026c09a817b03325c840218165b066123494c819502ca01942384199b06612340f0929902cb38a4a448165032f0a2cbf24195a71652246714193a7165224b8d816482f7057c0a98af280c7233c442800b293d016e059805b00c605ea0c5c9c7251505ee86b804d2196438428283fd08fa054c0b390f30822106c42680fb2165018e02d80b300c654ac88f417187ae1f020b3c16d083d0586000919280c702cc03183fd0706570a08bc7dd00024542031c05b0166102c2848153022e086c04987cf0fa220f4954886f2ba2135c7ca84492e3e027409e95eb07a65c7c9c390ff0086018c1d941179f7e10f4a4240fb8b9e1cfa02dc16100b50356208975c816b3a5cbf5405b80b602cc2058153016a014c10581fb0436325468f923506ae52ba05ac20501f5004e205847d02a6004c9b5405b81aa016c05980b5022e05360268f9a822f0ff4103804d1302431205ac0d50166016c05a804d16ea3eb206ac05b01660534103811700b602ccab187bf10720354732811780b602cc7ce90c30806156a02dc16100b502d61fe80311be1016e08b8043016a0eec02d40b58166059c1c380b51f7a3ee42a6840b2151045e05980b5022e3be20b3c0b51f39058e026910882c3565c05941098166026c0844117806a045a0abd1d52ee6031a097c12f2b9209ba0a6cfab007a045e4608fb8822b014c20580fa8227054cb74410f81da4782086c52f0a1e36fa084c52f0a1e2dea081c15f02a62bc2075c1f5040a55c402940d5a70e43e205ac40b0ab502ce05980b501aa41ec41a90792096153420080eb1c0a3c82075d04b01d63dfc200854d1ce60134aee841920b20004427884d008620bc8ba839328ee023c21b8fe3028e4be40448131014e09ac0c5811281d710042ec40e380165f0206ac0eb016a02cc06a914501c6016487484010832213442b91750fce040c89c961f17d214940e9902b020f052cb8441038802013488780431dc6147c14f902b0112029c098818b043645440498001028e5b04089843704d6031a031c06100c64c6207dc3690baa086c1fd92b100165f043fe40f58b1a314a075c0b301aa3f3c87480e58062094a071d57d1ead037604b818b0111034e200855a81971f740009842816b02cc05a80cb01a63c84b44904a81a7034c02690590776587c5f4813f03a6317c08f8fe281a741bc123840101a63c8401a94c11fc6412c429841681a7) (q (ReplayFast.packedGroup 6 0x38e09981b2807700ec071961f2ce210040f5807107e612d42e7841300062aa410192cb042a4a8442787d90fea073c0248fe4842b5d8410c4203809a0fcc20992a1109e1f643fa81cf00923f720f5d61f0826000c1f98071096a121c0f5804301ee173c27780590cbe4a820f5c04d2ace42340d3904481c700ec20980590006038c0f5804301ee000c9659671080210644269175109e20bc7c0854d2a960e4c000820281c759c47bb403b807659c407141a784364ac40fd87fa81c7587c0d3821508022aa4026905f0baa038c29281ff210610543f9919a842b59c482841a7ace202da09cd2b1105a1fea071c3f300e2121c20783ef0006587c99883bb17aa576429f85e90cce12ec96c852b09be195c055837f056e36d205bc0e32c3e151a059c139098500ee00180b3034e02cc0018043081e03dc05b865500763e9c7e9809b254215342008909109a57748ba8001033651dc7b8403b807602ca05bc003016602dc0d3c09b018902de059865500763e5c7c2809b06d214945a994b9016d00ee0018043081e03dc02c83ff0ba2069ca748855112e188ca74884d22ea213c41783ff00761534aa5980f072600041108203886e51dc04f8f5e80773e0471d803a834f14947bb81a71f4502ce059804d1ef23e6c7138e2b007507f620783bb2bb215b411397d283f745d48cf97912ac1038e11385d129d2038ca7841ed809a41642ea81c883d714940268c531ef102be0a597a0802f005c3af8529015d069e20f8855112e0ffc10e96f103f656c42cb8744801b11f4006841a80c7086c031918282ab069c7db4037842e090a001c003006e59c40f5823102a907aec248231000600dc0078ef5004e3cea0aac0031e71032e10d8b1c80bf37dc0f9400380be08c4001804d019659c47a240cb82aa080c00181fd080208c4065805f1eb61064427884d2c3e1fd48ba8f95043607dc8a8800b03da07ac2e782bd2aca3c4a101c15500061004118805f0e0a3bfa0fec0032ce207f20f4c41303d107f6118805f1eaa0854118805f1eaa080c0fe87368407000cb38823100be3bfc71f8f5483a31b6c20f40d5a6fe03541e340cb81960556b3880028197032ca58815483170ffcc2180012a2d032e02f818b1eaa032c00141558316017c00181551dfe37f46fc803b8442603c02683ff070e53a4c2196ff2fa62154000803b112e5774a8b930f0aa2152cadd8423274105565e88002803b0da400e409f891a01cc09a80a729124e6cc1693712e020a3202fc00f0462017c0e8815518a2013402f82311dee027c1018155813e05541b7823882ab000c02f804d04623cac7078e0d001e5b6c1c381551e15027ec24805f0462003cb6d822280bf6124007823100be3c0400181f9001e08c402f979b1e01017e00182310496017c0b38efc80bf092c1188003047a53a41278ef310aa225c6ff83ff013e0164007840f090e0874b78856d00be05046729459045a2384265424f8676000a126c11d130d092e125823d846208f400183ff1df6147ca8c80010ce5092e1018239800608c411c833d1de508f61ea8002847300c402896008317327c0c54231976a062a117c2290bae210431386250dbe14dc42242298d621acc3144223809a3d048218ef6843342b48cd41f1891a04d41cb4009857a052c33187cd28ee002c0048d5903e108569b28f5683fb53540a38d008103020461240fd8f9a1f643fa981101f9033600080468007000ca5881fc8007062c78f80031e4a03347909531006d033620081fd031600dc1c393851a02213c0a392a7105e53542bc908f1e09000e0c58f1f00063c840c5800f019a3c9a001c18b1e3e062c0268f1b081e07f41fa8037285a0894024811b1552000c78241fd83163bc40fe8f251ffa00da108c1530a2600c420e898b27ea26e455e81f50a8a10dc094908b155107f60c581fd1e3e003c7938ef1006e226c55482038e5a5ebc0fa85f9254507f60c580371c7e3bc2066c0cd006d07be03881312bf202141eb81c283d31d2c328864083cf0e1ca0594e883b3120ca9141c18baa07020c5d689006f3c6401a840103b200dc0c590492c3e2aa4007904f013a0774a4a8fda83b34dec8284037806e076400781e710e63e0a0f3c4011666100420c884d22ea4e040a3947f2e2d00de0c58f7d080200dc0078b3320e500de0c5803683cb04744a641dfa32202420eec11f029651dc68287cc83b3062c4398035080207649bd8419109a45d4047814728fe19ea0d0c6bd034107669bd8fc883af144c89c418b83163c620e0c121090207fc0e0418b806a1004446884f109a214499387d922ea1ee4047814703b2003c0c5834126a2075a0c5c18b1eed07662008035111a21348ba86a683af412ca6a8fda839b124c2098484819f04b40e680ce83a301347a341cd8dfa16fa0e0c1c10b75072e2498484839311f485941c1857a1f7a0ddc265041a5b0c09981b318723a149f882c30e520cc20dcc265027a1274c0b41b384ca1f02012c20b027a0994b8f965b03560094b2840578212015a0d8c131212d06be68c8c2b00fe2c6a0d6d75b0442223c40092b083531d7c0d3c651002d067e0968509033d069610182051f7d068e1a4834d2cd9067e0a98bc1039906060269056825f08048b783cf025d05ce3d5806682c30f4caec4039840e00e403c414f9f663e541038f8a824b) (ReplayFast.packedGroup 6 0x1c02f858700ef007c1c38401000e17ac7c08e3b29d208840c59843109e215421f843b0002225c11795dc80bf001c2c3801f29d221348ba884f0fea001c00785eb013608b403b82213086528c592800b0002052c0a881090be21d7c390854f1652176c19d805e80ef2f240a3814b2e2d00ee0268007039e04dc19d908c803f00ac200803b00ea007c059807729d100ae003800f117d007e00383f1007601d404d8401001e22fc00f94e90212213403b872122ea046c0498e91005500ee01d8401000e003c05b92a1109a45d40508c510eea22fc049814b1fb60cec7f640a1800e01640018f771c4a3e7c14f8f6303760cec7c4403b816e535c003800f013600ec084801e8077026c01d8525014102de00381f5041e3ddc1ac92a08167001c02c8003025604a45ff8ea10376424203bc84f109a4c9c8ba936d00ed0286003800f0a5608b445f8b22813f2ef4647408f8802001c007907d0422414201dcf77254205b47d040178002428a003c01700760394047809f01660284001800704ca089409e815707a62f52059c0a10416587c0018007081e2f5422980250372159c2234007ac3e001c001804d02c60a7c1328225027a05c480840a1816e001c7ca80a10166147c0eb40b380760da42008003000e106c42b87e701664cc40738185030604b40a991388167001c01d804d02c615bc88740a1816e001c7ca800300b202cc05040b78076001c7ca8369080202dc1f9807100060164243813f0142010c1dd93312596103c05a81a101e208b45ea95d907de1bc42c284530afe17a412187550a565cfc1bf835c811f027c047803b000e3e541b484010a4a106c42a926504365d2205bc5250836215c3f3810729ae074c0fa85f3205502ce05a803b0a4a4a84426885722ea1f9c08380b2816b010c20780f700e204c4a6a80a7092652240ac819c8167005c20080070076045c81140a1800e00ec200841910ae1f9c7ca804d0142058c28f829f2ba2611c80840a1800e00ec2008419109a45d47ca8369009a086c6eb809303ea052cb059010813f1004003803b08322154426926522ea027c8588fce813f000c003803b013e0284373814b042a3dba050c7110075027e7ca8369024a4ae2047c0032c3e01ae10580252f4606e201dc017000e016473c8401009a41740358f831c7e41cc29292a11372213c21b9327013e00ea035c007002e013482e92a1109e1f643fa806b20e6340414f814702a63f9c098816e80d70fccb0f94d71f2a07d40808fe703a6103c0f8403bab223f9a00bc0070076149400b87071f49005e29284010836001c292804d21960284426885722ea1f9c00b829f201201ac8798411011e43a40a9847d01f60722047c49b000e000c01d8525092606c40bd98472ba101ae003803b053e40240b394a3308e43a200bc0070076149402690cb014201ac870961f1f2a005c083840f0092402201dc007209d0036a928e7f0979001e00680d3001a3ff4001803b001a01d439e8e630086100420c884f109a4c9c1048aa91832001c0fd89811fb6066c252403b801a01347fe9044801b59c4006403387e602ca006c4010076000c019800d0b26013404782470836213405a80bd016e4b2c1dd81151cfa0bfca4080cf07a61a4205bc4010076023c123841b109a01340f69056816b1004123841b109a45d405a84010006091c20d8855112e01348379059053e0eec7f197bd044e2fa4bca936f0ada0582047c04d0076000c019800d2c3e2aa405b80bd0a26054cbf5954d0016213c42b88cb0fea1f9c06c808f2661036601d800d20be06a4af780aa817b02f482c40b7816e00ca05ac153179102ce24680b28067000c026809b0076003405a80c502065534bf5815302ce215c0198fb50fce4f0428a8154816b013400180c51f5d023e073818302fe0b6c178951c801b00ec006808f01b202d4aa6884f0a260ff41c380f518a6474c83840f581b2553442685132c3e314c55481d30e5e3f9206cc0d920f203d483c961f17d208140d340d98a9a000c2008419109e20bc1c9843701b207445f440d98802149420a884f11960a5a047c00d007606ccacb805908021064427882f011e03620d9c00d00763dfc05a8f8081b33f341cd8fc4811f100471c8fcd0a9a4a84427884d009a577441791751f5e00041c99477086e027c7b5400dace200ec7bb808f048e412c200800d2091023e825961f1552178c0e98fda807759c401d808f01b214940fe82170432103c0d980028433013468098470df5085e04782038006026c062810283fb164c001818103fa045206cc0d90a2e314c0018517009a4114021840f25960eec1da90510ada56e442a88970531036600190490a4a01348628043081e4b2c1dd83b521c615b4adc969f01b1074610581b8811f080c04782170432074428f888d109e4a9c4659397105e10f4b1483930a8a000c6808147004a53547fb421983a208ec68098471fc9085e01d8203011e147c001888d109e4a9c465882f042e4e5c21e839b2c523e4c10a8f6c842f0e6c7c0408f8076080c10b967120e214942a684012542263c426800122ea023ca3b814729aa3f8210bc03b0dad080e01d8202842b124c0714203ace20924001829f111a3f6c4278493119632140718aa883a3147c0e841eb8a9a3ca20e7c29f009a3ffa0d9cbd52662100422480e708f1)))) (q (q (ReplayFast.packedGroup 6 0xda4110851b025a023469480fa80c71514031425f9126226444b9327100254847f8807a84b3052cb149483294504e60e48221038605b412c81632c3e04e40294259805e05bc0e481ad00a60956012854504a9095e04e91bb0099095620680628387070c00f4253824204ac0fe419b8a5e057c57880938296024a002c017000a073a017c02f009602740cd801f039247148dd971f02da058c0d68052833703b4206819a84a303b428d853a83bf149c28d8180800b103411394cf0402001400081de849f079ca2780f484975fdc357908a84934c5400f423989264d8cb3640118242052c00896288453079c0e080bc8387009c0e441a98262070a05acb390169048e00781a8815b048c056419784fe065a037c28300dd0846993876a838701cc0e1420d870e0e2a104c01f2ece080a0cdc2270f95036e1168b22818b082410881b300720672015c03b005608a401c81ec813f0b540a5811f013e3b5c0d7409382a6036201ac369105a1fecba5402f881a00ba005c00b034100be01a87b52d2d002608f80088017005c0058203006a4e9c3e787b92d2e007a005c0170442026c00585930c3e012c0f080c500fa4d7c3e687cf11961fd441e84c70aea08b457d802f05aa099461e8b17042e0a4c8c1402f8bb60884206805301265ddc61a400b881a001c30f800b003e00bc04d801704423e3403e804304720fc411685db11c22c9408487211652036c24681350336130c56280530f3a0bd458d40db83fa024c0a5820d028209942fd8ae50896573419880db058a19ba11cc0170016470c10b402f803e080c01780ed145e03f60a3814b294207f2049c05303fa08e40a582bd01fa024a0d2c089294251a40c495e28007000c0d2424780060a3a121c0030e7508f600185528473000ca4342318006395a117c0031ca508a60018e108447000c898421d80063b3a029c00300a508660018fc0842f000c7df421180063b1a104c0031d85080e0018ef883fb000c7b341fb80063f0a0f9c0031db107c60018ed483db000c7a741e7800643fa0f2c003224d075e0019132839f000c83441c98006411a0dcc00320d506ce0019062834f000c73441a180063ee20cec003223d062e0018ec4830b000c88e41818006448a0bfc003223505ee0018fba82e3000c895416f80063cc20b6c00321ad059e00190c282c7000c86841618006434a0aac00321b5054600190d8829b000c894413780063d4208bc0032241045600191348207000c83241018006405a07dc003200103d6001901881cb000c80d40d980064052069c0032025033e001901c819b000c78640bd8006403a05cc0031fbd02de00190668167000c89240ab800644ba050c0032201024600190fa811f000c79f407d80063eaa03bc00321f101d6001905480bf000c75a40598006440a026c0031e95011e0018f528077000c78e402b8006385200fc0031f39005e0018f7a8017000c7de40079c6a000e0038003003e005c026807500161004007802b0136031438290cc8057007c00b804d00ea002c003800f0006026c062905e803f00ac00b80e5003d00ae001804d0016001c00790cd008600aa00fc01700161004003800f0006007c021802b1c7e00ec292957b1372213c0f28437264e4094b6182a12a2900ee001801f008600ac003800f0016005c03a84010136420c04796c919b607d403e80ab02124d4a015c01700ea002c200800700b2003c0018ead2542213c0f29327201600ac05981bb078601ea015c00b000e003c200801703ca402c0398ead0336528484c814702522af200fc007001e002c026905e802f005c2008007003e50b4107811b0056535c62887750a4a55ec427884d0fb21fd48ba803b019a454201dc00b000e003c85c85b5204900ae003820f00161004007802b254221348ba809302961dd4805401f802e002c2008007001e3e9c950884d22ea086c04880930002051c0a595190cf63f2200bc00b0802001c0078017041e4a84427884d29ae1dd43ec917520ea4d247f44017800e003c7c2800b8016009c0018017001601d404d80c5000e15940268059208a38fc44d818106ea2aa2005c01f0006005c0f080070aca017ca16820f035601dc00b801f00be164c005801f008e013420090c500764e1200fc047003e001c00b85650006078410781ab285a01dc003820f009a1dd437d407781724cc2023c007001e000c00b822d0aca011c110805f285a083cab8960b023639dc1bf836d00ee0db4110804d0a4a023420f833b1fdd01de1dd8d6480bf000c00b859301360314005814c808f001c2c3801f8406005e00b801f00621004a7485f12a2e213c2a293272a2a046c0948027086e1b940034017803e017c00b804700ee002e2ed8221070e100400385eb29d2062cc21884f10aa002c00087f51082225c0f995dd08460914349822e80ef007c02f8017008e001c107907104761dd47f24047880253a44278855109a1fd444b9175008e08840c59843294608a40058001029617c42a4854f0bb6079c19d86bf03e6108ca7e86df048a2072023d4e9109a45d442787f5000e50b408d84010bb6089c0f38bc92ac211ec0a5800b000207cc15d9467008e3f8200bc05f003e1004003800f013601dc29294e910aa213444b9175045a005c1109843164a2c8c00081090f2e17c459385952de1005e00b833e80bf) (q (ReplayFast.packedGroup 6 0x56409a84872912029c03980f3006e4d2c04840ab842e05b49fb81e6800f51a4a5080a7026a001c06180c1086e08aca0380f9061e017404fc1bf194638da02ec1552a8e07ea003d4a102b204d4243948928d2029c03980f3006e0e04027805d03b6199435b86b9000e07cc0df8207153a2c2a02ec04f01e652840ac805d01220dcc5a78b5309c20bb42de8b4d037e2d542598467169502460f981a4809f04249928090806f03cc24384130a5608ac14a9283018e0624b544017807e000404d8037002e03d410b816d02960474ac89251287a1f1421b854525525cec02981412aee2b340328c5a802f026c01b8413008603dc96580170a4e024414a8459009d00de209804301ee00dc05580668123027c0fd404f8a020a54410845302ba09ec1ab800d009e01a61d480ca801b121c20983ed07b2179c00640178826010c07b92cb013602440348067015602e408491b7002e081c04f837316a601045bd8b1106fe0c7c26f819081730a5422c80b88157121c0398135014e5284a4480c1036a05646a54091a596010c04d80f1006e02449bf80b9021246b400b820701560dcc5a98b7b16220dfc18f9509032102ae0aa88b3015502e6295882102ba0d5c05bc21b1645024604d8065012204248d68017002a027c5798b8702961b04080409f82aa5a04055401582ba0d5c1a68014812314ac4108aff02ba0d5c1a68089964608dc5a7403781e603c4209804301ee4b2c2438073026a029ca50948901121f94146849f0b12255c0c6804f08a600da01fc0b7007e0794ab481e6807f000404d849b007e024c04b850f02f603640488207023a48ea01fccf5007e027a05bc0010136126c02192cb013e025c28780af812a079204fc13502c9025e0af80930002001457885330ebe023402d409582f60584b4080b2811b1d7c049815f15e21e5c3c8879d0f0a2bd457b8aeb15f20206342836906c62f4a03dc4a92c2501e6287851b02fd01d691a9653023100ee0b0956902cd005e0848243170d0046103810e800300140dc80110002005c39e83f3096a1794243841309de069c41a813f29ae198473f852b28965d443bc803b05361c6201dc0b915521bc41b6975e802f072408180110002074c05c8483039e0e1c20583f3044a0f4455440118022005a016c073082600b2012cba91746119c5d24001800a06e40d980110392005c01d81cf087a146c41a823b034e02e40128053025a1c0ca4c8f2910ca21842a687af238202dc1ca92cb000201d47ba81ff0206124c0c34025847602e421e85d5042a040c205847d2492083403a854d004900ee0e49315007501de11d80f480c7051c0a597e903f90146a2e92c48073179c366403580a604b438181c103fe03ec24981cd0262029c2fb9497010100be0e080cc805b13bc24680731cfe5332015c11d01da00b48fb80ae804f00b498b4023a3f201ea008c1cf004607240188005002206e405c811d289e50fc03a8025a59602da011c1c90062001400881b9004a01d410096c700f2008c0d94025a59650dc05b401d830a4b2c03b4011807603b49094009844a014a002c0050c3e0024628801d002208b42c381b30442014c12380d306d2027a008c61f045a023421e851b09360074002800918a208f4029822700220da40fb81af06fe50b41078d1b1a3a46bc05f879505a2345469182e31a2d00462068011017100760028d290011002e28d813106de31441fa8053025a30c429794d509ca04e2004c08d001200ac0e1800b0012146c046843d04b2126c0028209000e308c0dd81fc8017002428d808d087a0964005802703f9002e00481c3011a10f428d82210c3e026c10480071846014c1b4819f025a05ec1168b1f16462c6c56280bb034631b4556837b164e0ab4237935900ce58645904009801200740058025005e187c04d81b30172050408e8227275100be09980a704c220d40d381b3091a52249a580dc804b00740058105011900462ed8010803b02349728016801320d4002808d005e187c77880951c0e4b9478f822d044e5ebc0fa8051049605042b08ac5012e0932002c01d004a0014b0f8f95081a535c0fa85db00120d5407a4005803a0674012801d000a023428d843d04b200d407a803909563e5201cc1310442187c0cf812d03ca124c11681b1185d00d600e802f03d900960468005004a126c015cbd10015009600e808d042e4b940ce401d80560074002802f04ae103401a805300c60092015c01d000a06b402982551799007604680050ba20884206802b0936002c0188dcf19f2081c268801d24da0eb412f87c70aa25e2498792652b7a1b6477591b080570234015800b00620312015c02f011a00ac04d85d1000a0884206861f0a3610f40d6801100a6036c0fe822f046200c401c40db81b60854297402b840600c40154005839e1744002840d01d6056ca6b961f03ea2aa40ec80090171076609f83f32c3e121ca6a80a70092525c272803282b70014075808d0ba21cf441a802f081a00ec0d381b30a3610f400880b929aa124c0ad81590397029c09881b126b61f04b7a828d03134d2c0c4850281d702342e88387081a072c04685d1070e103408181b302a611f4075884a83970fcca6b81d3044a07d455481030172089c0ec41c3a5ca023209ccc510395023609c81c3011a161c0b1408d839204e40e18c5100a6) (ReplayFast.packedGroup 6 0x5a40b58ab5169e03cc1c04049808e14d4b8f8053047a0da455f8acb02961e5406980f50e062b72023d71f007f014c11e8ed706d22b2a00cc3f7005a146c1298ad300322afc0a5803781ea07f407d968102010066469841309ba13849aa83b90c76086c562400d8012001c000809302be14bc03c8af10136003408d813d00fe014c64992d5040a1f840f2935d01e90036000800700f20024049852f02be2bc404d8bf3001a0064091804b06e632bc15f8461197e00dc0458c9307a60f6401f8c050702326c1a781d50466192c2d48c8a807f03cc1588ba708de331a01bc37303ea020409093c3033900661de8cb4801b01e400c800d198900668ea8e7b08ba10a40e280c2801b010c9bf8cbf00c22e9c01f846f0daa331a004c007001a00240988973006e0f64a6a8159092604c4a448413003100de2098048804b124c209874b0ca239c47698074803301cc64681ca8013003405380070002026c012801903be14d40048373169e068c1bf8e9d0701006604d802500e60fdc27780190266014c092821306d208fc584865103462fdc1bd966d04ea078c91a825a80330fdc00c402580e60fdc2778413259600b428d8019004a04cc29a80530e6a0dfc11c923d085900b60d08163033a5a040c2402580e60fdc27780190266014c092821306d22c3c58481a30f2a2fdc1bd82a506c10066209849301c60e5a006c007000214bc0068131003201e4012804b06e600b41eb938b032652247149479243a3b7c9bc8da51b5211bc5e5402d804a01e40f781310a5e029c04581a9021a018411285a6804b01e400c81310a5e048c1de802d01160f5c012402d803207bc09880a700e606a41ef83e9092e043402a847f005a5bac01b8c59196a05ac6cf4037860a2fda016d3c926f21d34325401983de04c400c80258362064a00cc043014e1254086806101a10036003852f014e000404d800d03be015c965804b06e62d3c1bf82bf0266098469085710701003600383f70002026c297875f0246016c057850f001a0ef45af400d8086104429780730a1e054c578800d00321fa41f7401982a62bc420880a700e600341f7810b084204344ab80650d2e48d40448afe801b18bc05b40078002001c04e91bb0032009400683bf006e00b41b9852716920afc02e83bf013a46ec028805915d9003601280190002001c04e91bb001a00b4293804700bb085c07a802b03d9011e0008007013a46ec00c8025001a00b40238059829603f400880cc801b121c209867f013a14ac14a88210e961164229815d04f60d5c00680690c95009600c8001000e02748dd94a1028e009402c852b04561aacb77807d011e053c0874025a942051c09a897300320004003809d2376009402cc02d008f00ec10b81ed03f2043a01dc373278500b60eb8047002207ea012d4a1026a121c209852b250600b493c83c7159a2d7c0bb817915664b5c5a440198002001c04e91bb0936006404b850f0a4e079404a812302e100660008007013a46ec09a94a119ea5c0406f80e101aa0efc055803b15662d7407684692a8e080a00bc213024a2c22004c1d700b235240fd40078002001c038813f29ae0fcc0fa8019004a104c24384ef096a173c02e80170cfe00241b985270102052c02f97472ef2019a040c5f50179019e1f9813f00e239fc96d97510d4a032202fc37307e646ec03880e700aa060c25f87e30fc239fc4659175258a49ac0f3400983ae033c02c8407007a07740044017a8d2097400b82bb043a52dc02f405d890e0e32012c3f329ae04fc24d8001000a074c049815f004a14cc02583730a4e32bc3bc84c1098631a41518126809705c4ab48058804b1d7c091805b077a2fb40128cb502f2012c0bb8ba0809732d470e8cb301ae1194afa8799195900963af87970f221e743c28cb9014632ec0408caa8033001c1f991bb027e01c459c8411008603dc00c848709de12d473f85e528aa5d4434086a10d4a4d1c0644019800e2ce4208804301ee005c96580010126057c00c85330212016c2938cc48033001c59c8411008603dc00b809300021d7c02d801903ca03d428781992c3e014a00cc13f00325d1c59c8411008603dc00b815f01264b2c1f994d700e200940ab91d508ba030ca1082830bfa18b4257803f0a1e058466880b2807f2e9c657817517e5009620880f70772554431593552672111438e80c90982589c13486a90f3a11d4012805302ea047c65880fb0a9a040200cc04308220fcc8dd807101e20184aec937f0c5611742449354802f0fcc038946903a6512c0e68493058e39fa003c017000e006410b816d0062093a00cc001007e005c0038037013601740488373003203f49e1401986e6012c10380b91b9e22cc3e39265103e3bac120821f038e019c00c90ab0f5a10dc34780c3023605041808052817303ec014816680a302441b984c9013600140a3815d00a20cd41ab834d06a61d5c07480ef16362cfc5ac821f048a1b84358880f0d11017601f8007002e0004073803700ba01442938091819e01640aa8ff903f501760a580fd017a4fdc07d405180a20dcc0c187e30fc24c9c8ba92c502ce373c03e4051819e01640fd811d00a100de04d852b04562084aae80531dae000c9664007802e00fc24384130002026c09a80a712e602ac00385010a4e4a0c01b80c3086e08ac02e4037a942))) (q (ReplayFast.packedGroup 6 0xdcc05440098006001408b800901ca08ec0a84009800a000c111811700020024009814d09265fa4c09814705764da4a5b8137016a0282004c0050006088c28d80010432081c03d812b00120532003c725002a001c1f981431d21001e00180050022039411180010432081ca9687c7000e1efa00ac01109361d7c00280030002053402d850f011a587c04d40118e4a00140018223000204ec29580332dde086421b954702a100360a581948013029c0998cff028e5f6401140078f5e03fca4d4003800e0004004809d000600345e68053047a0da4008851b033600540b6931503d9005628d8053006a20cc017401182c6034c026814b01da56743dd817c801b0004008851b001a005421e8c81262a033200ac16f005603ea001c0030002002404e8007014e00540298369003207bcafc83d9004a077ca62401980020da4008800d04a207b40b787033049005605380030b26002404e800705aa04cc00a81ef29aa57e40428c1307b20c4c1858305004a4be406081df0a6a311c59a809f2e51005609980030002002404e80070022146c006812b15a614d43288ad8802306840ce80110099000e0008009013a001c0018029002a5c7c029823d0082058c0c2919d0099005601680370a3608ec0b7802b003d000e0008009078e027400380a7002a014c1b48b490606000c09881ef29aa51144b291af17ed000e02980032d0500561e38001013a04ccb8f8acd005a04ac006c2490405002600380010012003400a809b0032164c96580290042014c00e851b0086146c07d80bd087a0124a4c401d803a0f9c06940218416008428d8039029604840e881e1086e4c64b1480e725a100e609e808b07b24b2c05e832f12b6033a010c13d0b26082c04583d9003a034c197814b0076060200cc001002a002400380290032014c11e804100410066035809a802b00342098009000e000400c811b002a04f4029803f0b264b2c014804706fe3b5c328804b003a034c01c814b26160114574404b8a361c0c02180fb017a10f42568049a4ea2172023c053005208141b4807102362c2404184ef008e2bac0a580d301f61c0c21e928d1bea2d2a023c14700a60da403884ef059e2cfc022851b25aa1f848ba92c50451011602982bd01a500fe00c8015027a014c08d8009000e0004014803f0083146c381804100871b148fa8106808303ec0f58100807f00a4010c02102c500a60ce807702d900866688184802b00240038001002a00842c992cb0052146c021814b15e214d401f80408087010c0fe4041801a005401086511bc2002400c8007028a00042c98029259601041fb80451212011c0f0826503562bcc2a2814b00c65a6c07d4029834206741038028808301040c540458ca237843a592cb0b2607d419483110f4201b436380290082157c3408af3091e052c0318043817a51cc07d40419d7a19e4a398c228053068400e802901a5008600a8009000e0004016851b006e052c57887090a6a008401fc14b15e21e745794021801a1d2c00a8001001200dc0a58af90ebe001c016851b15e200640a284c9000a2bac01083630e86231c402803f15c608d45798ae50f220d44b82403f86520c8c57b8c4915cd00860068413008603dc00a85ed000e002400c814500420104088803f210a0a3201fc1110826010c07b803e8083104c02180f70e9624243f2803f051a162432181b7037a11449d5403f81e605ca010c413008603dc2f6874b0ebe0b54191802102221e5c01f80f301620a342c483ab00ca4e6c48288e5121a23642cc9694807f0444209804301ee05ca010c329008603dc3d0927b0da619b434d828d0b12190c0db81bd2e7100560048007001a000492580152596012c02b874b0ca200841a68048804319443a587a700420a0c1ab8050804319443a58048802b002492580070002008400a8054804300b428d8535243a2d3c027837303ad005600680430002001c016851b001200640a283f7007e00841418357069a0d4c05b84e126fe00543c89704802b138400a80650081008600080070012003400c83f7005a146c01f8413008603dc925814502ba0a1c05280f101c201bca949155032e30cc91a91cb2cb602dc01084dd26aa18ac020403f8826010c07b814506520c8c18e803f05060d5c05b84e109ba0ee4022963107dd01161f6862b0e961e9400a84e1031e4dfc2288040807f010c925815d014a03c4070806f2a52572c0cb8bd912f2113a00cc0070012003400c803f010a016402e81f5010e0f64000804503be14d45788ad3029605ac040404588261d2c328804515b22bcc0b58b5280bb0ef4566971f0479016601f808707b2003400480070002492c02c805d03be14d490e8b4f15a60dcc0c08121019d0176209874b0ca220a402440598002002400c8055877a54a40ae8357019500fe00c8009000e00fc02a8253034204740694055957e052c06981fd017a491c07d40478ca20fa424781e90afa0f9438986c705b100fe000800700120064023800d249600fc025805500af077c048921d264501563a5865100920a0c1ab837700a300542d686428097001c000853509ce1944024828306ae005432185af01950126925815d050e54a40cb92351b0d011e1de802d04a62b3200cc00d08260024003800100864b2c00c808707ae011c02484fb115a1d2c0ef8ad315e2) (q (ReplayFast.packedGroup 4 0x40038003000a0024628800501ca0534029800d0371002610c80e502a210240a64007800e000c000800506de045c0dc822d0436002a003c003000e0004002821902a204dc98a959d004e045c3db812904221cb40294007800e000c002821902a24b9408b40078006000400283f10012001c1fc83e12942051c246821902a204a40189447007a028485f95d7003500260018001000a001c09a8973091a5164a4494a128d2029c1f0807303e2014c8ef86e92b6e0984272844326964de434080c10a7a0c2cbfb4007891a00041f8800300e600141f78135029225cc0f886ae8007003c000c0030002001411180070022045c004851b00a6044c0a68013002e029c0d181312679004e11180530a3604bc10c4011800e0d7c00280030446000400880e502964f0a008c00706be00140018223000252840a393c2800f001400182230002001c0298369040a004c08b851b025a044c381814d00224bec00a80178086039200ac493026233aa009c0050006088c000800700a608141b480110026195c08a85270dfe02645a98d3b1b6601fc2598c55023e512c072401380220fcc000800700a60da40028003002603940a5811f001a0534295813f17d613b4a0f975e80270d54008c001000e014c1b4809b002d001e0018001000a00240038657022a) (ReplayFast.packedGroup 2 0x9001600046288003000e0014072815100a606e408b823d02960da428d885f2875002e2c380008013002400180070002001407281510432052c08e95150f8e1efc3e287af22e61fdca1d811707e2121c056805302821cb4aeb84c48013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39118 : (runProg 6 (evenMask 217) (s39118,get4 s39118 0) p39118).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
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
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h7 h8 h16 h21 h36 h38 h44 h56 h71 h74 h80 h82 h85 h88 h98 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have good : Claims4 f s39118 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3551,(R (R Z7354 u98 98) u104 104),(R u1 Z3 1)⟩,⟨(R u21 Z1105 21),Z4460,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 (R u7 Z1962 7) 37),Z5077,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,⟨Z2791,Z5966,Z2791,Z2791⟩⟩,⟨⟨Z289,Z3789,(R Z7682 u88 88),Z289⟩,⟨(R u91 Z1387 91),Z4672,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2285 37),Z5185,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2945 121),(R Z6490 u88 88),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z642 u5 5),(R Z4026 u8 8),(R Z7774 u104 104),(R Z642 u5 5)⟩,⟨Z1526,(R (R Z4795 u8 8) u56 56),Z1526,Z1526⟩,⟨Z2435,Z5371,Z2435,Z2435⟩,⟨Z3174,Z6729,Z3174,Z3174⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4226,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z4888 u8 8),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2626,(R Z5598 u36 36),Z2626,Z2626⟩,⟨Z3296,(R Z6978 u88 88),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3613,Z7384,(R u65 Z29 65)⟩,⟨(R u7 Z1158 7),Z4524,(R u7 Z1158 7),(R u7 Z1158 7)⟩,⟨(R u57 Z2067 57),(R Z5098 u56 56),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2824,Z6058,Z2824,Z2824⟩⟩,⟨⟨Z406,Z3839,Z7701,Z406⟩,⟨(R u27 Z1403 27),Z4726,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2342,Z5240,Z2342,Z2342⟩,⟨(R u121 Z2977 121),(R Z6548 u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u16 Z675 16),Z4072,(R Z7806 u104 104),(R u16 Z675 16)⟩,⟨Z1542,(R Z4818 u8 8),Z1542,Z1542⟩,⟨(R u16 Z2451 16),Z5428,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3198,(R Z6824 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u82 Z927 82),Z4284,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R Z1788 u36 36),(R Z4927 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2676,(R (R Z5713 u36 36) u56 56),Z2676,Z2676⟩,⟨Z3312,(R Z6996 u98 98),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3661,(R Z7640 u88 88),(R u65 Z117 65)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4568 u36 36),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2134,Z5127,Z2134,Z2134⟩,⟨Z2853,Z6098,Z2853,Z2853⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z3879,Z7732,(R u74 (R Z506 u66 66) 74)⟩,⟨Z1470,(R Z4752 u8 8),Z1470,Z1470⟩,⟨Z2378,Z5292,Z2378,Z2378⟩,⟨(R u44 Z3069 44),Z6600,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u74 Z716 74),Z4128,Z7839,(R u74 Z716 74)⟩,⟨(R u27 Z1566 27),(R (R Z4839 u8 8) u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2529 121),Z5463,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3234,Z6850,Z3234,Z3234⟩⟩,⟨⟨(R u91 Z980 91),(R Z4330 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1867 u98 98) u104 104),Z4994,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2692,(R Z5771 u36 36),Z2692,Z2692⟩,⟨Z3373,(R Z7014 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z185,Z3745,(R Z7659 u88 88),Z185⟩,⟨(R u74 Z1345 74),Z4624,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R Z2221 u108 108),(R Z5154 u36 36),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2925 57),(R (R Z6454 u88 88) u98 98),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u91 Z557 91),(R Z3994 u8 8),(R Z7756 u98 98),(R u91 Z557 91)⟩,⟨Z1506,(R Z4768 u8 8),Z1506,Z1506⟩,⟨Z2415,Z5333,Z2415,Z2415⟩,⟨(R u57 Z3118 57),Z6678,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z773 u80 80),Z4178,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1608,(R (R Z4862 u8 8) u36 36),Z1608,Z1608⟩,⟨(R u82 Z2574 82),Z5527,(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨Z3265,Z6921,Z3265,Z3265⟩⟩,⟨⟨(R u82 Z1031 82),Z4396,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u101 Z1896 101),Z5036,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2732 101),Z5820,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3469,(R Z7337 u88 88),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3568,(R Z7359 u98 98),(R u1 Z9 1)⟩,⟨Z1115,Z4484,Z1115,Z1115⟩,⟨(R u37 Z1972 37),(R Z5084 u56 56),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2795,Z5986,Z2795,Z2795⟩⟩,⟨⟨(R Z296 u66 66),Z3813,(R Z7686 u88 88),(R Z296 u66 66)⟩,⟨(R u91 Z1391 91),Z4688,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2307 101),Z5196,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2949 57),(R Z6494 u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z647,(R (R Z4034 u8 8) u56 56),Z7784,Z647⟩,⟨Z1530,(R Z4802 u8 8),Z1530,Z1530⟩,⟨(R u16 Z2439 16),(R Z5399 u56 56),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3181,(R Z6769 u98 98),Z3181,Z3181⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4244,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z4899 u8 8) u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2639,(R Z5616 u36 36),Z2639,Z2639⟩,⟨Z3300,(R Z6982 u98 98),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3619,Z7388,(R u65 Z33 65)⟩,⟨(R (R (R Z1195 u71 71) u85 85) u88 88),Z4536,(R (R (R Z1195 u71 71) u85 85) u88 88),(R (R (R Z1195 u71 71) u85 85) u88 88)⟩,⟨(R u121 Z2093 121),Z5103,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2831 u56 56),Z6066,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3859,(R Z7707 u104 104),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1423 91),(R Z4733 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2351 u38 38),Z5255,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2981 121),(R Z6558 u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u16 Z685 16),(R Z4084 u36 36),(R Z7810 u104 104),(R u16 Z685 16)⟩,⟨Z1546,(R Z4824 u8 8),Z1546,Z1546⟩,⟨(R u16 Z2455 16),Z5432,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3202,(R Z6828 u88 88),Z3202,Z3202⟩⟩,⟨⟨(R u82 (R Z934 u66 66) 82),Z4296,(R u82 (R Z934 u66 66) 82),(R u82 (R Z934 u66 66) 82)⟩,⟨Z1799,Z4934,Z1799,Z1799⟩,⟨Z2680,Z5735,Z2680,Z2680⟩,⟨Z3316,(R Z7000 u98 98),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3668,(R (R Z7646 u88 88) u98 98),(R Z139 u71 71)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4578 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2170,Z5132,Z2170,Z2170⟩,⟨Z2857,(R Z6247 u88 88),Z2857,Z2857⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3883,(R Z7737 u98 98),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1489,(R Z4756 u8 8),Z1489,Z1489⟩,⟨Z2382,Z5296,Z2382,Z2382⟩,⟨Z3093,(R Z6610 u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u16 Z725 16),Z4144,Z7847,(R u16 Z725 16)⟩,⟨(R u91 Z1580 91),(R (R Z4849 u8 8) u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2544,(R Z5472 u36 36),Z2544,Z2544⟩,⟨Z3240,Z6855,Z3240,Z3240⟩⟩,⟨⟨Z995,Z4348,Z995,Z995⟩,⟨(R u37 Z1878 37),Z5000,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2696,(R Z5778 u36 36),Z2696,Z2696⟩,⟨Z3380,Z7025,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3750,(R (R Z7664 u88 88) u104 104),(R Z189 u66 66)⟩,⟨(R u74 Z1352 74),Z4644,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u44 Z2227 44),Z5163,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2932 121),(R (R Z6464 u88 88) u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),(R Z4002 u8 8),(R Z7760 u98 98),(R u44 (R u16 Z572 16) 44)⟩,⟨Z1510,(R Z4772 u8 8),Z1510,Z1510⟩,⟨Z2420,Z5340,Z2420,Z2420⟩,⟨(R u121 Z3138 121),Z6700,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u16 Z778 16),Z4188,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u16 Z1620 16),(R (R Z4866 u8 8) u36 36),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u82 Z2585 82),(R Z5538 u56 56),(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨Z3271,Z6926,Z3271,Z3271⟩⟩,⟨⟨(R u21 Z1057 21),Z4412,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u101 Z1901 101),Z5059,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2748 u85 85),(R Z5848 u56 56),(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3508,(R Z7341 u88 88),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3575,Z7367,(R u1 Z16 1)⟩,⟨Z1141,(R Z4500 u56 56),Z1141,Z1141⟩,⟨(R u101 Z1996 101),Z5089,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2799,(R Z5997 u104 104),Z2799,Z2799⟩⟩,⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),Z3818,(R Z7691 u98 98),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨(R u27 Z1395 27),Z4704,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2316 101),Z5214,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2953 57),(R Z6502 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z665,(R Z4042 u8 8),Z7789,Z665⟩,⟨Z1534,(R (R Z4809 u8 8) u56 56),Z1534,Z1534⟩,⟨Z2443,Z5415,Z2443,Z2443⟩,⟨Z3187,Z6774,Z3187,Z3187⟩⟩,⟨⟨(R u82 Z911 82),Z4252,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z4903 u8 8),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2646,(R Z5665 u36 36),Z2646,Z2646⟩,⟨Z3304,Z6987,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,Z7395,(R u1 Z42 1)⟩,⟨(R (R Z1199 u71 71) u88 88),Z4544,(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨(R u121 Z2106 121),Z5108,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2837,(R Z6070 u104 104),Z2837,Z2837⟩⟩,⟨⟨(R u74 Z486 74),Z3864,(R Z7711 u104 104),(R u74 Z486 74)⟩,⟨(R u91 Z1427 91),(R Z4740 u8 8),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2366,Z5262,Z2366,Z2366⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6568 u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u74 Z702 74),Z4104,(R Z7815 u104 104),(R u74 Z702 74)⟩,⟨Z1551,(R (R Z4828 u8 8) u36 36),Z1551,Z1551⟩,⟨(R (R Z2485 u80 80) u104 104),Z5447,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3206,(R (R Z6840 u98 98) u104 104),Z3206,Z3206⟩⟩,⟨⟨(R u27 Z945 27),Z4312,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1812,Z4979,Z1812,Z1812⟩,⟨Z2684,(R Z5747 u56 56),Z2684,Z2684⟩,⟨Z3339,Z7005,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3691,(R (R Z7650 u88 88) u98 98),(R (R Z166 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4586 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2188,(R Z5138 u36 36),Z2188,Z2188⟩,⟨Z2890,Z6260,Z2890,Z2890⟩⟩,⟨⟨(R u27 Z531 27),(R Z3976 u8 8),(R (R Z7742 u98 98) u104 104),(R u27 Z531 27)⟩,⟨(R Z1498 u85 85),(R Z4760 u8 8),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2398,Z5313,Z2398,Z2398⟩,⟨(R Z3101 u108 108),(R Z6621 u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u16 (R u7 Z732 7) 16),Z4154,(R u16 (R u7 Z732 7) 16),(R u16 (R u7 Z732 7) 16)⟩,⟨(R u91 Z1590 91),(R Z4853 u8 8),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2558,Z5491,Z2558,Z2558⟩,⟨Z3251,(R Z6861 u104 104),Z3251,Z3251⟩⟩,⟨⟨(R Z1012 u18 18),Z4362,(R Z1012 u18 18),(R Z1012 u18 18)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5014 u36 36),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u37 Z2703 37),(R (R Z5785 u36 36) u56 56),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3386,Z7030,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3756,(R Z7674 u88 88),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1378 91),(R Z4658 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2235 44),(R Z5174 u56 56),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2937 121),(R Z6474 u88 88),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u74 Z593 74),(R (R Z4010 u8 8) u36 36),(R Z7764 u98 98),(R u74 Z593 74)⟩,⟨Z1514,(R Z4777 u8 8),Z1514,Z1514⟩,⟨Z2427,Z5356,Z2427,Z2427⟩,⟨(R u121 Z3149 121),(R Z6719 u88 88),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u16 Z784 16),Z4200,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1624,(R Z4876 u8 8),Z1624,Z1624⟩,⟨Z2600,(R Z5568 u56 56),Z2600,Z2600⟩,⟨Z3280,Z6930,Z3280,Z3280⟩⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z4424,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1939 101),Z5065,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R (R Z2774 u38 38) u56 56),Z5852,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3515,(R Z7345 u104 104),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R Z7374 u104 104),(R u65 Z25 65)⟩,⟨(R u21 Z1150 21),Z4512,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z5093,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2803,Z6028,Z2803,Z2803⟩⟩,⟨⟨(R (R (R Z402 u71 71) u88 88) u104 104),Z3825,(R Z7695 u98 98),(R (R (R Z402 u71 71) u88 88) u104 104)⟩,⟨(R u27 Z1399 27),(R Z4716 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2325,(R Z5225 u36 36),Z2325,Z2325⟩,⟨(R u121 Z2973 121),(R Z6534 u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z670,Z4052,Z7795,Z670⟩,⟨Z1538,(R Z4814 u8 8),Z1538,Z1538⟩,⟨(R u44 Z2447 44),Z5420,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3194,(R (R Z6819 u88 88) u98 98),Z3194,Z3194⟩⟩,⟨⟨(R u82 Z918 82),Z4268,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨Z1765,Z4913,Z1765,Z1765⟩,⟨Z2656,Z5688,Z2656,Z2656⟩,⟨Z3308,Z6991,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3642,(R (R Z7635 u88 88) u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1212,Z4552,Z1212,Z1212⟩,⟨(R u44 Z2118 44),Z5116,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2842,Z6084,Z2842,Z2842⟩⟩,⟨⟨(R u74 Z497 74),Z3874,Z7721,(R u74 Z497 74)⟩,⟨Z1446,(R Z4748 u8 8),Z1446,Z1446⟩,⟨Z2371,(R Z5274 u36 36),Z2371,Z2371⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6580,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z706,Z4116,Z7834,Z706⟩,⟨(R u27 Z1558 27),(R Z4835 u8 8),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2516 121),Z5459,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3210,(R Z6845 u98 98),Z3210,Z3210⟩⟩,⟨⟨(R u91 Z970 91),Z4322,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1817,Z4983,Z1817,Z1817⟩,⟨Z2688,(R Z5761 u36 36),Z2688,Z2688⟩,⟨Z3353,(R Z7010 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z174,Z3697,(R Z7655 u88 88),Z174⟩,⟨(R Z1330 u10 10),Z4604,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2214,(R Z5150 u36 36),Z2214,Z2214⟩,⟨(R (R Z2910 u88 88) u104 104),Z6270,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u91 Z548 91),(R Z3986 u8 8),(R (R Z7746 u98 98) u104 104),(R u91 Z548 91)⟩,⟨Z1502,(R (R Z4764 u8 8) u56 56),Z1502,Z1502⟩,⟨Z2406,Z5321,Z2406,Z2406⟩,⟨(R u57 Z3106 57),(R Z6628 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z763,Z4164,Z763,Z763⟩,⟨(R u91 Z1597 91),(R Z4858 u8 8),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2565 u18 18),Z5496,(R Z2565 u18 18),(R Z2565 u18 18)⟩,⟨Z3259,Z6880,Z3259,Z3259⟩⟩,⟨⟨(R u82 Z1019 82),Z4374,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u101 Z1892 101),Z5022,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u37 Z2714 37),Z5793,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3443,(R Z7332 u88 88),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3780,(R Z7678 u88 88),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1382 91),Z4664,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z5180,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2941 121),(R Z6484 u88 88),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z621,(R Z4018 u8 8),(R Z7770 u104 104),Z621⟩,⟨Z1518,(R Z4783 u8 8),Z1518,Z1518⟩,⟨Z2431,Z5364,Z2431,Z2431⟩,⟨Z3160,(R Z6723 u104 104),Z3160,Z3160⟩⟩,⟨⟨(R u16 Z793 16),Z4210,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1645,(R Z4884 u8 8),Z1645,Z1645⟩,⟨Z2616,Z5587,Z2616,Z2616⟩,⟨Z3292,(R Z6973 u88 88),Z3292,Z3292⟩⟩,⟨⟨(R u21 Z1098 21),Z4444,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1958,Z5073,Z1958,Z1958⟩,⟨Z2781,Z5953,Z2781,Z2781⟩,⟨Z3525,Z7350,Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3563,(R Z7356 u98 98),(R u1 Z5 1)⟩,⟨Z1109,Z4464,Z1109,Z1109⟩,⟨(R u37 Z1969 37),(R Z5078 u36 36),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2792,Z5968,Z2792,Z2792⟩⟩,⟨⟨Z293,Z3792,(R Z7683 u88 88),Z293⟩,⟨(R u91 Z1388 91),Z4676,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2291 37),(R Z5187 u56 56),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2946,(R Z6491 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R Z643 u5 5),(R Z4028 u8 8),(R Z7775 u104 104),(R Z643 u5 5)⟩,⟨Z1527,(R Z4799 u8 8),Z1527,Z1527⟩,⟨(R u44 Z2436 44),(R (R Z5378 u36 36) u56 56),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3178,Z6730,Z3178,Z3178⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4228,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z4891 u8 8),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2627,Z5601,Z2627,Z2627⟩,⟨Z3297,(R Z6979 u88 88),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3614,Z7385,(R u65 Z30 65)⟩,⟨(R u21 (R u7 Z1160 7) 21),Z4526,(R u21 (R u7 Z1160 7) 21),(R u21 (R u7 Z1160 7) 21)⟩,⟨(R u57 Z2070 57),Z5099,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R Z2827 u56 56),(R Z6062 u98 98),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u1 Z424 1),Z3841,Z7702,(R u1 Z424 1)⟩,⟨(R u27 Z1404 27),Z4728,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2345,Z5244,Z2345,Z2345⟩,⟨(R u121 Z2978 121),(R Z6552 u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z679,Z4074,(R Z7807 u104 104),Z679⟩,⟨Z1543,(R Z4819 u8 8),Z1543,Z1543⟩,⟨(R u44 Z2452 44),Z5429,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3199,(R Z6825 u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u82 (R Z930 u66 66) 82),Z4286,(R u82 (R Z930 u66 66) 82),(R u82 (R Z930 u66 66) 82)⟩,⟨(R Z1789 u36 36),Z4928,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2677,(R Z5716 u36 36),Z2677,Z2677⟩,⟨Z3313,(R Z6997 u98 98),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3663,(R Z7642 u88 88),(R u65 Z118 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4572 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u74 Z2150 74),(R Z5128 u36 36),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨Z2854,Z6100,Z2854,Z2854⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z3880,(R (R Z7733 u98 98) u104 104),(R u74 (R Z507 u66 66) 74)⟩,⟨Z1476,(R Z4753 u8 8),Z1476,Z1476⟩,⟨Z2379,Z5293,Z2379,Z2379⟩,⟨(R u44 Z3072 44),(R Z6605 u104 104),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z717,Z4130,Z7840,Z717⟩,⟨(R u27 Z1570 27),(R Z4842 u8 8),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2537,(R Z5466 u36 36),Z2537,Z2537⟩,⟨Z3236,Z6852,Z3236,Z3236⟩⟩,⟨⟨(R u91 Z982 91),(R Z4332 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1868 u98 98) u108 108),Z4995,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2693,(R Z5772 u36 36),Z2693,Z2693⟩,⟨Z3375,(R Z7015 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z186,Z3746,(R (R Z7661 u88 88) u104 104),Z186⟩,⟨(R u82 (R u74 Z1347 74) 82),Z4632,(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨Z2222,(R Z5155 u36 36),Z2222,Z2222⟩,⟨(R u57 Z2929 57),(R (R Z6456 u88 88) u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z558 91),(R Z3996 u8 8),(R Z7757 u98 98),(R u91 Z558 91)⟩,⟨Z1507,(R Z4769 u8 8),Z1507,Z1507⟩,⟨Z2416,Z5334,Z2416,Z2416⟩,⟨(R u121 Z3132 121),Z6680,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R Z774 u71 71) u80 80),Z4180,(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨(R u16 Z1614 16),(R (R Z4863 u8 8) u36 36),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2578,Z5529,Z2578,Z2578⟩,⟨Z3267,(R Z6922 u98 98),Z3267,Z3267⟩⟩,⟨⟨Z1035,Z4400,Z1035,Z1035⟩,⟨(R u101 Z1897 101),Z5037,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u101 Z2734 101),Z5829,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3470,(R Z7338 u88 88),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3570,(R Z7360 u98 98),(R u1 Z10 1)⟩,⟨(R u82 Z1138 82),Z4486,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u37 (R u7 Z1973 7) 37),Z5085,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,⟨Z2796,(R Z5990 u98 98),Z2796,Z2796⟩⟩,⟨⟨(R Z298 u66 66),Z3814,(R Z7687 u88 88),(R Z298 u66 66)⟩,⟨(R u91 Z1392 91),Z4692,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2310 101),Z5201,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2950 57),(R Z6495 u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z648,(R (R Z4036 u8 8) u56 56),Z7786,Z648⟩,⟨Z1531,(R (R Z4803 u8 8) u36 36),Z1531,Z1531⟩,⟨(R u44 Z2440 44),Z5400,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3183,Z6770,Z3183,Z3183⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4246,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z4900 u8 8) u56 56),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2641,Z5636,Z2641,Z2641⟩,⟨Z3301,Z6983,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3620,Z7389,(R (R u65 Z34 65) u66 66)⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z4538 u56 56),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u121 Z2096 121),Z5104,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2833,Z6067,Z2833,Z2833⟩⟩,⟨⟨(R u65 Z443 65),Z3860,(R Z7708 u104 104),(R u65 Z443 65)⟩,⟨(R u91 Z1424 91),(R Z4736 u8 8),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2353 u38 38),(R Z5258 u36 36),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2982 121),(R Z6560 u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u16 Z686 16),Z4088,(R Z7811 u104 104),(R u16 Z686 16)⟩,⟨Z1547,(R Z4825 u8 8),Z1547,Z1547⟩,⟨Z2464,Z5436,Z2464,Z2464⟩,⟨Z3203,Z6830,Z3203,Z3203⟩⟩,⟨⟨(R u82 (R Z935 u66 66) 82),(R Z4300 u56 56),(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨Z1800,Z4940,Z1800,Z1800⟩,⟨Z2681,Z5736,Z2681,Z2681⟩,⟨Z3317,(R Z7001 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z141,Z3670,(R (R Z7647 u88 88) u98 98),Z141⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4580 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2174 44),Z5133,(R u44 Z2174 44),(R u44 Z2174 44)⟩,⟨Z2858,(R Z6248 u88 88),Z2858,Z2858⟩⟩,⟨⟨Z512,Z3886,(R Z7738 u98 98),Z512⟩,⟨(R Z1494 u85 85),(R Z4757 u8 8),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2388,Z5297,Z2388,Z2388⟩,⟨Z3096,(R Z6614 u104 104),Z3096,Z3096⟩⟩,⟨⟨(R u16 (R u7 Z726 7) 16),Z4148,Z7849,(R u16 (R u7 Z726 7) 16)⟩,⟨(R u91 Z1584 91),(R Z4850 u8 8),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2547,Z5481,Z2547,Z2547⟩,⟨Z3245,(R Z6857 u104 104),Z3245,Z3245⟩⟩,⟨⟨Z1008,Z4352,Z1008,Z1008⟩,⟨(R u37 Z1879 37),Z5005,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2697,(R (R Z5779 u36 36) u56 56),Z2697,Z2697⟩,⟨Z3382,Z7026,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3752,(R (R Z7665 u88 88) u104 104),(R Z190 u66 66)⟩,⟨(R u82 (R u74 Z1353 74) 82),Z4648,(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨(R u44 Z2229 44),Z5165,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2933 121),(R Z6469 u88 88),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u16 Z582 16),(R Z4004 u8 8),(R Z7761 u98 98),(R u16 Z582 16)⟩,⟨Z1511,(R Z4773 u8 8),Z1511,Z1511⟩,⟨Z2421,Z5341,Z2421,Z2421⟩,⟨(R u121 Z3142 121),Z6701,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u16 Z780 16),Z4192,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1621,(R (R Z4867 u8 8) u36 36),Z1621,Z1621⟩,⟨(R Z2588 u98 98),(R Z5544 u36 36),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3274,Z6927,Z3274,Z3274⟩⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z4414,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1902 101),Z5062,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2753,(R Z5849 u56 56),Z2753,Z2753⟩,⟨Z3509,(R Z7342 u88 88),Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3577,(R Z7371 u104 104),(R u1 Z17 1)⟩,⟨(R (R Z1145 u85 85) u88 88),Z4504,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u101 Z1998 101),Z5090,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2800,(R Z5998 u104 104),Z2800,Z2800⟩⟩,⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),Z3820,(R Z7692 u98 98),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨(R u27 Z1396 27),Z4708,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2317 101),Z5215,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2954 57),(R Z6504 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z666,(R Z4044 u8 8),Z7790,Z666⟩,⟨Z1535,(R Z4810 u8 8),Z1535,Z1535⟩,⟨(R u16 Z2444 16),Z5417,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3188,Z6776,Z3188,Z3188⟩⟩,⟨⟨(R u82 Z913 82),Z4256,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R (R Z1733 u36 36) u38 38),Z4904,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2647,(R Z5671 u36 36),Z2647,Z2647⟩,⟨Z3305,Z6988,Z3305,Z3305⟩⟩⟩,⟨⟨⟨Z88,Z3637,Z7396,Z88⟩,⟨Z1202,Z4546,Z1202,Z1202⟩,⟨(R u121 Z2109 121),Z5109,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2839,(R Z6071 u104 104),Z2839,Z2839⟩⟩,⟨⟨(R u74 Z488 74),Z3866,Z7718,(R u74 Z488 74)⟩,⟨(R u91 Z1428 91),(R (R Z4741 u8 8) u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2367,(R Z5269 u36 36),Z2367,Z2367⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6570 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u74 Z703 74),(R Z4108 u56 56),(R Z7816 u104 104),(R u74 Z703 74)⟩,⟨Z1552,(R Z4829 u8 8),Z1552,Z1552⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),Z5452,(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,⟨Z3207,(R Z6842 u98 98),Z3207,Z3207⟩⟩,⟨⟨(R u27 Z954 27),Z4314,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1813,Z4980,Z1813,Z1813⟩,⟨Z2685,(R Z5748 u56 56),Z2685,Z2685⟩,⟨Z3341,Z7006,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3692,(R (R Z7651 u88 88) u98 98),(R (R Z167 u8 8) u36 36)⟩,⟨Z1307,(R Z4588 u36 36),Z1307,Z1307⟩,⟨Z2207,Z5141,Z2207,Z2207⟩,⟨Z2896,(R Z6261 u104 104),Z2896,Z2896⟩⟩,⟨⟨(R u91 Z541 91),(R Z3978 u8 8),(R (R Z7743 u98 98) u104 104),(R u91 Z541 91)⟩,⟨(R Z1499 u85 85),(R Z4761 u8 8),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2401,Z5314,Z2401,Z2401⟩,⟨(R Z3102 u108 108),(R Z6622 u104 104),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u16 (R u7 Z733 7) 16),Z4156,(R u16 (R u7 Z733 7) 16),(R u16 (R u7 Z733 7) 16)⟩,⟨(R u91 Z1591 91),(R (R Z4855 u8 8) u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2562,Z5492,Z2562,Z2562⟩,⟨Z3252,(R Z6862 u104 104),Z3252,Z3252⟩⟩,⟨⟨(R Z1013 u18 18),Z4364,(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R u101 Z1889 101),(R Z5018 u36 36),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u37 Z2708 37),(R Z5787 u36 36),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3388,Z7032,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3757,(R Z7675 u88 88),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1379 91),(R Z4659 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2236 44),Z5176,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2938 121),(R Z6476 u88 88),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u74 Z605 74),(R (R Z4012 u8 8) u36 36),(R Z7766 u98 98),(R u74 Z605 74)⟩,⟨Z1515,(R (R Z4780 u8 8) u56 56),Z1515,Z1515⟩,⟨Z2428,Z5358,Z2428,Z2428⟩,⟨(R u121 Z3150 121),Z6720,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u16 Z787 16),Z4204,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u16 Z1626 16),(R (R Z4879 u8 8) u56 56),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2604,Z5569,Z2604,Z2604⟩,⟨Z3283,Z6931,Z3283,Z3283⟩⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z4428,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1940 101),Z5066,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z5869 u56 56),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,⟨Z3517,Z7347,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3593,(R Z7375 u104 104),(R u65 Z26 65)⟩,⟨(R u21 (R u7 Z1151 7) 21),(R Z4514 u36 36),(R u21 (R u7 Z1151 7) 21),(R u21 (R u7 Z1151 7) 21)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5095,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2804,Z6038,Z2804,Z2804⟩⟩,⟨⟨(R (R (R (R Z403 u71 71) u80 80) u88 88) u104 104),Z3830,(R Z7696 u98 98),(R (R (R (R Z403 u71 71) u80 80) u88 88) u104 104)⟩,⟨(R u27 Z1400 27),(R Z4720 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2329,Z5228,Z2329,Z2329⟩,⟨(R u121 Z2974 121),(R Z6536 u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z671,Z4060,(R Z7803 u104 104),Z671⟩,⟨Z1539,(R Z4815 u8 8),Z1539,Z1539⟩,⟨(R u44 (R u16 Z2448 16) 44),Z5422,(R u44 (R u16 Z2448 16) 44),(R u44 (R u16 Z2448 16) 44)⟩,⟨Z3195,(R Z6820 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u82 Z920 82),Z4272,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1782,Z4914,Z1782,Z1782⟩,⟨Z2662,Z5690,Z2662,Z2662⟩,⟨Z3309,(R Z6992 u98 98),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3644,(R Z7637 u88 88),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4556 u36 36),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u44 Z2119 44),(R Z5117 u36 36),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2845,Z6085,Z2845,Z2845⟩⟩,⟨⟨(R u74 Z498 74),Z3875,Z7722,(R u74 Z498 74)⟩,⟨Z1447,(R Z4749 u8 8),Z1447,Z1447⟩,⟨Z2374,(R Z5275 u36 36),Z2374,Z2374⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6584,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z707,Z4120,Z7835,Z707⟩,⟨(R u27 Z1559 27),(R Z4836 u8 8),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2519 121),(R Z5460 u56 56),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3211,(R Z6846 u98 98),Z3211,Z3211⟩⟩,⟨⟨(R u91 Z971 91),Z4324,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1854,Z4988,Z1854,Z1854⟩,⟨Z2689,(R Z5765 u36 36),Z2689,Z2689⟩,⟨Z3355,(R Z7011 u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z175,Z3727,(R Z7656 u88 88),Z175⟩,⟨(R (R Z1331 u10 10) u18 18),(R Z4608 u56 56),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R Z2217 u108 108),(R Z5151 u36 36),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R (R Z2911 u88 88) u104 104),Z6285,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u91 Z550 91),(R Z3988 u8 8),(R (R Z7747 u98 98) u104 104),(R u91 Z550 91)⟩,⟨Z1503,(R Z4765 u8 8),Z1503,Z1503⟩,⟨Z2411,Z5324,Z2411,Z2411⟩,⟨(R u57 Z3111 57),Z6662,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z766,Z4170,Z766,Z766⟩,⟨(R u91 Z1598 91),(R (R Z4859 u8 8) u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2567 u18 18),Z5509,(R Z2567 u18 18),(R Z2567 u18 18)⟩,⟨Z3260,Z6881,Z3260,Z3260⟩⟩,⟨⟨Z1025,Z4380,Z1025,Z1025⟩,⟨(R u101 Z1893 101),Z5026,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z5799,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3446,(R (R Z7333 u88 88) u98 98),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3783,(R Z7679 u88 88),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1383 91),Z4666,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2276,Z5181,Z2276,Z2276⟩,⟨(R u121 Z2942 121),(R Z6485 u88 88),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z628,(R Z4020 u8 8),(R Z7771 u104 104),Z628⟩,⟨Z1519,(R Z4785 u8 8),Z1519,Z1519⟩,⟨Z2432,Z5366,Z2432,Z2432⟩,⟨Z3167,Z6725,Z3167,Z3167⟩⟩,⟨⟨(R u16 Z796 16),Z4212,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z4885 u8 8) u56 56),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2618,Z5591,Z2618,Z2618⟩,⟨Z3293,(R (R Z6974 u88 88) u104 104),Z3293,Z3293⟩⟩,⟨⟨(R u21 Z1099 21),Z4448,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1959 37),Z5074,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2784,Z5954,Z2784,Z2784⟩,⟨Z3545,Z7351,Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3564,(R Z7357 u98 98),(R u1 Z6 1)⟩,⟨Z1110,Z4472,Z1110,Z1110⟩,⟨(R u37 Z1970 37),Z5082,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2793,(R Z5982 u88 88),Z2793,Z2793⟩⟩,⟨⟨(R Z294 u66 66),Z3810,(R Z7684 u88 88),(R Z294 u66 66)⟩,⟨(R u91 Z1389 91),(R Z4680 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2296 37),Z5190,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z2947 57),(R Z6492 u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z644 u5 5),(R Z4030 u8 8),Z7782,(R Z644 u5 5)⟩,⟨Z1528,(R Z4800 u8 8),Z1528,Z1528⟩,⟨Z2437,(R Z5381 u36 36),Z2437,Z2437⟩,⟨Z3179,(R Z6767 u88 88),Z3179,Z3179⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R Z4240 u56 56),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1659,(R (R Z4894 u8 8) u56 56),Z1659,Z1659⟩,⟨Z2630,Z5606,Z2630,Z2630⟩,⟨Z3298,(R Z6980 u88 88),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3615,Z7386,(R u65 Z31 65)⟩,⟨(R u21 (R u7 Z1162 7) 21),Z4528,(R u21 (R u7 Z1162 7) 21),(R u21 (R u7 Z1162 7) 21)⟩,⟨(R u57 Z2076 57),Z5100,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R Z2829 u56 56),(R Z6064 u98 98),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3854,Z7704,(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1421 91),Z4730,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2348,Z5251,Z2348,Z2348⟩,⟨(R u121 Z2979 121),(R Z6554 u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z680,Z4076,(R Z7808 u104 104),Z680⟩,⟨Z1544,(R (R Z4822 u8 8) u56 56),Z1544,Z1544⟩,⟨(R u44 (R u16 Z2453 16) 44),Z5430,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,⟨Z3200,(R Z6826 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u82 (R Z932 u66 66) 82),Z4288,(R u82 (R Z932 u66 66) 82),(R u82 (R Z932 u66 66) 82)⟩,⟨Z1796,Z4929,Z1796,Z1796⟩,⟨Z2678,Z5725,Z2678,Z2678⟩,⟨Z3314,(R Z6998 u98 98),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3665,(R (R Z7643 u88 88) u98 98),(R u65 Z129 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4574 u36 36) u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u74 Z2162 74),Z5129,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨Z2855,(R Z6245 u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z3881,(R Z7735 u98 98),(R u74 (R Z509 u66 66) 74)⟩,⟨Z1477,(R Z4754 u8 8),Z1477,Z1477⟩,⟨Z2380,(R Z5294 u56 56),Z2380,Z2380⟩,⟨Z3074,(R Z6606 u104 104),Z3074,Z3074⟩⟩,⟨⟨(R Z721 u80 80),Z4140,Z7843,(R Z721 u80 80)⟩,⟨(R u27 Z1571 27),(R (R Z4845 u8 8) u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2541,(R (R Z5469 u36 36) u56 56),Z2541,Z2541⟩,⟨Z3237,Z6853,Z3237,Z3237⟩⟩,⟨⟨Z985,Z4342,Z985,Z985⟩,⟨(R (R Z1869 u104 104) u108 108),Z4997,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2694,(R Z5773 u36 36),Z2694,Z2694⟩,⟨Z3376,Z7022,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z187,Z3747,(R (R Z7662 u88 88) u104 104),Z187⟩,⟨(R u82 (R u74 Z1350 74) 82),(R Z4636 u56 56),(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨(R u44 Z2224 44),(R Z5156 u36 36),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2930 121),(R Z6458 u88 88),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z560,(R Z3998 u8 8),(R Z7758 u98 98),Z560⟩,⟨Z1508,(R Z4770 u8 8),Z1508,Z1508⟩,⟨Z2417,Z5335,Z2417,Z2417⟩,⟨(R u121 Z3136 121),Z6688,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R (R Z775 u71 71) u80 80),Z4182,(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨Z1617,(R (R (R Z4864 u8 8) u36 36) u56 56),Z1617,Z1617⟩,⟨(R u82 Z2580 82),(R Z5532 u36 36),(R u82 Z2580 82),(R u82 Z2580 82)⟩,⟨Z3268,Z6923,Z3268,Z3268⟩⟩,⟨⟨(R Z1040 u88 88),(R Z4408 u56 56),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u101 Z1898 101),(R Z5038 u56 56),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2738 101),Z5840,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3472,(R Z7339 u88 88),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3572,(R Z7361 u98 98),(R u1 Z11 1)⟩,⟨(R u82 Z1139 82),Z4488,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u37 (R u7 Z1974 7) 37),Z5086,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,⟨Z2797,Z5993,Z2797,Z2797⟩⟩,⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),Z3816,(R Z7688 u98 98),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨(R u91 Z1393 91),(R Z4696 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2311 101),Z5205,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2951 57),(R Z6496 u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z654,(R Z4038 u8 8),Z7787,Z654⟩,⟨Z1532,(R Z4805 u8 8),Z1532,Z1532⟩,⟨(R u44 Z2441 44),Z5401,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3184,(R Z6771 u104 104),Z3184,Z3184⟩⟩,⟨⟨(R u65 Z872 65),Z4248,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z4901 u8 8),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2642,Z5656,Z2642,Z2642⟩,⟨Z3302,(R Z6984 u104 104),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,Z7392,(R u1 Z36 1)⟩,⟨(R (R (R Z1197 u71 71) u85 85) u88 88),(R Z4540 u56 56),(R (R (R Z1197 u71 71) u85 85) u88 88),(R (R (R Z1197 u71 71) u85 85) u88 88)⟩,⟨(R u121 Z2100 121),(R Z5105 u36 36),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2834,Z6068,Z2834,Z2834⟩⟩,⟨⟨(R u65 Z447 65),Z3861,(R Z7709 u104 104),(R u65 Z447 65)⟩,⟨(R u91 Z1425 91),(R Z4737 u8 8),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2355 u38 38),Z5259,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z2998,(R Z6564 u98 98),Z2998,Z2998⟩⟩,⟨⟨(R u16 Z687 16),Z4092,(R Z7812 u104 104),(R u16 Z687 16)⟩,⟨Z1548,(R Z4826 u8 8),Z1548,Z1548⟩,⟨(R (R Z2482 u104 104) u108 108),Z5441,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3204,(R Z6831 u104 104),Z3204,Z3204⟩⟩,⟨⟨Z936,Z4304,Z936,Z936⟩,⟨Z1801,Z4945,Z1801,Z1801⟩,⟨Z2682,Z5737,Z2682,Z2682⟩,⟨Z3322,Z7003,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3689,(R (R Z7648 u88 88) u98 98),(R (R Z163 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4582 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2175 44),Z5135,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2886,Z6250,Z2886,Z2886⟩⟩,⟨⟨(R u27 Z518 27),Z3891,(R Z7739 u98 98),(R u27 Z518 27)⟩,⟨(R Z1495 u85 85),(R (R Z4758 u8 8) u36 36),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2389,Z5300,Z2389,Z2389⟩,⟨(R Z3099 u108 108),(R Z6618 u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u16 Z728 16),(R Z4150 u36 36),Z7850,(R u16 Z728 16)⟩,⟨(R u91 Z1585 91),(R Z4851 u8 8),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2553,Z5487,Z2553,Z2553⟩,⟨Z3246,(R Z6858 u104 104),Z3246,Z3246⟩⟩,⟨⟨(R Z1010 u18 18),(R Z4356 u56 56),(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R u37 Z1880 37),Z5010,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2699,(R Z5782 u36 36),Z2699,Z2699⟩,⟨Z3384,Z7027,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3753,(R (R Z7666 u88 88) u104 104),(R Z191 u66 66)⟩,⟨(R u27 Z1364 27),Z4652,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u44 Z2230 44),Z5171,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2934 121),(R Z6470 u88 88),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),(R Z4006 u8 8),(R Z7762 u98 98),(R u44 (R u16 Z583 16) 44)⟩,⟨Z1512,(R (R Z4774 u8 8) u36 36),Z1512,Z1512⟩,⟨Z2424,Z5345,Z2424,Z2424⟩,⟨(R u121 Z3143 121),Z6706,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u16 Z781 16),Z4196,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u16 Z1622 16),(R Z4869 u8 8),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2594,(R (R Z5547 u36 36) u56 56),Z2594,Z2594⟩,⟨Z3276,Z6928,Z3276,Z3276⟩⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z4416,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1903 101),(R Z5063 u36 36),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2758,Z5850,Z2758,Z2758⟩,⟨Z3510,(R Z7343 u98 98),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3579,(R Z7372 u104 104),(R (R u1 Z18 1) u5 5)⟩,⟨Z1148,Z4506,Z1148,Z1148⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z5091,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2801,(R Z5999 u104 104),Z2801,Z2801⟩⟩,⟨⟨(R (R (R Z400 u71 71) u80 80) u88 88),Z3823,(R Z7693 u98 98),(R (R (R Z400 u71 71) u80 80) u88 88)⟩,⟨(R u27 Z1397 27),(R Z4710 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2320 101),(R Z5218 u56 56),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2955 57),Z6520,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z668,(R Z4046 u8 8),Z7791,Z668⟩,⟨Z1536,(R Z4811 u8 8),Z1536,Z1536⟩,⟨(R u16 Z2445 16),Z5418,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3192,Z6778,Z3192,Z3192⟩⟩,⟨⟨(R u82 Z914 82),Z4260,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R (R Z1734 u36 36) u38 38),Z4909,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2649,Z5680,Z2649,Z2649⟩,⟨Z3306,Z6989,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3639,(R (R Z7633 u88 88) u98 98),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1203,Z4548,Z1203,Z1203⟩,⟨Z2112,Z5113,Z2112,Z2112⟩,⟨Z2840,(R Z6072 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u74 Z491 74),Z3868,Z7719,(R u74 Z491 74)⟩,⟨(R u91 Z1429 91),(R Z4744 u8 8),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2368,(R Z5270 u36 36),Z2368,Z2368⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6572 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u74 Z704 74),Z4112,(R Z7817 u104 104),(R u74 Z704 74)⟩,⟨Z1553,(R Z4831 u8 8),Z1553,Z1553⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),(R Z5454 u36 36),(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,⟨Z3208,(R Z6843 u98 98),Z3208,Z3208⟩⟩,⟨⟨(R u91 Z964 91),Z4316,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1814,(R Z4981 u36 36),Z1814,Z1814⟩,⟨Z2686,(R Z5749 u56 56),Z2686,Z2686⟩,⟨Z3351,Z7007,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z172,Z3694,(R (R Z7652 u88 88) u104 104),Z172⟩,⟨(R (R Z1328 u10 10) u18 18),Z4592,(R (R Z1328 u10 10) u18 18),(R (R Z1328 u10 10) u18 18)⟩,⟨Z2209,(R Z5144 u56 56),Z2209,Z2209⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z6262 u104 104),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u91 Z544 91),(R Z3980 u8 8),(R (R Z7744 u98 98) u104 104),(R u91 Z544 91)⟩,⟨Z1500,(R Z4762 u8 8),Z1500,Z1500⟩,⟨Z2403,Z5316,Z2403,Z2403⟩,⟨(R Z3103 u108 108),(R Z6624 u104 104),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u7 Z738 7),Z4160,(R u7 Z738 7),(R u7 Z738 7)⟩,⟨(R u91 Z1592 91),(R Z4856 u8 8),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2563 u18 18),Z5493,(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨Z3253,Z6871,Z3253,Z3253⟩⟩,⟨⟨(R Z1015 u18 18),Z4368,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R u101 Z1890 101),(R Z5020 u36 36),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z5788 u36 36),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3390,Z7033,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z247,Z3775,(R Z7676 u88 88),Z247⟩,⟨(R u91 Z1380 91),(R Z4660 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2239 44),Z5177,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2939 121),(R Z6480 u88 88),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4014 u8 8),(R Z7767 u98 98),(R (R Z616 u80 80) u108 108)⟩,⟨Z1516,(R Z4781 u8 8),Z1516,Z1516⟩,⟨Z2429,Z5361,Z2429,Z2429⟩,⟨Z3155,(R Z6721 u98 98),Z3155,Z3155⟩⟩,⟨⟨(R u16 Z789 16),Z4206,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1628,(R Z4882 u8 8),Z1628,Z1628⟩,⟨Z2613,Z5570,Z2613,Z2613⟩,⟨(R Z3288 u56 56),(R Z6971 u88 88),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z1095,(R Z4432 u36 36),Z1095,Z1095⟩,⟨(R u101 Z1941 101),Z5070,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z5870 u56 56),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,⟨Z3519,Z7348,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3596,(R Z7376 u104 104),(R u65 Z27 65)⟩,⟨(R u21 Z1152 21),(R Z4516 u36 36),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z5096,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨Z2805,Z6040,Z2805,Z2805⟩⟩,⟨⟨(R (R (R (R Z404 u71 71) u80 80) u88 88) u104 104),Z3833,(R Z7697 u104 104),(R (R (R (R Z404 u71 71) u80 80) u88 88) u104 104)⟩,⟨(R u27 Z1401 27),Z4722,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2335,Z5235,Z2335,Z2335⟩,⟨(R u121 Z2975 121),(R (R Z6538 u98 98) u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u16 Z673 16),Z4064,(R Z7804 u104 104),(R u16 Z673 16)⟩,⟨Z1540,(R (R Z4816 u8 8) u36 36),Z1540,Z1540⟩,⟨Z2449,Z5424,Z2449,Z2449⟩,⟨Z3196,(R (R Z6821 u88 88) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u82 Z922 82),(R Z4276 u36 36),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R Z1786 u36 36),Z4924,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2674,Z5691,Z2674,Z2674⟩,⟨Z3310,(R (R Z6993 u98 98) u104 104),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3645,(R Z7638 u88 88),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4560 u36 36),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u44 Z2128 44),Z5120,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2849,Z6090,Z2849,Z2849⟩⟩,⟨⟨(R u74 Z501 74),Z3876,Z7724,(R u74 Z501 74)⟩,⟨(R u21 Z1455 21),(R Z4750 u8 8),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2376,(R Z5276 u36 36),Z2376,Z2376⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6590,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u74 Z714 74),Z4124,Z7836,(R u74 Z714 74)⟩,⟨(R u27 Z1560 27),(R Z4837 u8 8),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2523 121),Z5461,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3232,(R Z6847 u98 98),Z3232,Z3232⟩⟩,⟨⟨(R u91 Z973 91),Z4326,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z4991,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2690,(R Z5767 u36 36),Z2690,Z2690⟩,⟨Z3359,(R Z7012 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z176,Z3742,(R Z7657 u88 88),Z176⟩,⟨(R (R Z1332 u10 10) u18 18),Z4612,(R (R Z1332 u10 10) u18 18),(R (R Z1332 u10 10) u18 18)⟩,⟨(R Z2219 u108 108),(R Z5152 u36 36),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2916 57),(R Z6450 u88 88),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u91 Z554 91),(R Z3990 u8 8),(R Z7754 u98 98),(R u91 Z554 91)⟩,⟨Z1504,(R Z4766 u8 8),Z1504,Z1504⟩,⟨Z2412,Z5328,Z2412,Z2412⟩,⟨(R u57 Z3112 57),Z6665,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R (R Z771 u71 71) u80 80),Z4172,(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨Z1603,(R (R Z4860 u8 8) u36 36),Z1603,Z1603⟩,⟨Z2568,Z5521,Z2568,Z2568⟩,⟨Z3262,Z6882,Z3262,Z3262⟩⟩,⟨⟨(R u82 Z1029 82),(R Z4384 u36 36),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u101 Z1894 101),Z5029,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z5817,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3447,(R Z7334 u88 88),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z3784,(R Z7680 u88 88),(R (R Z272 u5 5) u38 38)⟩,⟨(R u91 Z1384 91),Z4668,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2278 37),(R Z5183 u56 56),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2943 121),(R Z6487 u88 88),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z639 u5 5),(R Z4022 u8 8),(R Z7772 u104 104),(R Z639 u5 5)⟩,⟨Z1520,(R (R Z4789 u8 8) u36 36),Z1520,Z1520⟩,⟨Z2433,(R Z5369 u56 56),Z2433,Z2433⟩,⟨Z3172,Z6726,Z3172,Z3172⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R Z4216 u36 36),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R Z1654 u88 88),(R Z4886 u8 8),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2621,Z5593,Z2621,Z2621⟩,⟨Z3294,(R Z6976 u88 88),Z3294,Z3294⟩⟩,⟨⟨(R u21 Z1103 21),Z4452,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u37 Z1960 37),Z5075,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2788,Z5955,Z2788,Z2788⟩,⟨Z3546,Z7352,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3566,(R Z7358 u98 98),(R u1 Z7 1)⟩,⟨Z1111,(R Z4476 u36 36),Z1111,Z1111⟩,⟨(R u37 (R u7 Z1971 7) 37),Z5083,(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,⟨Z2794,(R Z5984 u88 88),Z2794,Z2794⟩⟩,⟨⟨(R Z295 u66 66),Z3811,(R Z7685 u88 88),(R Z295 u66 66)⟩,⟨(R u91 Z1390 91),Z4684,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2304 101),Z5195,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2948 57),(R Z6493 u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z645,(R Z4032 u8 8),Z7783,Z645⟩,⟨Z1529,(R Z4801 u8 8),Z1529,Z1529⟩,⟨Z2438,Z5390,Z2438,Z2438⟩,⟨Z3180,Z6768,Z3180,Z3180⟩⟩,⟨⟨Z830,Z4242,Z830,Z830⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z4898 u8 8) u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2632,(R Z5608 u36 36),Z2632,Z2632⟩,⟨Z3299,(R Z6981 u88 88),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3616,Z7387,(R u65 Z32 65)⟩,⟨(R u21 (R u7 Z1164 7) 21),Z4532,(R u21 (R u7 Z1164 7) 21),(R u21 (R u7 Z1164 7) 21)⟩,⟨Z2086,Z5101,Z2086,Z2086⟩,⟨(R Z2830 u56 56),Z6065,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3858,(R Z7706 u104 104),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1422 91),Z4732,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2350 u38 38),Z5253,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2980 121),(R Z6556 u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z681,Z4080,(R Z7809 u104 104),Z681⟩,⟨Z1545,(R Z4823 u8 8),Z1545,Z1545⟩,⟨(R u44 (R u16 Z2454 16) 44),Z5431,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,⟨Z3201,(R Z6827 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u82 (R Z933 u66 66) 82),Z4292,(R u82 (R Z933 u66 66) 82),(R u82 (R Z933 u66 66) 82)⟩,⟨Z1797,Z4930,Z1797,Z1797⟩,⟨Z2679,(R Z5734 u56 56),Z2679,Z2679⟩,⟨Z3315,(R Z6999 u98 98),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3666,(R (R (R Z7644 u88 88) u98 98) u104 104),(R u65 Z130 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4576 u36 36) u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R Z2164 u98 98) u108 108),Z5131,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2856,(R Z6246 u88 88),Z2856,Z2856⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z3882,(R Z7736 u98 98),(R u74 (R Z510 u66 66) 74)⟩,⟨Z1483,(R Z4755 u8 8),Z1483,Z1483⟩,⟨Z2381,Z5295,Z2381,Z2381⟩,⟨Z3089,(R Z6607 u104 104),Z3089,Z3089⟩⟩,⟨⟨Z724,Z4142,Z7846,Z724⟩,⟨(R u27 Z1572 27),(R Z4847 u8 8),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2542,(R Z5470 u36 36),Z2542,Z2542⟩,⟨Z3239,Z6854,Z3239,Z3239⟩⟩,⟨⟨Z989,Z4344,Z989,Z989⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z4999,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨Z2695,(R (R Z5775 u36 36) u56 56),Z2695,Z2695⟩,⟨Z3378,Z7023,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3749,(R (R Z7663 u88 88) u104 104),(R Z188 u66 66)⟩,⟨(R u82 Z1351 82),Z4640,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u44 Z2226 44),(R Z5161 u56 56),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2931 121),(R (R Z6462 u88 88) u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z565,(R Z4000 u8 8),(R Z7759 u98 98),Z565⟩,⟨Z1509,(R Z4771 u8 8),Z1509,Z1509⟩,⟨Z2418,Z5337,Z2418,Z2418⟩,⟨(R u121 Z3137 121),Z6698,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z776 u71 71),Z4184,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u16 Z1618 16),(R (R Z4865 u8 8) u36 36),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u82 Z2582 82),Z5535,(R u82 Z2582 82),(R u82 Z2582 82)⟩,⟨Z3270,(R Z6924 u104 104),Z3270,Z3270⟩⟩,⟨⟨(R u21 Z1044 21),Z4410,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1899 101),Z5039,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2740 101),(R Z5847 u56 56),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3475,(R Z7340 u88 88),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3574,(R Z7362 u104 104),(R u1 Z15 1)⟩,⟨(R u82 Z1140 82),Z4496,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u101 Z1995 101),Z5088,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2798,Z5995,Z2798,Z2798⟩⟩,⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),Z3817,(R (R Z7689 u98 98) u104 104),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨Z1394,Z4700,Z1394,Z1394⟩,⟨(R u101 Z2313 101),Z5208,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2952 57),Z6498,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z660,(R Z4040 u8 8),Z7788,Z660⟩,⟨Z1533,(R Z4806 u8 8),Z1533,Z1533⟩,⟨(R u44 (R u16 Z2442 16) 44),Z5402,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,⟨Z3186,Z6773,Z3186,Z3186⟩⟩,⟨⟨(R u82 Z910 82),Z4250,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z4902 u8 8),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2644,Z5661,Z2644,Z2644⟩,⟨Z3303,Z6986,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,Z7393,(R u1 Z39 1)⟩,⟨(R (R (R Z1198 u71 71) u85 85) u88 88),Z4542,(R (R (R Z1198 u71 71) u85 85) u88 88),(R (R (R Z1198 u71 71) u85 85) u88 88)⟩,⟨(R u121 Z2102 121),Z5106,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2836,(R Z6069 u104 104),Z2836,Z2836⟩⟩,⟨⟨(R u65 Z450 65),Z3862,(R Z7710 u104 104),(R u65 Z450 65)⟩,⟨(R u91 Z1426 91),(R Z4738 u8 8),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2356,Z5261,Z2356,Z2356⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6566 u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z691,Z4096,(R Z7814 u104 104),Z691⟩,⟨Z1549,(R Z4827 u8 8),Z1549,Z1549⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),Z5443,(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,⟨Z3205,(R Z6839 u98 98),Z3205,Z3205⟩⟩,⟨⟨(R u27 Z941 27),Z4308,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1811,Z4967,Z1811,Z1811⟩,⟨Z2683,(R Z5739 u56 56),Z2683,Z2683⟩,⟨Z3326,Z7004,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3690,(R (R Z7649 u88 88) u98 98),(R (R Z164 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4584 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2181,Z5136,Z2181,Z2181⟩,⟨Z2887,Z6258,Z2887,Z2887⟩⟩,⟨⟨(R u27 Z522 27),(R Z3974 u8 8),(R Z7740 u98 98),(R u27 Z522 27)⟩,⟨Z1496,(R Z4759 u8 8),Z1496,Z1496⟩,⟨Z2392,Z5304,Z2392,Z2392⟩,⟨Z3100,(R Z6620 u104 104),Z3100,Z3100⟩⟩,⟨⟨(R u16 (R u7 Z729 7) 16),(R Z4152 u36 36),(R u16 (R u7 Z729 7) 16),(R u16 (R u7 Z729 7) 16)⟩,⟨(R u91 Z1586 91),(R Z4852 u8 8),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2555,(R Z5490 u56 56),Z2555,Z2555⟩,⟨Z3247,(R Z6860 u104 104),Z3247,Z3247⟩⟩,⟨⟨(R Z1011 u18 18),Z4360,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R u37 Z1885 37),(R Z5013 u36 36),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2700,(R (R Z5783 u36 36) u56 56),Z2700,Z2700⟩,⟨Z3385,Z7028,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3754,(R Z7673 u88 88),(R Z193 u66 66)⟩,⟨(R u27 Z1377 27),Z4656,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2233 44),Z5173,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2935 121),(R Z6471 u88 88),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),(R Z4008 u8 8),(R Z7763 u98 98),(R u44 (R u16 Z584 16) 44)⟩,⟨Z1513,(R Z4776 u8 8),Z1513,Z1513⟩,⟨Z2425,Z5352,Z2425,Z2425⟩,⟨(R u121 Z3144 121),Z6715,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u16 Z783 16),Z4198,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u16 Z1623 16),(R (R Z4872 u8 8) u56 56),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2597,(R Z5550 u36 36),Z2597,Z2597⟩,⟨Z3277,Z6929,Z3277,Z3277⟩⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z4420,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1904 101),Z5064,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2771,Z5851,Z2771,Z2771⟩,⟨Z3512,Z7344,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,(R Z7373 u104 104),(R u65 Z24 65)⟩,⟨(R u21 Z1149 21),Z4508,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z5092 u36 36),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2802,Z6026,Z2802,Z2802⟩⟩,⟨⟨(R (R (R Z401 u71 71) u80 80) u104 104),Z3824,(R Z7694 u98 98),(R (R (R Z401 u71 71) u80 80) u104 104)⟩,⟨(R u27 Z1398 27),(R Z4712 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2322 101),Z5221,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2956 57),Z6525,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z669,(R Z4048 u8 8),Z7793,Z669⟩,⟨Z1537,(R Z4813 u8 8),Z1537,Z1537⟩,⟨(R u44 Z2446 44),Z5419,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3193,(R Z6818 u88 88),Z3193,Z3193⟩⟩,⟨⟨(R u82 Z916 82),Z4264,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R (R Z1735 u36 36) u38 38),Z4910,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2651,Z5684,Z2651,Z2651⟩,⟨Z3307,Z6990,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3641,(R Z7634 u88 88),(R u1 Z92 1)⟩,⟨Z1206,Z4550,Z1206,Z1206⟩,⟨Z2117,Z5115,Z2117,Z2117⟩,⟨Z2841,Z6078,Z2841,Z2841⟩⟩,⟨⟨(R u74 Z495 74),Z3873,Z7720,(R u74 Z495 74)⟩,⟨(R u91 Z1430 91),(R (R Z4747 u8 8) u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2369,(R (R Z5273 u36 36) u56 56),Z2369,Z2369⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6578,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z705,Z4114,Z7833,Z705⟩,⟨(R u27 Z1554 27),(R (R Z4834 u8 8) u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2490 57),Z5457,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3209,(R Z6844 u98 98),Z3209,Z3209⟩⟩,⟨⟨(R u91 Z967 91),Z4320,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1815,Z4982,Z1815,Z1815⟩,⟨Z2687,(R Z5760 u36 36),Z2687,Z2687⟩,⟨Z3352,Z7008,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z173,Z3696,(R Z7654 u88 88),Z173⟩,⟨(R Z1329 u18 18),Z4596,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2211,Z5146,Z2211,Z2211⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6263 u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u91 Z546 91),(R Z3982 u8 8),(R (R Z7745 u98 98) u104 104),(R u91 Z546 91)⟩,⟨Z1501,(R Z4763 u8 8),Z1501,Z1501⟩,⟨Z2404,Z5320,Z2404,Z2404⟩,⟨Z3105,(R Z6626 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u7 Z739 7),Z4162,(R u7 Z739 7),(R u7 Z739 7)⟩,⟨(R u91 Z1596 91),(R Z4857 u8 8),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2564 u18 18),Z5494,(R Z2564 u18 18),(R Z2564 u18 18)⟩,⟨Z3257,Z6875,Z3257,Z3257⟩⟩,⟨⟨(R u82 Z1018 82),Z4370,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u101 Z1891 101),Z5021,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u37 Z2712 37),Z5789,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3441,Z7035,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3776,(R Z7677 u88 88),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1381 91),Z4662,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2242 44),Z5178,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2940 121),(R Z6482 u88 88),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z618,(R Z4016 u8 8),(R Z7768 u98 98),Z618⟩,⟨Z1517,(R Z4782 u8 8),Z1517,Z1517⟩,⟨Z2430,(R Z5363 u36 36),Z2430,Z2430⟩,⟨Z3158,Z6722,Z3158,Z3158⟩⟩,⟨⟨(R u16 Z790 16),Z4208,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1636,(R Z4883 u8 8),Z1636,Z1636⟩,⟨Z2615,Z5571,Z2615,Z2615⟩,⟨Z3291,(R (R Z6972 u88 88) u98 98),Z3291,Z3291⟩⟩,⟨⟨(R u21 Z1097 21),Z4436,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R (R Z1957 u98 98) u104 104),Z5072,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z5871 u56 56),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,⟨Z3524,Z7349,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3603,Z7383,(R u65 Z28 65)⟩,⟨(R u7 Z1154 7),Z4520,(R u7 Z1154 7),(R u7 Z1154 7)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z5097,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2806,(R Z6054 u88 88),Z2806,Z2806⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z3835,Z7699,(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u27 Z1402 27),Z4724,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2341,(R Z5237 u36 36),Z2341,Z2341⟩,⟨(R u121 Z2976 121),(R (R Z6540 u98 98) u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u16 Z674 16),Z4068,(R Z7805 u104 104),(R u16 Z674 16)⟩,⟨Z1541,(R Z4817 u8 8),Z1541,Z1541⟩,⟨(R u16 Z2450 16),(R Z5427 u56 56),(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3197,(R Z6823 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u82 Z924 82),Z4280,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R Z1787 u36 36),Z4925,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2675,(R Z5710 u36 36),Z2675,Z2675⟩,⟨Z3311,(R Z6995 u98 98),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3651,(R Z7639 u88 88),(R u65 Z116 65)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4564 u36 36),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u44 Z2131 44),Z5124,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨Z2850,Z6093,Z2850,Z2850⟩⟩,⟨⟨(R u74 Z504 74),Z3877,Z7731,(R u74 Z504 74)⟩,⟨(R u21 Z1467 21),(R Z4751 u8 8),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2377,Z5285,Z2377,Z2377⟩,⟨Z3052,Z6598,Z3052,Z3052⟩⟩,⟨⟨(R u74 Z715 74),Z4126,Z7837,(R u74 Z715 74)⟩,⟨(R u27 Z1565 27),(R Z4838 u8 8),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2525 121),Z5462,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3233,(R Z6848 u104 104),Z3233,Z3233⟩⟩,⟨⟨(R u91 Z977 91),Z4328,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R Z4992 u36 36),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨Z2691,(R (R Z5770 u36 36) u56 56),Z2691,Z2691⟩,⟨Z3372,(R Z7013 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z184,Z3743,(R Z7658 u88 88),Z184⟩,⟨(R u82 Z1344 82),Z4616,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R Z2220 u108 108),(R (R Z5153 u36 36) u56 56),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2923 57),(R Z6452 u88 88),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u91 Z555 91),(R Z3992 u8 8),(R Z7755 u98 98),(R u91 Z555 91)⟩,⟨Z1505,(R Z4767 u8 8),Z1505,Z1505⟩,⟨Z2414,Z5329,Z2414,Z2414⟩,⟨(R u57 Z3117 57),Z6670,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R (R Z772 u71 71) u80 80),(R Z4176 u56 56),(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨Z1606,(R (R Z4861 u8 8) u36 36),Z1606,Z1606⟩,⟨(R u82 Z2571 82),Z5525,(R u82 Z2571 82),(R u82 Z2571 82)⟩,⟨Z3264,(R Z6920 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u82 Z1030 82),Z4392,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u101 Z1895 101),Z5033,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2729 101),(R Z5819 u56 56),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3449,(R (R Z7335 u88 88) u104 104),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z287,Z3786,(R Z7681 u88 88),Z287⟩,⟨(R u91 Z1385 91),Z4670,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2284 37),Z5184,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2944 121),(R Z6489 u88 88),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z640 u5 5),(R Z4024 u8 8),(R Z7773 u104 104),(R Z640 u5 5)⟩,⟨Z1521,(R Z4792 u8 8),Z1521,Z1521⟩,⟨Z2434,Z5370,Z2434,Z2434⟩,⟨Z3173,Z6728,Z3173,Z3173⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4224,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z4887 u8 8),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2623,Z5596,Z2623,Z2623⟩,⟨Z3295,(R Z6977 u88 88),Z3295,Z3295⟩⟩,⟨⟨(R u21 Z1104 21),(R Z4456 u56 56),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 Z1961 37),Z5076,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2790,Z5956,Z2790,Z2790⟩,⟨Z3550,(R Z7353 u98 98),Z3550,Z3550⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39118 ok39118)
