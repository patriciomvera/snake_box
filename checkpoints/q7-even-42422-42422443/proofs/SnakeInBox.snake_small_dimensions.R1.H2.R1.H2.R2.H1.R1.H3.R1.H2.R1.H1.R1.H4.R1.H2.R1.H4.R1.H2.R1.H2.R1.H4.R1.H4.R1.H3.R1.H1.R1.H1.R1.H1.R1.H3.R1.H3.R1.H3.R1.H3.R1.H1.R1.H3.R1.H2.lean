import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s26255 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144021520219095098) (lf 57349) (lf 57349)) (node (lf 1482931) (lf 13289021510) (lf 1482931) (lf 1482931)) (node (lf 9298167940976811344028) (lf 107763145932836) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 141304224719085)) (node (node (lf 1171597) (lf 8412426952121298173980) (lf 1171597) (lf 1171597)) (node (lf 33539064504349) (lf 693631313797922828) (lf 33539064504349) (lf 33539064504349)) (node (lf 9003074083391570215076) (lf 120959567364166) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391763)) (node (node (lf 10537361549) (lf 9372062967922403770396) (lf 10537361549) (lf 10537361549)) (node (lf 1630279) (lf 8781650055176219508748) (lf 1630279) (lf 1630279)) (node (lf 130307497500845) (lf 1062970465587003452) (lf 130307497500845) (lf 130307497500845)) (lf 3244383)) (node (node (lf 6912598055) (lf 9297996781644673400884) (lf 6912598055) (lf 6912598055)) (node (lf 14430150867) (lf 8707863079980758712334) (lf 14430150867) (lf 14430150867)) (node (lf 8389599349) (lf 8707863122861712195676) (lf 8389599349) (lf 8389599349)) (lf 963877533110681628))) (node (node (node (lf 873787397950750854) (lf 126457260564582) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 1515699) (lf 130849870561328) (lf 1515699) (lf 1515699)) (node (lf 140202699579551) (lf 882795691481989156) (lf 140202699579551) (lf 140202699579551)) (lf 141304358985919)) (node (node (lf 12147990681) (lf 1008900885000323100) (lf 12147990681) (lf 12147990681)) (node (lf 95509714830349899516968988) (lf 9395732492) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9076870067985174806694) (lf 127558247841886) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424553)) (node (node (lf 105014032031887) (lf 9150422822457658785832) (lf 105014032031887) (lf 105014032031887)) (node (lf 15638012101) (lf 7305649321597894688782) (lf 15638012101) (lf 15638012101)) (node (lf 140203773485231) (lf 1153029265336959044) (lf 140203773485231) (lf 140203773485231)) (lf 3457393)) (node (node (lf 128104447402149) (lf 9298122889031309770816) (lf 128104447402149) (lf 128104447402149)) (node (lf 16443482325) (lf 10335158298) (lf 16443482325) (lf 16443482325)) (lf 16980549813) (lf 878307491728326696))) (node (node (node (lf 1253511) (lf 125359359549540) (lf 1253511) (lf 1253511)) (node (lf 4362543157) (lf 1112516664597741638) (lf 4362543157) (lf 4362543157)) (node (lf 15369789603) (lf 8781641061171104284708) (lf 15369789603) (lf 15369789603)) (lf 8658067521)) (node (node (lf 10671546515) (lf 6862999529118679597084) (lf 10671546515) (lf 10671546515)) (node (lf 17114325167) (lf 1062926485121531916) (lf 17114325167) (lf 17114325167)) (node (lf 128108608430249) (lf 108857020432432) (lf 128108608430249) (lf 128108608430249)) (lf 3375425)) (node (node (lf 158333969612828) (lf 7084333445201925619756) (lf 158333969612828) (lf 158333969612828)) (node (lf 1695883) (lf 140747018862606) (lf 1695883) (lf 1695883)) (node (lf 8657952849) (lf 1071965570347958342) (lf 8657952849) (lf 8657952849)) (lf 3441021)) (node (node (lf 59926403915789) (lf 1008923978502946900) (lf 59926403915789) (lf 59926403915789)) (node (lf 8120885273) (lf 1071941381091885082) (lf 8120885273) (lf 8120885273)) (lf 141303956283625) (lf 954870334929666092))) (node (node (node (lf 1155085) (lf 6346382606463792283672) (lf 1155085) (lf 1155085)) (node (lf 12416524441) (lf 6051171644292049518604) (lf 12416524441) (lf 12416524441)) (node (lf 130307497681061) (lf 13288128572) (lf 130307497681061) (lf 130307497681061)) (lf 1157563659344150720)) (node (node (lf 6862900449933387776138) (lf 1135017067730141212) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1614019) (lf 8117459182130410602508) (lf 1614019) (lf 1614019)) (node (lf 16846266603) (lf 1044957166320730160) (lf 16846266603) (lf 16846266603)) (lf 3195211)) (node (node (lf 99517145063587) (lf 1117002670294368300) (lf 99517145063587) (lf 99517145063587)) (node (lf 7449747535) (lf 8191237152325639897102) (lf 7449747535) (lf 7449747535)) (node (lf 958563) (lf 999920069864292432) (lf 958563) (lf 958563)) (lf 963877532842246168)) (node (node (lf 130854635823246) (lf 98415686582284) (lf 130854635823246) (lf 130854635823246)) (node (lf 9224371956933029675162) (lf 999883785980477466) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17114816747) (lf 109964250480692)))) (node (node (node (node (lf 548871) (lf 963877535526600768) (lf 548871) (lf 548871)) (node (lf 1482805) (lf 14899634270) (lf 1482805) (lf 1482805)) (node (lf 1826911) (lf 122056797306916) (lf 1826911) (lf 1826911)) (lf 1153060609606975724)) (node (node (lf 1237139) (lf 1008898685977034780) (lf 1237139) (lf 1237139)) (node (lf 68723570860061) (lf 8781343810401557757964) (lf 68723570860061) (lf 68723570860061)) (node (lf 108203214782563847118798886) (lf 130855172161606) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391773)) (node (node (lf 120956816408716) (lf 1008900885134540830) (lf 120956816408716) (lf 120956816408716)) (node (lf 12027736550504384708614) (lf 8781713105571002810380) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1067481769849749676) (lf 891820483728162884) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3375461)) (node (node (lf 15503515811) (lf 1135030263480287284) (lf 15503515811) (lf 15503515811)) (node (lf 14430134419) (lf 8781695092272004923406) (lf 14430134419) (lf 14430134419)) (node (lf 8389566565) (lf 9445777921807710224476) (lf 8389566565) (lf 8389566565)) (lf 1135014318951071772))) (node (node (node (lf 1543626759) (lf 139651400097918) (lf 1543626759) (lf 1543626759)) (node (lf 2023609) (lf 107764152664132) (lf 2023609) (lf 2023609)) (node (lf 9371954918371161129118) (lf 1071946878650122276) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 140204578824383)) (node (node (lf 98966516727954) (lf 9371720694350722990108) (lf 98966516727954) (lf 98966516727954)) (node (lf 4228341791) (lf 120955675049996) (lf 4228341791) (lf 4228341791)) (node (lf 8121032807) (lf 130857453863016) (lf 8121032807) (lf 8121032807)) (lf 3309873)) (node (node (lf 122608365592719) (lf 9150449844055423057960) (lf 122608365592719) (lf 122608365592719)) (node (lf 876623) (lf 8707601871202370748430) (lf 876623) (lf 876623)) (node (lf 1144045712696983726) (lf 8560289157077627813956) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3252619)) (node (node (lf 15637749925) (lf 1144037463540351040) (lf 15637749925) (lf 15637749925)) (node (lf 6376054855) (lf 10335420442) (lf 6376054855) (lf 6376054855)) (lf 9298276040562678857908) (lf 123158389915688))) (node (node (node (lf 13490135175) (lf 138553499082876) (lf 13490135175) (lf 13490135175)) (node (lf 4362543145) (lf 127555362160720) (lf 4362543145) (lf 4362543145)) (node (lf 59930430971973) (lf 9445804912619148918820) (lf 59930430971973) (lf 59930430971973)) (lf 141304359002305)) (node (node (lf 14429642887) (lf 1008908581581832220) (lf 14429642887) (lf 14429642887)) (node (lf 4362575921) (lf 990868890009960460) (lf 4362575921) (lf 4362575921)) (node (lf 136904835670185) (lf 1062958370958917680) (lf 136904835670185) (lf 136904835670185)) (lf 3547567)) (node (node (lf 11208532131) (lf 900818893063749676) (lf 11208532131) (lf 11208532131)) (node (lf 1794187) (lf 990869989521489934) (lf 1794187) (lf 1794187)) (node (lf 7315726417) (lf 8707854103567829532742) (lf 7315726417) (lf 7315726417)) (lf 3408255)) (node (node (lf 15839109284) (lf 9150621006130030886998) (lf 15839109284) (lf 15839109284)) (node (lf 6376104027) (lf 1062934181703024666) (lf 6376104027) (lf 6376104027)) (lf 9445854497302812360888) (lf 1135001673426501676))) (node (node (node (lf 9887652997285959254020) (lf 1008900884731887640) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1531963) (lf 7305550241306580729868) (lf 1531963) (lf 1531963)) (node (lf 130307766132901) (lf 15570108476) (lf 130307766132901) (lf 130307766132901)) (lf 3383707)) (node (node (lf 8043618172539877081226) (lf 9150539909450900865052) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1613893) (lf 8781541968785162420236) (lf 1613893) (lf 1613893)) (node (lf 1941613) (lf 1071984262045827120) (lf 1941613) (lf 1941613)) (lf 3244369)) (node (node (lf 125906229436579) (lf 1008923975818592300) (lf 125906229436579) (lf 125906229436579)) (node (lf 5302181903) (lf 9445615749340171108366) (lf 5302181903) (lf 5302181903)) (node (lf 2007267) (lf 1153042459476590672) (lf 2007267) (lf 2007267)) (lf 1116999920173121560)) (node (node (lf 3288719405) (lf 12013649934) (lf 3288719405) (lf 3288719405)) (node (lf 1567303803656110108) (lf 8560280126788628873242) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 9372081034554964132026) (lf 1035935128759353396)))) (node (node (node (node (lf 1335431) (lf 1035935129564659776) (lf 1335431) (lf 1335431)) (node (lf 11363716797751741530148) (lf 107764152565808) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12913288357382577569822) (lf 882795691481890852) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 1153060609204256988)) (node (node (lf 14161207443) (lf 9297915703657241051164) (lf 14161207443) (lf 14161207443)) (node (lf 35738221912093) (lf 738667308729532428) (lf 35738221912093) (lf 35738221912093)) (node (lf 131407277777063) (lf 15570108496) (lf 131407277777063) (lf 131407277777063)) (lf 3277089)) (node (node (lf 2080563215) (lf 900814494748737576) (lf 2080563215) (lf 2080563215)) (node (lf 8486466157489772093634) (lf 693632411967373326) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1957999) (lf 8707755023276515573828) (lf 1957999) (lf 1957999)) (lf 3359079)) (node (node (lf 8486285992611741450374) (lf 1135030263882940474) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5704933445) (lf 90170288537626) (lf 5704933445) (lf 5704933445)) (node (lf 7852564533) (lf 8781695136252470034526) (lf 7852564533) (lf 7852564533)) (lf 878300893987373086))) (node (node (node (lf 1237127) (lf 1135023667417153620) (lf 1237127) (lf 1237127)) (node (lf 1564839) (lf 1112516664463523908) (lf 1564839) (lf 1564839)) (node (lf 140752589668572) (lf 8781541981979301953572) (lf 140752589668572) (lf 140752589668572)) (lf 2105473)) (node (node (lf 116560313417880) (lf 7822203199355556839452) (lf 116560313417880) (lf 116560313417880)) (node (lf 12953575611) (lf 130851279847436) (lf 12953575611) (lf 12953575611)) (node (lf 7047258153) (lf 129749620326448) (lf 7047258153) (lf 7047258153)) (lf 3424567)) (node (node (lf 999903581552459918) (lf 8486466136592473571368) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1695949) (lf 9529950222) (lf 1695949) (lf 1695949)) (node (lf 9372022478413690945710) (lf 9445777908613570691140) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3449251)) (node (node (lf 33538393350181) (lf 123159531028564) (lf 33538393350181) (lf 33538393350181)) (node (lf 122609976533143) (lf 130852219371546) (lf 122609976533143) (lf 122609976533143)) (lf 974935) (lf 1135014319756378152))) (node (node (node (lf 13490266265) (lf 1135032463510175844) (lf 13490266265) (lf 13490266265)) (node (lf 94300641436780481642561560) (lf 140749501890640) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 107598678076773038304280644) (lf 655408) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 141304224751841)) (node (node (lf 1515673) (lf 900825489059872796) (lf 1515673) (lf 1515673)) (node (lf 12953567416) (lf 7305793435686459179020) (lf 12953567416) (lf 12953567416)) (node (lf 9150634525732254580904) (lf 122052099571760) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3260741)) (node (node (lf 55528088969251) (lf 9297996777246626889772) (lf 55528088969251) (lf 55528088969251)) (node (lf 15906480325) (lf 1071934784022118414) (lf 15906480325) (lf 15906480325)) (node (lf 7315529777) (lf 8707863110767084290118) (lf 7315529777) (lf 7315529777)) (lf 3539327)) (node (node (lf 129753983254668) (lf 9150621013826612281444) (lf 129753983254668) (lf 129753983254668)) (node (lf 14832853203) (lf 8191237158922709663770) (lf 14832853203) (lf 14832853203)) (lf 2056315) (lf 878307492130979886))) (node (node (node (lf 1171471) (lf 123158725328920) (lf 1171471) (lf 1171471)) (node (lf 137451705688242) (lf 8707502790911056789516) (lf 137451705688242) (lf 137451705688242)) (node (lf 134706081079493) (lf 108864805060676) (lf 134706081079493) (lf 134706081079493)) (lf 3260685)) (node (node (lf 6241361947) (lf 1117015863360159772) (lf 6241361947) (lf 6241361947)) (node (lf 1459221259480481796) (lf 1044912086343876620) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315693613) (lf 990899676335603772) (lf 7315693613) (lf 7315693613)) (lf 3178845)) (node (node (lf 125906229502117) (lf 9150611975841031946284) (lf 125906229502117) (lf 125906229502117)) (node (lf 14966972615) (lf 8707754993589701623822) (lf 14966972615) (lf 14966972615)) (node (lf 2023651) (lf 1153043558988234832) (lf 2023651) (lf 2023651)) (lf 774704907143184412)) (node (node (lf 35737416605737) (lf 12013748250) (lf 35737416605737) (lf 35737416605737)) (node (lf 139103322218715) (lf 8560289133987883630618) (lf 139103322218715) (lf 139103322218715)) (lf 70926889361469) (lf 878307492936286266)))) (node (node (node (node (lf 1597579) (lf 116561655914580) (lf 1597579) (lf 1597579)) (node (lf 466983) (lf 16576544816) (lf 466983) (lf 466983)) (node (lf 123710025162911) (lf 999889283538354212) (lf 123710025162911) (lf 123710025162911)) (lf 115457138711704186634616894)) (node (node (lf 14295441555) (lf 6862963500321660567580) (lf 14295441555) (lf 14295441555)) (node (lf 68723570810925) (lf 8191093036038052151308) (lf 68723570810925) (lf 68723570810925)) (node (lf 131407143297191) (lf 122060555403356) (lf 131407143297191) (lf 131407143297191)) (lf 3227941)) (node (node (lf 52228882915343) (lf 8412499016312405999656) (lf 52228882915343) (lf 52228882915343)) (node (lf 8486466157489704943750) (lf 8707556835206096961550) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449927727) (lf 999906875724660804) (lf 7449927727) (lf 7449927727)) (lf 3309933)) (node (node (lf 10920940892388331929636) (lf 1008922877649125440) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14832804051) (lf 8117306067439661121562) (lf 14832804051) (lf 14832804051)) (node (lf 16712114389) (lf 9445804950002544263272) (lf 16712114389) (lf 16712114389)) (lf 878296496611885096))) (node (node (node (lf 11208351879) (lf 1035945575126450262) (lf 11208351879) (lf 11208351879)) (node (lf 2023591) (lf 1153057307447263300) (lf 2023591) (lf 2023591)) (node (lf 17181712604) (lf 1071946878650286116) (lf 17181712604) (lf 17181712604)) (lf 70927023808577)) (node (node (lf 10268893331) (lf 8486285986010308657180) (lf 10268893331) (lf 10268893331)) (node (lf 12819325103) (lf 76971183046668) (lf 12819325103) (lf 12819325103)) (node (lf 128108608659657) (lf 999906875724562480) (lf 128108608659657) (lf 128108608659657)) (lf 3391803)) (node (node (lf 4362330137) (lf 9150611973642008690728) (lf 4362330137) (lf 4362330137)) (node (lf 1679499) (lf 120955809267726) (lf 1679499) (lf 1679499)) (node (lf 7449976881) (lf 990900775847329862) (lf 7449976881) (lf 7449976881)) (lf 3219847)) (node (node (lf 59927477755949) (lf 139653010751614) (lf 59927477755949) (lf 59927477755949)) (node (lf 1108007568553853078) (lf 990876586591256602) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2023639) (lf 837764098019508268))) (node (node (node (lf 221195) (lf 1144040762276560998) (lf 221195) (lf 221195)) (node (lf 16711622837) (lf 1112519965414375528) (lf 16711622837) (lf 16711622837)) (node (lf 130307766132963) (lf 15838576688) (lf 130307766132963) (lf 130307766132963)) (lf 1157564759124410592)) (node (node (lf 85232590831888008332066826) (lf 963880281889751068) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140750441922744) (lf 8560172032700990390284) (lf 140750441922744) (lf 140750441922744)) (node (lf 7449976939) (lf 999920069864292400) (lf 7449976939) (lf 7449976939)) (lf 3211591)) (node (node (lf 55528894341157) (lf 9371810775139363586092) (lf 55528894341157) (lf 55528894341157)) (node (lf 15906480269) (lf 1071934784022216718) (lf 15906480269) (lf 15906480269)) (node (lf 8657707057) (lf 9445777909713082318918) (lf 8657707057) (lf 8657707057)) (lf 878300893584719896)) (node (node (lf 131404458745999) (lf 16577036300) (lf 131404458745999) (lf 131404458745999)) (node (lf 16846151899) (lf 891797393983979546) (lf 16846151899) (lf 16846151899)) (lf 17114833147) (lf 1135014320159031342))) (node (node (node (lf 9961593105864873598986) (lf 6346391615862070296604) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 35738222026797) (lf 84671790792716) (lf 35738222026797) (lf 35738222026797)) (node (lf 9003074085041039229124) (lf 127556503011396) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3211535)) (node (node (lf 6241361933) (lf 9298185919634883772444) (lf 6241361933) (lf 6241361933)) (node (lf 954875284611965122) (lf 8560280119092047478796) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 139104127639781) (lf 1044943972181000252) (lf 139104127639781) (lf 139104127639781)) (lf 3293533)) (node (node (lf 1026919682631049378) (lf 1008911881324724270) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14966972559) (lf 8560280120191559106574) (lf 14966972559) (lf 14966972559)) (node (lf 1859795) (lf 1071986461069115472) (lf 1859795) (lf 1859795)) (lf 878307490923020316)) (node (node (lf 11215908654132681343016) (lf 1466416) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 139103322218701) (lf 8781695098869074690074) (lf 139103322218701) (lf 139103322218701)) (lf 114852675792889672658288700) (lf 1035935129162006586))))) (node (node (node (node (node (lf 155653) (lf 109964048818240) (lf 155653) (lf 155653)) (node (lf 1532083) (lf 16577511494) (lf 1532083) (lf 1532083)) (node (lf 9298167940976811278492) (lf 108862657576996) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 141304224719069)) (node (node (lf 1163404) (lf 6346436651858344083484) (lf 1163404) (lf 1163404)) (node (lf 68723570860085) (lf 8117261023746805940236) (lf 68723570860085) (lf 68723570860085)) (node (lf 9003074085041038983332) (lf 122059079008326) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3162395)) (node (node (lf 14832345243) (lf 9372080982320913285148) (lf 14832345243) (lf 14832345243)) (node (lf 12027736550504854511682) (lf 9445732841830971326476) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 139104127393965) (lf 1071977664975962172) (lf 139104127393965) (lf 139104127393965)) (lf 3318163)) (node (node (lf 11745435815) (lf 7896071253637961613364) (lf 11745435815) (lf 11745435815)) (node (lf 14698586323) (lf 8781650056275731136526) (lf 14698586323) (lf 14698586323)) (node (lf 8121131109) (lf 8781650099156684619868) (lf 8121131109) (lf 8121131109)) (lf 123158389817372))) (node (node (node (lf 2483134469) (lf 136352864755832) (lf 2483134469) (lf 2483134469)) (node (lf 1564857) (lf 135805658841136) (lf 1564857) (lf 1564857)) (node (lf 9371954918371161194702) (lf 891802890870947876) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304358887647)) (node (node (lf 14295474329) (lf 8412490002516081475612) (lf 14295474329) (lf 14295474329)) (node (lf 1564735) (lf 107761535320076) (lf 1564735) (lf 1564735)) (node (lf 1908841) (lf 129757271130206) (lf 1908841) (lf 1908841)) (lf 3457321)) (node (node (lf 122606218076303) (lf 7822284270745919422504) (lf 122606218076303) (lf 122606218076303)) (node (lf 127556839325892) (lf 738668409583337486) (lf 127556839325892) (lf 127556839325892)) (node (lf 140203773452463) (lf 8191345268403510935620) (lf 140203773452463) (lf 140203773452463)) (lf 3482023)) (node (node (lf 15637749927) (lf 9371909865326282195008) (lf 15637749927) (lf 15637749927)) (node (lf 16443416773) (lf 10335256602) (lf 16443416773) (lf 16443416773)) (lf 16443547861) (lf 109964250382376))) (node (node (node (lf 1384583) (lf 126458871177318) (lf 1384583) (lf 1384583)) (node (lf 3825639465) (lf 1112518863621029958) (lf 3825639465) (lf 3825639465)) (node (lf 15504007331) (lf 8707863092075386617892) (lf 15504007331) (lf 15504007331)) (lf 8658034753)) (node (node (lf 14429642899) (lf 7084360458003596869660) (lf 14429642899) (lf 14429642899)) (node (lf 17114325151) (lf 1071933684510490636) (lf 17114325151) (lf 17114325151)) (node (lf 136904835899593) (lf 990900775847247920) (lf 136904835899593) (lf 136904835899593)) (lf 3408193)) (node (node (lf 158333969612824) (lf 1008901985585709100) (lf 158333969612824) (lf 158333969612824)) (node (lf 1794243) (lf 882783596853985294) (lf 1794243) (lf 1794243)) (node (lf 8657952817) (lf 1153030364848586822) (lf 8657952817) (lf 8657952817)) (lf 3539325)) (node (node (lf 59927477723149) (lf 1026943874570682452) (lf 59927477723149) (lf 59927477723149)) (node (lf 8120868889) (lf 882790193923850266) (lf 8120868889) (lf 8120868889)) (lf 136905641238713) (lf 1026927928967725100))) (node (node (node (lf 1206980094170578948) (lf 1008892088638734360) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 16711622825) (lf 78074720927756) (lf 16711622825) (lf 16711622825)) (node (lf 125909316706469) (lf 655420) (lf 125909316706469) (lf 125909316706469)) (lf 3162371)) (node (node (lf 8043492070650799079562) (lf 1144024266984898588) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1630403) (lf 8191246158425383026700) (lf 1630403) (lf 1630403)) (node (lf 16040943843) (lf 1062971565098647600) (lf 16040943843) (lf 16040943843)) (lf 3342667)) (node (node (lf 125905424130211) (lf 7896161321232462676012) (lf 125905424130211) (lf 125905424130211)) (node (lf 5436465167) (lf 8560172033800502018062) (lf 5436465167) (lf 5436465167)) (node (lf 111830139851395718072385586) (lf 1044956066809086032) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 123158389784600)) (node (node (lf 1071961176664227982) (lf 1112511163147206668) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1810525) (lf 1044919782925271066) (lf 1810525) (lf 1810525)) (lf 17114816731) (lf 954870335466537012)))) (node (node (node (node (lf 286739) (lf 123158188351552) (lf 286739) (lf 286739)) (node (lf 33538930286629) (lf 15972810803) (lf 33538930286629) (lf 33538930286629)) (node (lf 69825364418591) (lf 127554355527716) (lf 69825364418591) (lf 69825364418591)) (lf 1153060609606975708)) (node (node (lf 1269907) (lf 8412471988117571960860) (lf 1269907) (lf 1269907)) (node (lf 35738221977645) (lf 9445426597056309575692) (lf 35738221977645) (lf 35738221977645)) (node (lf 131407277777123) (lf 140750776959046) (lf 131407277777123) (lf 131407277777123)) (lf 3490079)) (node (node (lf 1302559) (lf 1008911880250982430) (lf 1302559) (lf 1302559)) (node (lf 127007486189767) (lf 6051225688587089690638) (lf 127007486189767) (lf 127007486189767)) (node (lf 1135037413930401964) (lf 8117459212916736180292) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3391845)) (node (node (lf 11745419399) (lf 7896071256936496496698) (lf 11745419399) (lf 11745419399)) (node (lf 14698569875) (lf 9445777878926756741134) (lf 14698569875) (lf 14698569875)) (node (lf 8389566549) (lf 8781713149551467921500) (lf 8389566549) (lf 8389566549)) (lf 1144021518205829148))) (node (node (node (lf 2617368583) (lf 123159530987604) (lf 2617368583) (lf 2617368583)) (node (lf 1564851) (lf 135802840023108) (lf 1564851) (lf 1564851)) (node (lf 9371954918370892693662) (lf 882795692287361060) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 140203773386943)) (node (node (lf 116558702772370) (lf 6862972507520915324956) (lf 116558702772370) (lf 116558702772370)) (node (lf 8523341883) (lf 122055186694156) (lf 8523341883) (lf 8523341883)) (node (lf 7047274537) (lf 130857722298476) (lf 7047274537) (lf 7047274537)) (lf 3391797)) (node (node (lf 855771350710796430) (lf 1026930677478359080) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 647179) (lf 8781388847497343172622) (lf 647179) (lf 647179)) (node (lf 1076488969238724782) (lf 8707863109667572662340) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3375481)) (node (node (lf 15637881001) (lf 9298276011418640646208) (lf 15637881001) (lf 15637881001)) (node (lf 122609976631495) (lf 120956614574106) (lf 122609976631495) (lf 122609976631495)) (lf 991351) (lf 1026927928699289640))) (node (node (node (lf 1384601) (lf 139653010710654) (lf 1384601) (lf 1384601)) (node (lf 8120705081) (lf 135805256138832) (lf 8120705081) (lf 8120705081)) (node (lf 59930430971941) (lf 491568) (lf 59930430971941) (lf 59930430971941)) (lf 141304358969569)) (node (node (lf 7895918115861830975622) (lf 8412553052910864777244) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8657575997) (lf 1044912086343712780) (lf 8657575997) (lf 8657575997)) (node (lf 1117020816129425608) (lf 1071965570347876400) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3178821)) (node (node (lf 15235063971) (lf 9297969755648862617644) (lf 15235063971) (lf 15235063971)) (node (lf 1925259) (lf 999877188910448654) (lf 1925259) (lf 1925259)) (node (lf 7315726385) (lf 8781641079862801956934) (lf 7315726385) (lf 7315726385)) (lf 3441023)) (node (node (lf 129753983254668) (lf 1135032465456332900) (lf 129753983254668) (lf 129753983254668)) (node (lf 6241869851) (lf 1071941381091983386) (lf 6241869851) (lf 6241869851)) (lf 1153058410315284664) (lf 1135014320024813612))) (node (node (node (lf 11611119757) (lf 9150359763266782461976) (lf 11611119757) (lf 11611119757)) (node (lf 11585104751533025091634) (lf 639588118269378572) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 134705812644037) (lf 15838576700) (lf 134705812644037) (lf 134705812644037)) (lf 3178765)) (node (node (lf 1286173) (lf 9298113862040845713436) (lf 1286173) (lf 1286173)) (node (lf 55531042021381) (lf 9445624755439914237964) (lf 55531042021381) (lf 55531042021381)) (node (lf 7315742821) (lf 1071986461069115440) (lf 7315742821) (lf 7315742821)) (lf 3260753)) (node (node (lf 99517413531813) (lf 9150548925446248644652) (lf 99517413531813) (lf 99517413531813)) (node (lf 7449862223) (lf 891790796914212878) (lf 7449862223) (lf 7449862223)) (node (lf 2007251) (lf 1044957166320730192) (lf 2007251) (lf 2007251)) (lf 1135014318682636312)) (node (node (lf 35737416622121) (lf 1112516660839645198) (lf 35737416622121) (lf 35737416622121)) (node (lf 1567320846287716380) (lf 8707854079378573721626) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 2072701) (lf 1116999922052169780)))) (node (node (node (node (lf 1597575) (lf 1116999922857476160) (lf 1597575) (lf 1597575)) (node (lf 12416622757) (lf 135802839924784) (lf 12416622757) (lf 12416622757)) (node (lf 140202833862875) (lf 891802890870849572) (lf 140202833862875) (lf 140202833862875)) (lf 2089087)) (node (node (lf 14161240211) (lf 9371702679952213475356) (lf 14161240211) (lf 14161240211)) (node (lf 68723839311917) (lf 7231862344203410636812) (lf 68723839311917) (lf 68723839311917)) (node (lf 128108608413863) (lf 15838576720) (lf 128108608413863) (lf 128108608413863)) (lf 3293473)) (node (node (lf 4228112399) (lf 1008900885805629480) (lf 4228112399) (lf 4228112399)) (node (lf 7896134315035445444742) (lf 7231817309306648477710) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8523735147) (lf 8781541999571487998020) (lf 8523735147) (lf 8523735147)) (lf 3408231)) (node (node (lf 1384489) (lf 9298185936127558189114) (lf 1384489) (lf 1384489)) (node (lf 6241820741) (lf 738675004505620506) (lf 6241820741) (lf 6241820741)) (node (lf 7852433461) (lf 9445777922907221852254) (lf 7852433461) (lf 7852433461)) (lf 878307491057238046))) (node (node (node (lf 1368199) (lf 1144030866671910996) (lf 1368199) (lf 1368199)) (node (lf 1564823) (lf 1112518863486812228) (lf 1564823) (lf 1564823)) (node (lf 15101313244) (lf 990882084149657636) (lf 15101313244) (lf 15101313244)) (lf 70927023841401)) (node (node (lf 1237015) (lf 7895990175650529263644) (lf 1237015) (lf 1237015)) (node (lf 12953575599) (lf 140746884644876) (lf 12953575599) (lf 12953575599)) (node (lf 66527500738601) (lf 891820483057057840) (lf 66527500738601) (lf 66527500738601)) (lf 3522871)) (node (node (lf 999903581552427150) (lf 9150548923247225389096) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1679555) (lf 107761669537806) (lf 1679555) (lf 1679555)) (node (lf 7449976937) (lf 8781713136357328388164) (lf 7449976937) (lf 7449976937)) (lf 3473785)) (node (node (lf 26941055082509) (lf 123159665246294) (lf 26941055082509) (lf 26941055082509)) (node (lf 1108007568553951430) (lf 882790193923751962) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2040055) (lf 1144021519011135528))) (node (node (node (lf 109962438312070) (lf 1144039662764933220) (lf 109962438312070) (lf 109962438312070)) (node (lf 12953526453) (lf 140754065293392) (lf 12953526453) (lf 12953526453)) (node (lf 107598678076773038304280612) (lf 14764703792) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 141304224751809)) (node (node (lf 1269787) (lf 7896071240443822080028) (lf 1269787) (lf 1269787)) (node (lf 140750441922744) (lf 882782498147827724) (lf 140750441922744) (lf 140750441922744)) (node (lf 1117020816129196200) (lf 127550328799280) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3293509)) (node (node (lf 29140078370853) (lf 900825490133614636) (lf 29140078370853) (lf 29140078370853)) (node (lf 13758931085) (lf 882783596854083598) (lf 13758931085) (lf 13758931085)) (node (lf 8657903697) (lf 8781650087062056714310) (lf 8657903697) (lf 8657903697)) (lf 878287699444989976)) (node (node (lf 1433647) (lf 9372081032898448162936) (lf 1433647) (lf 1433647)) (node (lf 16846135515) (lf 8560172040397571784730) (lf 16846135515) (lf 16846135515)) (lf 8523849851) (lf 109964250431534))) (node (node (node (lf 9961448981879698046982) (lf 1008922874964770840) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1126004372998078618) (lf 8781289767206029213708) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 134706081079461) (lf 13153992772) (lf 134706081079461) (lf 134706081079461)) (lf 3293453)) (node (node (lf 33537051025421) (lf 1135030261869674524) (lf 33537051025421) (lf 33537051025421)) (node (lf 117111747322053) (lf 1062926485121794060) (lf 117111747322053) (lf 117111747322053)) (node (lf 8389500973) (lf 1044942872669356092) (lf 8389500973) (lf 8389500973)) (lf 3195229)) (node (node (lf 810742502202319010) (lf 9150395804158429397038) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 16040714439) (lf 8781541969884674048014) (lf 16040714439) (lf 16040714439)) (node (lf 2023635) (lf 1062977062656868432) (lf 2023635) (lf 2023635)) (lf 878296495806578716)) (node (node (lf 3288703017) (lf 98416626106394) (lf 3288703017) (lf 3288703017)) (node (lf 139103053766813) (lf 8707863086577828479002) (lf 139103053766813) (lf 139103053766813)) (lf 68726792364093) (lf 109964250529850)))) (node (node (node (node (lf 1335443) (lf 117661167542358) (lf 1335443) (lf 1335443)) (node (lf 417831) (lf 135804450734128) (lf 417831) (lf 417831)) (node (lf 140202833862863) (lf 1044925280483147812) (lf 140202833862863) (lf 140202833862863)) (lf 115457138711701987074490430)) (node (node (lf 12147990675) (lf 7084324429206577840156) (lf 12147990675) (lf 12147990675)) (node (lf 68723570810909) (lf 8707601870102859120652) (lf 68723570810909) (lf 68723570810909)) (node (lf 9076870068535266394310) (lf 127558113624156) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3309861)) (node (node (lf 86441664369572064459407374) (lf 8412526037910170271784) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 128106595147973) (lf 8781343811501069385742) (lf 128106595147973) (lf 128106595147973)) (node (lf 8523735087) (lf 1044942872669454404) (lf 8523735087) (lf 8523735087)) (lf 3285391)) (node (node (lf 10920940896786848227366) (lf 1008923977160769600) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 14295916741) (lf 8191093043734633545754) (lf 14295916741) (lf 14295916741)) (node (lf 16712114357) (lf 9445804952201567518828) (lf 16712114357) (lf 16712114357)) (lf 878297596123529256))) (node (node (node (lf 13355835527) (lf 1117010368419266646) (lf 13355835527) (lf 13355835527)) (node (lf 2023575) (lf 108863664291910) (lf 2023575) (lf 2023575)) (node (lf 6913040483) (lf 1153011673150914596) (lf 6913040483) (lf 6913040483)) (lf 8658083905)) (node (node (lf 10671562903) (lf 9150368772665060474908) (lf 10671562903) (lf 10671562903)) (node (lf 12819325087) (lf 990868890009862156) (lf 12819325087) (lf 12819325087)) (node (lf 128108608659625) (lf 1044942872669356080) (lf 128108608659625) (lf 128108608659625)) (lf 3522875)) (node (node (lf 4362313753) (lf 9298185926231953539112) (lf 4362313753) (lf 4362313753)) (node (lf 1695939) (lf 127552879132686) (lf 1695939) (lf 1695939)) (node (lf 8657952873) (lf 999907975236288582) (lf 8657952873) (lf 8657952873)) (lf 3375485)) (node (node (lf 59926672416781) (lf 1035953272043389028) (lf 59926672416781) (lf 59926672416781)) (node (lf 9076798001593970114710) (lf 999883785980215322) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2039929) (lf 878304193461829676))) (node (node (node (lf 1155211) (lf 1135043458626453624) (lf 1155211) (lf 1155211)) (node (lf 12953526441) (lf 1112519965682810988) (lf 12953526441) (lf 12953526441)) (node (lf 128108474425541) (lf 15972810800) (lf 128108474425541) (lf 128108474425541)) (lf 1157564759124410560)) (node (node (lf 85232590957989897410068490) (lf 123158725361692) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 17181450424) (lf 8707745985290935238668) (lf 17181450424) (lf 17181450424)) (node (lf 8255283307) (lf 1044956066809086000) (lf 8255283307) (lf 8255283307)) (lf 3227975)) (node (node (lf 88255274378863047984037892) (lf 123158725492780) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1695823) (lf 7305793436785970806798) (lf 1695823) (lf 1695823)) (node (lf 13577380159482921549904) (lf 8781713137456840015942) (lf 13577380159482921549904) (lf 13577380159482921549904)) (lf 878307490654584856)) (node (node (lf 104465350049934) (lf 135799081664524) (lf 104465350049934) (lf 104465350049934)) (node (lf 14967070875) (lf 8560181047596826542106) (lf 14967070875) (lf 14967070875)) (lf 16980599019) (lf 1144021519413788718))) (node (node (node (lf 11745353871) (lf 6420178592157042720796) (lf 11745353871) (lf 11745353871)) (node (lf 35738222026781) (lf 693631311650439180) (lf 35738222026781) (lf 35738222026781)) (node (lf 9003074085041039229092) (lf 129755526299716) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3244303)) (node (node (lf 6241624093) (lf 9371972895929856196636) (lf 6241624093) (lf 6241624093)) (node (lf 1026932878649893058) (lf 8781641047976964751372) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 139104127639725) (lf 1062958370958917692) (lf 139104127639725) (lf 139104127639725)) (lf 3342685)) (node (node (lf 1026919682631073957) (lf 9298276001523035996206) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 16040714383) (lf 8707854072781503954958) (lf 16040714383) (lf 16040714383)) (node (lf 1728691) (lf 1153051255569743952) (lf 1728691) (lf 1728691)) (lf 109961632899100)) (node (node (lf 434227) (lf 1466428) (lf 434227) (lf 434227)) (node (lf 139103322218653) (lf 8781713113267584204826) (lf 139103322218653) (lf 139103322218653)) (lf 141304224768237) (lf 1116999922454822970))))) (node (node (node (node (node (lf 155655) (lf 109964250579008) (lf 155655) (lf 155655)) (node (lf 1466531) (lf 1466448) (lf 1466531) (lf 1466531)) (node (lf 9298154428528259072156) (lf 11006509092) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 141304224653533)) (node (node (lf 1204243) (lf 6420223628153316507676) (lf 1204243) (lf 1204243)) (node (lf 33539064438813) (lf 8559982881516640485388) (lf 33539064438813) (lf 33539064438813)) (node (lf 1892455) (lf 127556637229126) (lf 1892455) (lf 1892455)) (lf 3195163)) (node (node (lf 121506572230797) (lf 6420241643651337650206) (lf 121506572230797) (lf 121506572230797)) (node (lf 12027664488512300269574) (lf 8707908114877520871436) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1135037413930598604) (lf 1062971565098647612) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3342687)) (node (node (lf 15503532199) (lf 1008911881727377460) (lf 15503532199) (lf 15503532199)) (node (lf 14295916691) (lf 9445732842930482954254) (lf 14295916691) (lf 14295916691)) (node (lf 8121131093) (lf 8707908158857985982556) (lf 8121131093) (lf 8121131093)) (lf 1116999920441557020))) (node (node (node (lf 4630618117) (lf 136352865214584) (lf 4630618117) (lf 4630618117)) (node (lf 1515687) (lf 135805256138812) (lf 1515687) (lf 1515687)) (node (lf 8265145767599913156766) (lf 990882084149493796) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304358887615)) (node (node (lf 14295670937) (lf 9150359765465805717532) (lf 14295670937) (lf 14295670937)) (node (lf 4362592315) (lf 108861046964236) (lf 4362592315) (lf 4362592315)) (node (lf 7047274597) (lf 130856782774366) (lf 7047274597) (lf 7047274597)) (lf 3522857)) (node (node (lf 122608365592731) (lf 7896071247040891846696) (lf 122608365592731) (lf 122608365592731)) (node (lf 647235) (lf 8117306060842591354894) (lf 647235) (lf 647235)) (node (lf 140203773255855) (lf 8560280149878373056580) (lf 140203773255855) (lf 140203773255855)) (lf 3391859)) (node (node (lf 12416524453) (lf 1117015865776078912) (lf 12416524453) (lf 12416524453)) (node (lf 1098999269653364932) (lf 107762474844186) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16443547829) (lf 954870334661230632))) (node (node (node (lf 1646727) (lf 136354475368568) (lf 1646727) (lf 1646727)) (node (lf 3825639449) (lf 1112519963132674118) (lf 3825639449) (lf 3825639449)) (node (lf 8634112179769926238370) (lf 8781650068370359042084) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141304359002361)) (node (node (lf 10671546503) (lf 7084387479601361141788) (lf 10671546503) (lf 10671546503)) (node (lf 1581121) (lf 882782497342455820) (lf 1581121) (lf 1581121)) (node (lf 136904835899561) (lf 999907975236206640) (lf 136904835899561) (lf 136904835899561)) (lf 3440961)) (node (node (lf 158333969596440) (lf 6862999537914772619308) (lf 158333969596440) (lf 158333969596440)) (node (lf 1925315) (lf 891790796242944014) (lf 1925315) (lf 1925315)) (node (lf 7449747505) (lf 8191345269503022563398) (lf 7449747505) (lf 7449747505)) (lf 3359103)) (node (node (lf 130303739076749) (lf 1117015867118256212) (lf 130303739076749) (lf 130303739076749)) (node (lf 189124053745748) (lf 990876586591354906) (lf 189124053745748) (lf 189124053745748)) (lf 141303956185273) (lf 1035935128222482476))) (node (node (node (lf 1206988890263601156) (lf 7822194189957278826520) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 16711622809) (lf 639588116121894924) (lf 16711622809) (lf 16711622809)) (node (lf 134706081112293) (lf 14764703804) (lf 134706081112293) (lf 134706081112293)) (lf 3252619)) (node (node (lf 8043618172539944263818) (lf 1008922875233206300) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1728707) (lf 8560181039900245147660) (lf 1728707) (lf 1728707)) (node (lf 16846282987) (lf 1071978764487606320) (lf 16846282987) (lf 16846282987)) (lf 3178833)) (node (node (lf 99517413499043) (lf 1008922876306948140) (lf 99517413499043) (lf 99517413499043)) (node (lf 6375989319) (lf 8707745986390446866446) (lf 6375989319) (lf 6375989319)) (node (lf 2023669) (lf 1062970465587003472) (lf 2023669) (lf 2023669)) (lf 1026927927625547800)) (node (node (lf 26941189365801) (lf 1044933529236733964) (lf 26941189365801) (lf 26941189365801)) (node (lf 68725718556701) (lf 1062934181703188506) (lf 68725718556701) (lf 68725718556701)) (lf 17114816699) (lf 963877534721294388)))) (node (node (node (node (lf 548883) (lf 123158390112320) (lf 548883) (lf 548883)) (node (lf 93091568025198314593337380) (lf 15973376110) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12913288357382577635406) (lf 129753378816036) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 1153060609606910172)) (node (node (lf 1728659) (lf 8486258964412544385052) (lf 1728659) (lf 1728659)) (node (lf 35738221977629) (lf 90169349013516) (lf 35738221977629) (lf 35738221977629)) (node (lf 128108608643271) (lf 14764703824) (lf 128108608643271) (lf 128108608643271)) (lf 3178785)) (node (node (lf 2080595983) (lf 1135030262003892254) (lf 2080595983) (lf 2080595983)) (node (lf 127008023060679) (lf 84671925010446) (lf 127008023060679) (lf 127008023060679)) (node (lf 9298226494919463764140) (lf 8191246189211708604484) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3457381)) (node (node (lf 15503581351) (lf 1008911882130030650) (lf 15503581351) (lf 15503581351)) (node (lf 8043744303020015894674) (lf 8781713106670514438158) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389566517) (lf 9445804943405474496604) (lf 8389566517) (lf 8389566517)) (lf 878294296917508126))) (node (node (node (lf 4764852231) (lf 1026937276360065108) (lf 4764852231) (lf 4764852231)) (node (lf 1466535) (lf 999906881429028932) (lf 1466535) (lf 1466535)) (node (lf 9371950412022486253726) (lf 8707745998485074772004) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9445881521099733975230)) (node (node (lf 116560313385106) (lf 7084333436405832597532) (lf 116560313385106) (lf 116560313385106)) (node (lf 8523341871) (lf 127552744914956) (lf 8523341871) (lf 8523341871)) (node (lf 66527500754985) (lf 140753327095916) (lf 66527500754985) (lf 66527500754985)) (lf 3522869)) (node (node (lf 999886538786652302) (lf 1035937876733116456) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 876635) (lf 9445471634152094990350) (lf 876635) (lf 876635)) (node (lf 1144045712696787118) (lf 8781650085962545086532) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3408249)) (node (node (lf 1044936279962468516) (lf 9372062987713613070400) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 122609976631447) (lf 127553684439066) (lf 122609976631447) (lf 122609976631447)) (lf 1040503) (lf 1035935127954047016))) (node (node (node (lf 1646745) (lf 1035953271707844708) (lf 1646745) (lf 1646745)) (node (lf 8120639529) (lf 129754385449040) (lf 8120639529) (lf 8120639529)) (node (lf 57731139018789) (lf 13153894448) (lf 57731139018789) (lf 57731139018789)) (lf 141304358969537)) (node (node (lf 1253401) (lf 9297996768450533867548) (lf 1253401) (lf 1253401)) (node (lf 8657575985) (lf 1062926485121630220) (lf 8657575985) (lf 8657575985)) (node (lf 1117020816129425576) (lf 1153030364848504880) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3195205)) (node (node (lf 1017911383462019235) (lf 7084387488397454164012) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8634058124478226382986) (lf 1044913185855242254) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 8657936465) (lf 9445723866517553774662) (lf 8657936465) (lf 8657936465)) (lf 3473791)) (node (node (lf 15839109260) (lf 1135043460572610680) (lf 15839109260) (lf 15839109260)) (node (lf 6376087579) (lf 882790194729222170) (lf 6376087579) (lf 6376087579)) (lf 1121531563521933496) (lf 1144021519279570988))) (node (node (node (lf 13758734477) (lf 7896071238244798824472) (lf 13758734477) (lf 13758734477)) (node (lf 11585104751532957909018) (lf 8190993956846249820172) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 134705812644005) (lf 15972810812) (lf 134705812644005) (lf 134705812644005)) (lf 3195149)) (node (node (lf 1946378253) (lf 1008923974744850460) (lf 1946378253) (lf 1946378253)) (node (lf 1459221260487139394) (lf 990868890010124300) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 8389501035) (lf 1153052355081388080) (lf 8389501035) (lf 8389501035)) (lf 3342673)) (node (node (lf 125905692598437) (lf 1117015864433901612) (lf 125905692598437) (lf 125905692598437)) (node (lf 6375989263) (lf 8191246159524894654478) (lf 6375989263) (lf 6375989263)) (node (lf 2007219) (lf 1062971565098647632) (lf 2007219) (lf 2007219)) (lf 1144021517937393688)) (node (node (lf 3288719401) (lf 1112518859862933518) (lf 3288719401) (lf 3288719401)) (node (lf 12839492372788973043740) (lf 8781641055673546145818) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70926889492573) (lf 1135014320561684532)))) (node (node (node (node (lf 1204363) (lf 1135014321366990912) (lf 1204363) (lf 1204363)) (node (lf 16443154597) (lf 108863664209968) (lf 16443154597) (lf 16443154597)) (node (lf 123710025162959) (lf 90165322580004) (lf 123710025162959) (lf 123710025162959)) (lf 115457138711704186634747998)) (node (node (lf 10537345171) (lf 6420241642551826022428) (lf 10537345171) (lf 10537345171)) (node (lf 68723839311901) (lf 7305649320498383061004) (lf 68723839311901) (lf 68723839311901)) (node (lf 131407143526599) (lf 15972810832) (lf 131407143526599) (lf 131407143526599)) (lf 3326241)) (node (node (lf 6375596047) (lf 8412490009113151242280) (lf 6375596047) (lf 6375596047)) (node (lf 8486430125394151096454) (lf 8191048001141289992206) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960495) (lf 9445624786226239815748) (lf 7449960495) (lf 7449960495)) (lf 3424615)) (node (node (lf 57727649128485) (lf 123158725656640) (lf 57727649128485) (lf 57727649128485)) (node (lf 7852433477) (lf 738675005310926874) (lf 7852433477) (lf 7852433477)) (node (lf 16980582645) (lf 8781713150650979549278) (lf 16980582645) (lf 16980582645)) (lf 123158389833758))) (node (node (node (lf 1630343) (lf 123159665205334) (lf 1630343) (lf 1630343)) (node (lf 2023615) (lf 1071964475467087940) (lf 2023615) (lf 2023615)) (node (lf 140752589668572) (lf 999889283538616356) (lf 140752589668572) (lf 140752589668572)) (lf 8658083965)) (node (node (lf 2080579607) (lf 1008901984511967260) (lf 2080579607) (lf 2080579607)) (node (lf 12953575583) (lf 882782497342357516) (lf 12953575583) (lf 12953575583)) (node (lf 8121032745) (lf 107757508788272) (lf 8121032745) (lf 8121032745)) (lf 3326265)) (node (node (lf 2080612377) (lf 1117015864165466152) (lf 2080612377) (lf 2080612377)) (node (lf 1794253) (lf 108861181181966) (lf 1794253) (lf 1794253)) (node (lf 8657952877) (lf 9445795923012080205892) (lf 8657952877) (lf 8657952877)) (lf 3539321)) (node (node (lf 59926672416805) (lf 136354475868280) (lf 59926672416805) (lf 59926672416805)) (node (lf 1108007568553951382) (lf 891797393312710682) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2089207) (lf 878297596391964716))) (node (node (node (lf 106507) (lf 1117019164512288870) (lf 106507) (lf 106507)) (node (lf 12416622761) (lf 1112516666074136668) (lf 12416622761) (lf 12416622761)) (node (lf 107598382910851810972958756) (lf 14898937904) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 141304224555201)) (node (node (lf 32437673631771) (lf 1008911880116764700) (lf 32437673631771) (lf 32437673631771)) (node (lf 140750441922744) (lf 8117450174931155845132) (lf 140750441922744) (lf 140750441922744)) (node (lf 1117020815994978472) (lf 129749620490288) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3342661)) (node (node (lf 55528357437477) (lf 1008911881190506540) (lf 55528357437477) (lf 55528357437477)) (node (lf 15906611405) (lf 891790796243042318) (lf 15906611405) (lf 15906611405)) (node (lf 8657903665) (lf 8707908146763358076998) (lf 8657903665) (lf 8657903665)) (lf 878294296514854936)) (node (node (lf 61026184060943) (lf 1112473779751305228) (lf 61026184060943) (lf 61026184060943)) (node (lf 14832853147) (lf 8707745992987516633114) (lf 14832853147) (lf 14832853147)) (lf 8389615675) (lf 1035935128356700206))) (node (node (node (lf 9961593097067773902854) (lf 1008923974476415000) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 137451504287898) (lf 9445372553860781031436) (lf 137451504287898) (lf 137451504287898)) (node (lf 130307497435301) (lf 120959433146436) (lf 130307497435301) (lf 130307497435301)) (lf 3326221)) (node (node (lf 51129237069837) (lf 1144037461124431900) (lf 51129237069837) (lf 51129237069837)) (node (lf 125907840344261) (lf 1071933684510752780) (lf 125907840344261) (lf 125907840344261)) (node (lf 68726792429613) (lf 1062957271447273532) (lf 68726792429613) (lf 68726792429613)) (lf 3244381)) (node (node (lf 1026915284316102818) (lf 9150422825756193669166) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 13893165199) (lf 990869989521752078) (lf 13893165199) (lf 13893165199)) (node (lf 2056419) (lf 1071984262045827152) (lf 2056419) (lf 2056419)) (lf 878297595318222876)) (node (node (lf 4362477613) (lf 135800692277284) (lf 4362477613) (lf 4362477613)) (node (lf 139103322218709) (lf 8781650062872800903194) (lf 139103322218709) (lf 139103322218709)) (lf 114852675792889672658419804) (lf 123158390063162)))) (node (node (node (node (lf 1597587) (lf 15034024131) (lf 1597587) (lf 1597587)) (node (lf 516135) (lf 135805256138800) (lf 516135) (lf 516135)) (node (lf 123710025097375) (lf 1062939679261065252) (lf 123710025097375) (lf 123710025097375)) (lf 141304358985967)) (node (node (lf 14295474323) (lf 900814493943431196) (lf 14295474323) (lf 14295474323)) (node (lf 68723570745373) (lf 8781388846397831544844) (lf 68723570745373) (lf 68723570745373)) (node (lf 9076870068535266394278) (lf 129757136912476) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375401)) (node (node (lf 87421577519247) (lf 9150395800859894513704) (lf 87421577519247) (lf 87421577519247)) (node (lf 13490512069) (lf 90169483231246) (lf 13490512069) (lf 13490512069)) (node (lf 61030076833839) (lf 1062957271447371844) (lf 61030076833839) (lf 61030076833839)) (lf 3375473)) (node (node (lf 10920940896786848227364) (lf 8486466149786613104704) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 134705007206597) (lf 8707601877799440515098) (lf 134705007206597) (lf 134705007206597)) (lf 16980549861) (lf 878300894658461736))) (node (node (node (lf 13355901063) (lf 1135024766928781398) (lf 13355901063) (lf 13355901063)) (node (lf 9076653869361316282518) (lf 135802974240838) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15504023779) (lf 8191345250811324891172) (lf 15504023779) (lf 15504023779)) (lf 8658067577)) (node (node (lf 10268893319) (lf 9297942725255005323292) (lf 10268893319) (lf 10268893319)) (node (lf 17114325179) (lf 999876089398820876) (lf 17114325179) (lf 17114325179)) (node (lf 136904835915977) (lf 1062957271447273520) (lf 136904835915977) (lf 136904835915977)) (lf 3309885)) (node (node (lf 1297071879068287000) (lf 9150620980841263448104) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 1794255) (lf 129751902421006) (lf 1794255) (lf 1794255)) (node (lf 7449944145) (lf 1044943972181082182) (lf 7449944145) (lf 7449944145)) (lf 3391869)) (node (node (lf 33538124849165) (lf 1117018065336205412) (lf 33538124849165) (lf 33538124849165)) (node (lf 8120885333) (lf 1044919782925008922) (lf 8120885333) (lf 8120885333)) (lf 8658034793) (lf 878307491996762156))) (node (node (node (lf 1171595) (lf 1144050657881211000) (lf 1171595) (lf 1171595)) (node (lf 12953526425) (lf 1153057310265835630) (lf 12953526425) (lf 12953526425)) (node (lf 128108474425509) (lf 17180917808) (lf 128108474425509) (lf 128108474425509)) (lf 1157564759124213952)) (node (node (lf 102815008792731) (lf 1026930676673052700) (lf 102815008792731) (lf 102815008792731)) (node (lf 565315) (lf 8781532961585907662860) (lf 565315) (lf 565315)) (node (lf 16040960235) (lf 1062970465587003440) (lf 16040960235) (lf 16040960235)) (lf 3342663)) (node (node (lf 88255274414894044026257412) (lf 1026930677746794540) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5436465223) (lf 882783597659455502) (lf 5436465223) (lf 5436465223)) (node (lf 13577380159482921549872) (lf 9445795924111591833670) (lf 13577380159482921549872) (lf 13577380159482921549872)) (lf 109964250251288)) (node (node (lf 130854635823270) (lf 135799081762828) (lf 130854635823270) (lf 130854635823270)) (node (lf 14698569883) (lf 8781541976481743814682) (lf 14698569883) (lf 14698569883)) (lf 16980599003) (lf 878304193998700596))) (node (node (node (lf 13892837519) (lf 900806797361922076) (lf 13892837519) (lf 13892837519)) (node (lf 68723839311931) (lf 693631312455745548) (lf 68723839311931) (lf 68723839311931)) (node (lf 8707908163813707907236) (lf 130855037943876) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3260687)) (node (node (lf 51131384569869) (lf 9150620974244193681436) (lf 51131384569869) (lf 51131384569869)) (node (lf 1026937276696404162) (lf 9445723834631716569100) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 139104127590605) (lf 1071965570347876412) (lf 139104127590605) (lf 139104127590605)) (lf 3162463)) (node (node (lf 3154452519) (lf 7084387492795500675124) (lf 3154452519) (lf 3154452519)) (node (lf 22549241934) (lf 8781641049076476379150) (lf 22549241934) (lf 22549241934)) (node (lf 9224480056518695862450) (lf 1153052355081388112) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 109964250284060)) (node (node (lf 483379) (lf 2023484) (lf 483379) (lf 483379)) (node (lf 9298167940976811344076) (lf 11006246948) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 141304224768221) (lf 1135009370007896122))))) (node (node (node (node (node (lf 286727) (lf 954870336271843392) (lf 286727) (lf 286727)) (node (lf 1466515) (lf 2023504) (lf 1466515) (lf 1466515)) (node (lf 9298167940976408625308) (lf 120957285662756) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 139104664527069)) (node (node (lf 10109185075051814371347) (lf 900812294920142876) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 68723570860077) (lf 8707556834106585333772) (lf 68723570860077) (lf 68723570860077)) (node (lf 61029942616135) (lf 129755660517446) (lf 61029942616135) (lf 61029942616135)) (lf 3277083)) (node (node (lf 14832345229) (lf 7084324430306089467934) (lf 14832345229) (lf 14832345229)) (node (lf 12027736546106338197510) (lf 8781695091172493295628) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1135037413930598572) (lf 1071984262045827132) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3514795)) (node (node (lf 11745419427) (lf 9298023803242437673012) (lf 11745419427) (lf 11745419427)) (node (lf 14698602707) (lf 8707908115977032499214) (lf 14698602707) (lf 14698602707)) (node (lf 8121131061) (lf 8781695135152958406748) (lf 8121131061) (lf 8121131061)) (lf 1134992877333479452))) (node (node (node (lf 4630814725) (lf 138551888470140) (lf 4630814725) (lf 4630814725)) (node (lf 1515671) (lf 1112497972765573188) (lf 1515671) (lf 1515671)) (node (lf 9371954918371161194654) (lf 1062939679261163556) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 140204578824415)) (node (node (lf 14295670941) (lf 9297933718055750565916) (lf 14295670941) (lf 14295670941)) (node (lf 8523358271) (lf 9395896332) (lf 8523358271) (lf 8523358271)) (node (lf 57731273498665) (lf 129757942218856) (lf 57731273498665) (lf 57731273498665)) (lf 3211569)) (node (node (lf 122606218043535) (lf 1008911880922071080) (lf 122606218043535) (lf 122606218043535)) (node (lf 745551) (lf 8191093037137563779086) (lf 745551) (lf 745551)) (node (lf 1144045712696983758) (lf 8707854102468317904964) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3424627)) (node (node (lf 128105521160357) (lf 1135030264285593664) (lf 128105521160357) (lf 128105521160357)) (node (lf 1761367) (lf 108861986488346) (lf 1761367) (lf 1761367)) (lf 16443416757) (lf 963877533915988008))) (node (node (node (lf 11342651527) (lf 136354475827320) (lf 11342651527) (lf 11342651527)) (node (lf 8120639541) (lf 120958292295760) (lf 8120639541) (lf 8120639541)) (node (lf 1876069) (lf 8781713118765142343716) (lf 1876069) (lf 1876069)) (lf 141304359002337)) (node (node (lf 14429708439) (lf 900822190524940316) (lf 14429708439) (lf 14429708439)) (node (lf 4362575929) (lf 891789696731414540) (lf 4362575929) (lf 4362575929)) (node (lf 128108474212521) (lf 1044943972181000240) (lf 128108474212521) (lf 128108474212521)) (lf 3522881)) (node (node (lf 1335331) (lf 7084360466799689891884) (lf 1335331) (lf 1335331)) (node (lf 1925339) (lf 78070694674446) (lf 1925339) (lf 1925339)) (node (lf 8657936489) (lf 8560280150977884684358) (lf 8657936489) (lf 8657936489)) (lf 3383707)) (node (node (lf 11611177100) (lf 1117015867252473942) (lf 11611177100) (lf 11611177100)) (node (lf 1794139) (lf 1044919782925107226) (lf 1794139) (lf 1794139)) (lf 1153058410315284712) (lf 1116999921515298860))) (node (node (node (lf 1206988891270258698) (lf 7895981166252251250712) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 9150449853405299277976) (lf 7231763265011608305676) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 130307766132933) (lf 14898937916) (lf 130307766132933) (lf 130307766132933)) (lf 3547567)) (node (node (lf 8043618171440365453450) (lf 8412670146501176623132) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1859779) (lf 8707754992490189996044) (lf 1859779) (lf 1859779)) (node (lf 1126030764565946594) (lf 1062977062656868400) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3211601)) (node (node (lf 125905692565667) (lf 9150539918246993887276) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449731143) (lf 8781532962685419290638) (lf 7449731143) (lf 7449731143)) (node (lf 2056437) (lf 1071977664975962192) (lf 2056437) (lf 2056437)) (lf 1035935126880305176)) (node (node (lf 35737416622125) (lf 1112516660705427468) (lf 35737416622125) (lf 35737416622125)) (node (lf 1567320846287716436) (lf 8191345245313766752282) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 16846250171) (lf 1026927929504596020)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026927930309902400) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11363716799950966136882) (lf 17181335680) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12913148743045081579550) (lf 90163980402724) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 1139548161054703836)) (node (node (lf 10403111059) (lf 9150341751067296202780) (lf 10403111059) (lf 10403111059)) (node (lf 68723839311925) (lf 738667307924226060) (lf 68723839311925) (lf 68723839311925)) (node (lf 131407277777095) (lf 14898937936) (lf 131407277777095) (lf 131407277777095)) (lf 3211553)) (node (node (lf 6375596059) (lf 7084324435803647606824) (lf 6375596059) (lf 6375596059)) (node (lf 127008023044231) (lf 693632411162066958) (lf 127008023044231) (lf 127008023044231)) (node (lf 1135037413527748780) (lf 8560181070686570725444) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3539301)) (node (node (lf 15503515783) (lf 9298023806540972556346) (lf 15503515783) (lf 15503515783)) (node (lf 1744981) (lf 9445795893325266255886) (lf 1744981) (lf 1744981)) (node (lf 7852564565) (lf 8707908159957497610334) (lf 7852564565) (lf 7852564565)) (lf 878296495940796446))) (node (node (node (lf 1171591) (lf 1035944475614822484) (lf 1171591) (lf 1171591)) (node (lf 1466519) (lf 1044942877702815812) (lf 1466519) (lf 1466519)) (node (lf 141302345490653) (lf 891802891542118436) (lf 141302345490653) (lf 141302345490653)) (lf 9408965512754617893054)) (node (node (lf 116560313417874) (lf 900815593455075356) (lf 116560313417874) (lf 116560313417874)) (node (lf 8523341855) (lf 129751768203276) (lf 8523341855) (lf 8523341855)) (node (lf 8121032805) (lf 107756703416368) (lf 8121032805) (lf 8121032805)) (lf 3359031)) (node (node (lf 999903581552459926) (lf 1117002670025932840) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12175328519692063621130) (lf 9529851918) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1144045712428351662) (lf 8707908145663846449220) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3424633)) (node (node (lf 1417261) (lf 9372081002112122585152) (lf 1417261) (lf 1417261)) (node (lf 118211661586583) (lf 129752707727386) (lf 118211661586583) (lf 118211661586583)) (lf 974951) (lf 1116999921246863400))) (node (node (node (lf 1646761) (lf 1117018065000661092) (lf 1646761) (lf 1646761)) (node (lf 8120639513) (lf 135805524607056) (lf 8120639513) (lf 8120639513)) (node (lf 59930162274341) (lf 13288128560) (lf 59930162274341) (lf 59930162274341)) (lf 141304358772929)) (node (node (lf 1253527) (lf 9371783744745506291740) (lf 1253527) (lf 1253527)) (node (lf 96718788228421268288241712) (lf 1071933684510588940) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1049465172316979368) (lf 120952453726256) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3227973)) (node (node (lf 1351717) (lf 900822191598682156) (lf 1351717) (lf 1351717)) (node (lf 14832738501) (lf 1062927584633159694) (lf 14832738501) (lf 14832738501)) (node (lf 8657936433) (lf 8560289158177139441734) (lf 8657936433) (lf 8657936433)) (lf 3506559)) (node (node (lf 129753983254668) (lf 1144050659827368056) (lf 129753983254668) (lf 129753983254668)) (node (lf 14967087323) (lf 8117450182627737239578) (lf 14967087323) (lf 14967087323)) (lf 1153058410315186360) (lf 878300895061114926))) (node (node (node (lf 918828892453707914) (lf 1008911879848329240) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 104466155454618) (lf 8559928838321111941132) (lf 104466155454618) (lf 104466155454618)) (node (lf 128108474179749) (lf 17180917820) (lf 128108474179749) (lf 128108474179749)) (lf 3244301)) (node (node (lf 4093878299) (lf 1026943870812586012) (lf 4093878299) (lf 4093878299)) (node (lf 1459212463387459588) (lf 999876089399083020) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 8389501029) (lf 891820483057057852) (lf 8389501029) (lf 8389501029)) (lf 3227993)) (node (node (lf 125906229469349) (lf 8486529189186280128556) (lf 125906229469349) (lf 125906229469349)) (node (lf 7449731087) (lf 8560181040999756775438) (lf 7449731087) (lf 7449731087)) (node (lf 2056439) (lf 1071978764487606352) (lf 2056439) (lf 2056439)) (lf 878294296783290396)) (node (node (lf 4362477615) (lf 1112519959374577678) (lf 4362477615) (lf 4362477615)) (node (lf 1567320846287667228) (lf 9445723842328297963546) (lf 1567320846287667228) (lf 1567320846287667228)) (lf 70926889492541) (lf 1144021519816441908)))) (node (node (node (node (lf 1335435) (lf 1144021520621748288) (lf 1335435) (lf 1335435)) (node (lf 1098979476296319140) (lf 135802974158896) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 140202833862871) (lf 990882084149395492) (lf 140202833862871) (lf 140202833862871)) (lf 115457138711704186634747966)) (node (node (lf 12147957907) (lf 6641602571436743295004) (lf 12147957907) (lf 12147957907)) (node (lf 33538661785629) (lf 738667310071709708) (lf 33538661785629) (lf 33538661785629)) (node (lf 131407143526567) (lf 17180917840) (lf 131407143526567) (lf 131407143526567)) (lf 3195173)) (node (node (lf 52228882915351) (lf 1008901985317273640) (lf 52228882915351) (lf 52228882915351)) (node (lf 8486466154191170060422) (lf 8559982882616152113166) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8523735143) (lf 990899676335702084) (lf 8523735143) (lf 8523735143)) (lf 3539303)) (node (node (lf 89464347826477860678582308) (lf 7896161332227578953792) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 121510330785989) (lf 738675006653104154) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712114405) (lf 8781713156148537688168) (lf 16712114405) (lf 16712114405)) (lf 1135014319085289502))) (node (node (node (lf 10134610055) (lf 1026938375871692886) (lf 10134610055) (lf 10134610055)) (node (lf 1368215) (lf 1112519962998456388) (lf 1368215) (lf 1368215)) (node (lf 17181712606) (lf 1062939679261327396) (lf 17181712606) (lf 17181712606)) (lf 8658083961)) (node (node (lf 5838675991) (lf 8412499009715336232988) (lf 5838675991) (lf 5838675991)) (node (lf 17114341567) (lf 891789696731316236) (lf 17114341567) (lf 17114341567)) (node (lf 136904835916005) (lf 990899676335603760) (lf 136904835916005) (lf 136904835916005)) (lf 3359035)) (node (node (lf 4362330141) (lf 8486529186987256873000) (lf 4362330141) (lf 4362330141)) (node (lf 1925325) (lf 9530114062) (lf 1925325) (lf 1925325)) (node (lf 7449976913) (lf 9445804930211334963268) (lf 7449976913) (lf 7449976913)) (lf 3187075)) (node (node (lf 33538393350157) (lf 138553499123836) (lf 33538393350157) (lf 33538393350157)) (node (lf 1108003719927611542) (lf 84667764441114) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2023655) (lf 878300894926897196))) (node (node (node (lf 122891) (lf 1135033563021803622) (lf 122891) (lf 122891)) (node (lf 12416622745) (lf 1062970470351863900) (lf 12416622745) (lf 12416622745)) (node (lf 107598678076773038304034852) (lf 15570108464) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 141303956119745)) (node (node (lf 50031738740763) (lf 9298023790048298139676) (lf 50031738740763) (lf 50031738740763)) (node (lf 17181450430) (lf 8191237151226128269324) (lf 17181450430) (lf 17181450430)) (node (lf 1925227) (lf 130849266335792) (lf 1925227) (lf 1925227)) (lf 3162439)) (node (node (lf 55528894308389) (lf 9298023798844391161900) (lf 55528894308389) (lf 55528894308389)) (node (lf 14832738445) (lf 1044913185855340558) (lf 14832738445) (lf 14832738445)) (node (lf 7047094321) (lf 8781695123058330501190) (lf 7047094321) (lf 7047094321)) (lf 878296495538143256)) (node (node (lf 131403384938639) (lf 12013633548) (lf 131403384938639) (lf 131403384938639)) (node (lf 14967070931) (lf 8781532969282489057306) (lf 14967070931) (lf 14967070931)) (lf 8523833403) (lf 1116999921649516590))) (node (node (node (lf 9961593105863866925062) (lf 1117015863091724312) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 35738222026805) (lf 6051225687487578062860) (lf 35738222026805) (lf 35738222026805)) (node (lf 134705543946405) (lf 122058944790596) (lf 134705543946405) (lf 134705543946405)) (lf 3162383)) (node (node (lf 4093878285) (lf 9150611967044938924060) (lf 4093878285) (lf 4093878285)) (node (lf 125908377215173) (lf 1152998479011381260) (lf 125908377215173) (lf 125908377215173)) (node (lf 13429788191944845590572) (lf 1071964470836232252) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3277149)) (node (node (lf 1026919682362613922) (lf 900825490267832366) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 16040845519) (lf 1062927584633421838) (lf 16040845519) (lf 16040845519)) (node (lf 2056403) (lf 1153049056546455632) (lf 2056403) (lf 2056403)) (lf 837755301926486044)) (node (node (lf 4362477609) (lf 1112496871106445348) (lf 4362477609) (lf 4362477609)) (node (lf 123709890928797) (lf 8707908122574102265882) (lf 123709890928797) (lf 123709890928797)) (lf 114852675792889672658419772) (lf 1026927929907249210)))) (node (node (node (node (lf 1597603) (lf 125357748936804) (lf 1597603) (lf 1597603)) (node (lf 93696104730989123072213014) (lf 130849266098224) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202833862815) (lf 1071946878650023972) (lf 140202833862815) (lf 140202833862815)) (lf 141304358985951)) (node (node (lf 14295670931) (lf 7822194192156302082076) (lf 14295670931) (lf 14295670931)) (node (lf 95507501207548606221221916) (lf 9395634188) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9076843046387410583718) (lf 130856648556636) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408169)) (node (node (lf 122606218076311) (lf 8412553059507934543912) (lf 122606218076311) (lf 122606218076311)) (node (lf 15638012103) (lf 738668407435853838) (lf 15638012103) (lf 15638012103)) (node (lf 69826438291503) (lf 1071964470836330564) (lf 69826438291503) (lf 69826438291503)) (lf 3441009)) (node (node (lf 11342766245) (lf 9150548936441364922432) (lf 11342766245) (lf 11342766245)) (node (lf 14832804037) (lf 8781388854094412939290) (lf 14832804037) (lf 14832804037)) (lf 16980549845) (lf 878304193193394216))) (node (node (node (lf 13356032135) (lf 1144031966183538774) (lf 13356032135) (lf 13356032135)) (node (lf 1515577) (lf 1112511167039520838) (lf 1515577) (lf 1515577)) (node (lf 15772459235) (lf 8707854084876131860516) (lf 15772459235) (lf 15772459235)) (lf 70926889590849)) (node (node (lf 14429659287) (lf 9371729701549977747484) (lf 14429659287) (lf 14429659287)) (node (lf 12819226783) (lf 1044912086343614476) (lf 12819226783) (lf 12819226783)) (node (lf 136904835915945) (lf 1071964470836232240) (lf 136904835915945) (lf 136904835915945)) (lf 3350935)) (node (node (lf 158331687895064) (lf 9298275998224501112872) (lf 158331687895064) (lf 158331687895064)) (node (lf 1925327) (lf 130851414065166) (lf 1925327) (lf 1925327)) (node (lf 7449944113) (lf 1062958370958999622) (lf 7449944113) (lf 7449944113)) (lf 3416479)) (node (node (lf 59927477723173) (lf 1117019164847833190) (lf 59927477723173) (lf 59927477723173)) (node (lf 5839167513) (lf 1062934181702926362) (lf 5839167513) (lf 5839167513)) (lf 113643749955258445950943288) (lf 109964250415148))) (node (node (node (lf 1269899) (lf 1144052856904466556) (lf 1269899) (lf 1269899)) (node (lf 16711688377) (lf 5682236762817187397644) (lf 16711688377) (lf 16711688377)) (node (lf 130307497681093) (lf 13153894460) (lf 130307497681093) (lf 130307497681093)) (lf 1157564758855778496)) (node (node (lf 120407194837147) (lf 1117002669220626460) (lf 120407194837147) (lf 120407194837147)) (node (lf 581699) (lf 9445615748240659480588) (lf 581699) (lf 581699)) (node (lf 15906726115) (lf 1071977664975962160) (lf 15906726115) (lf 15906726115)) (lf 3162443)) (node (node (lf 95119098552483) (lf 1035937877001551916) (lf 95119098552483) (lf 95119098552483)) (node (lf 6376005711) (lf 8117450176030667472910) (lf 6376005711) (lf 6376005711)) (node (lf 13577380159482652917808) (lf 9445804931310846591046) (lf 13577380159482652917808) (lf 13577380159482652917808)) (lf 954870333587488792)) (node (node (lf 130853629116558) (lf 1112497969007476748) (lf 130853629116558) (lf 130853629116558)) (node (lf 16846119067) (lf 990876586591518746) (lf 16846119067) (lf 16846119067)) (lf 16980598971) (lf 878307492533633076))) (node (node (node (lf 7600842271574514024582) (lf 1008893188418813980) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 33539064504365) (lf 7305604284502109274124) (lf 33539064504365) (lf 33539064504365)) (node (lf 9003056068993060733092) (lf 13288210502) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3326223)) (node (node (lf 10478164998020038606860) (lf 9298275991627431346204) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1026937276964839618) (lf 8560289126291302236172) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 139104127590573) (lf 1044956066809086012) (lf 139104127590573) (lf 139104127590573)) (lf 3211615)) (node (node (lf 6912548903) (lf 1008908583192444980) (lf 6912548903) (lf 6912548903)) (node (lf 5839167571) (lf 8560289127390813863950) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 8560289170271767347292) (lf 2007157) (lf 2007157)) (lf 954870333855924252)) (node (node (lf 417811) (lf 13154803780) (lf 417811) (lf 417811)) (node (lf 8265136760400524181660) (lf 11006345252) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 139105067180253) (lf 1135014320964337722))))))
set_option maxRecDepth 524288 in
private def p26255 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13bc3324bc5839a05ea564cac91a7e0d846ad4ac98a7215446a04a7d978a29f40788ac8978b03b407c8bc49dbf06ec5504edd8e7219b276dc2cd18dd3b66172834c9cdb06ec63542fb85c20bea38dc05f1cd91bde37b871b0da13b5e2f1862c8c4b18940ec852c9dab3a342014ecb856a3b2c099427384060aec1394a8381ee03bc07d8a829da71e643de81eb0f693b3e767860e9da315d4272849f0a613b3e2b583b69d2b042474a4ecd840609ca765c22705a13b261c083a1076e08bc763c57d1d3e0b9c1a647158e621c52762c21302e53b0e0dc8c929d830e042be49598b8a196a392c7250ac5241e080874f811602ba383c0ef01f62f7a345c081166d185607580ef01f639b45ef411b802205d2059c10901a60f6c0458e6b085a03a410182710aee17441db80b3044e0b444838959055e16b430a811b0e9e1c1c3454ebf81de2a0275ec1d3021639c275dc32b00cd3ae617083211cad39f63118e770846049c2dc8e7c9cdf39bc5534eb786ce0d747378af49d6b0d946474eaf8c463aba759c02508921992758c6f30dcd3abe32e865904be0b4409481d908520d1c2964ead839a2552755c3931c513aa611982d085ff0b8417f4e278b72389a753c65d0cb2097c1684ea5840609c274ec3cf1d393a8e37686958d7e1a52712c5b91c493a866ef85e89d3f1394271857c9d3b041c2014e7180ba39c274dc2c902813a6612982d09d2f05dc109823c9d2b073444d4d3b9d2635041b58d3a9d270d841af8d529d23188c2964e8f8b3e15f2746c5df04e13a2e173857c9d1309741684e8781a208f2742c6bf0ce939be1958e6e9d070b340a04e7d8c460f3c1ab8107085e0ffc73e84229d0318742964e7f82821a4638d86908de71ce43794e7d87320eda73dc5b9076d39de1e786231ced39e61e78e77885e10a273acc610372321a739c2e106a611bc17d461180be022c3084e71805e01fa737c0f700cd39b604583db01c539ae2dc85b5085939a62dc85b50845399e0d280528b87170c2be46878e361a1a732c035063a0c52731c1db0a610fb61f68447071e0bf237cce530df1398610382050041397e247831b0629397638186a89cb71bb437d837d064e0fa272cc1ab01a2014a72bc34f073e0be272ac17f1b39394e381871888570d4c037442788560cf42134e5181860ed2357c5b5057a1aba316c5b50c5909be2ef8608842f080c10b826f02ca393e04580209c9b174c2d686350a36185a6ebc2031bad1b8e371832e9c970b74012837d05de392636686e69c8f0094722c0651c870df4720c6750d7e1bb271fc2590151375e15d826e8b9716cc2e547b98b66375a2e7c5b30b9d1dde3dc8777050e1dc23dcc289053a1ee271ec1db031a149a704ce090e8936f62d98dbc8d871b0c1074e3b84ca36f271cc15317f938de07c8bb89c6b089c111812a9c671d1c3a24e3180b638be02e80829c5b0f3408c80d88d9b1ce43664e2b9b6619aa714c2dd1c43009471080629baf13246eb4e27818e38961c083b69c470b740328e2185de387e33a86bf0da9387636d87290cf5386e37e87370dc91b1e36386c90e851ade3a386b69c330afc0ed4e17830a127a70ac4590af9384e098820e9be716cc1318df29c2315642a785431af1383e2d98df29c1b0ad416c4845858214aa405c8450c86202a356c25b1bf9199e33386ac841f07ec107401580be016c00a8e0b821202aa704c7470e55381e351819a9b5f080c6d7472f8e621cba702c59d0c151a8e35187230e65380e0e384ff02ed04c6355872c825b04b411981309c0316843054dff8cce1b1a6fec2b705b137ee5f480ed15f137e62d985971bea08942e44df78b66166c12c85c89beb10f424f46c38d861aae39f86aa8d5f179431646698cd21abc10f46a18e621a82388c7470e2137ce2ca85c88e431c8c3904df18bb215f26f7c491047936c61018db09bdb080c2da85e50af937ae10082169bd32ff462c81c1153d09ae0e18c4a83c307f413541df83be08c40f04de782920642308c3d501c5183630885670c19379610185df04e9378e2dc80bf07020ed26f0c5b30b2e21da6efc20304dd36de2d98dde9253167c3074923843e36dc36048758b6621d2241c5b70312110c24e447d925224941de892285b711f42b4848285af0b6c11182d69bbf098c2cc85cc9bbb168c23c46cf8e521b3a169c23105a5376e12f85ce862b0b8c18a4dd98b66375e13185ce9bab159c2bb83a490ef098c2e6487390e621da6e9c2650b9d21d613285cc90e721d41de88729ba3165c2e346a78cda1ce4353466580ca19bc33286cf05e10b5612982d49b9f19c46e6c71b0ded372e16e844f004e0bc26e4c4dd1b8e007c0a6849f08ea149c17f85050bc6167c1c1857c9b8f06240c3852a9b8b13741a6415d804e0b74178815d0da71b4c34dc7030d35370e1eb857c9b8300b40ea80769b7f0f6c1a6469980461a64032c05500c936f62ca85ca80ef015c03b4dbb804e0654226815a9b73097416c46d78e6e1b5a6dbc7470d5d36d601680768cef1cdc33b4db38e6e1a0a34cc15b0cde1ca434c4095812a00826d8c2bd1b5f17941394dad86f601fa6d5c163004136a61a982fa9b4f16d42918da5831a128249ec4a5096224f26d1c18509393686252843b08a5074603581d09b3f02fc1da45b18b5e16c44e44d9d887612220afc15f0041) (q (ReplayFast.packedGroup 6 0x114a775c3550a0a3b6630385ff0c2a3b642be4ee985721bf2747c3831d1d3b9e23a8e209dcb18042be4ee186aa3b5630285049da30d4418e8ecf88ea0bea747c5dd1d1d3b262f585048c5f11d417f42bd857a17943174e1588ca3852761c43d09393afe322860a9d770cc419f85089d6f0e041da4eb5814e05ea759c4dd0a113abe1e483e89d573a140314e9585de1b5c3654e93889a0bc2746c59f0c153a0631184229cfb19dc03a46878d0e19f403a4dbf86ee36fa73bc2f91ceb168c23d4e719bc60c4a737c0ab0b4a05c472fc2571bd511760a5845c9caf05240104751873615f235dc6bb0ea10cb619683ea9cab118c23b857c9ca30c8417e4e2d9b660f2c71680d8843f087c3a54e4d878e38ee1c783e89c5b00343314487890e0832714c08b01c538861a7839f05fd385e1d4873c9c23123c2954df986e60c4a22ec45d091611126fac6c70bf137861ba803b00fd376e2f282bd1d4937260ea8db48e1704643858d9d800a01d239fc48f06291b2601d86c88e7b00b41824739867a372239bc2031da91cc62b78ed08e530154710472780aa3aaa392c2dd1d651c8e02a8e288ccb0b74332462586f61892386c4e51d011c2e02c8e2c8e0716bc72a461b8b5e3672244c5af09110bbe16e82ee85db0b7417642f185ba0bc2136c1fd04d916fe2d585be8c3316b430c46178b5a186a183c5ad0c2d036e02c80da86070b7c181420d85be0c1a06cc05901b101e602b807883f707ec106421183f60842039c05700e501d602b8074860b0b7c182406380aa018a033c05500cd01a602a80688dfb080c7464427884e0d7474946c986e6397a35fc3771ced1aee36486ba8d4b1b2435245638e62158a10fc731043d094635f82508cff1afc33f432f8e720cba34bc7390d2d1bbe391870c8dc31cfc39240878e7e021a36fc73f0e791b6e39f870a8d731cfc35c46898e7e1a2235ec7030d791ad639486ee8d631ca436d46638e6e198a007c737001d1a0639b86fc8ac71c9c2b1432f8dc20cba331c6df065d094635a8250843f1ac410f40878d02021a007c663001d36d61b480571b69374e2d98e3a8857016c2154dd1855a39326d6c5b71c2d36a61c48e509b4b12dc6fc4da38b6e37d26cfc5b31ba535f62d98dd09ad316cc6ed48778b6621da072c05f01c9038602f80e081cf017c07340e980be03a218cc2e306310c4617183109abb01746d6407f80ba01fa13ac20304e918be2da862e81c7017c071438d85ca0e32037c05b00dd17362d985cc8b9316cc2e445c78b66171a17cc2e105f1127e2db849e9a7716dc6d244a18b6e128224dc5b7093533ee2db8da2893b16dc24e431785c60c5a189c2e306251116173844485fb0b8417e414d840a053257ac5b91b3d0ece2dc83b2877716e41dd43b58b720ed21dcc5b907712b262628de08b6316ac2d849f385c236a246bc373069918561e986148e8f0cc419e83fe88d7116c235857c8ccb00940e0844f0cc91d16018803304791c661708e568df316f44da46b38b3a1822354c5f307d502ce0598c6306ba154467d4685834e08f2341c209178919d62ce860e8cdb047411e461587a215f21dbc0250cc902ce05983b71d6a02cc1db8c7e884f34ec1b283671add0ede1ae835f0aa235421adc6f909ed0c960d5823c861303dc75f427183a607e209ec21f0d921aca059c13d06b602cc6ae835d06ce0c941648ec306120edc07d82d70c1a255c138806b11ad0ede2f885f31af50c266b2854f1ad109c616b827102463a52138c02f05ae017473881d9039a226c3de810907b6022c01080e9040a09c43138439085102ce09e805d06120d74059870702461852059c08101650ca639c868481670c241ae8ec3027a02cc091807b0212073444a81ed1106013c44e40b3876e0c241ae83291d86188c1b38631027a1024038805d06b639c40ec81cd084e0b2405988a70caa226a213c1cd0c621024038805d059202cc43c88a9113616b4157861b0cae0b443a288a5047e096c3a3858111061cac25a85be876f0ca4311813d06b63abc1db812700f614b4297834709ca16dc7678422876f0d6c09e83291d5e188c2148427068e0f5c1ec85b90c4a183c2ca865f05a2089c1db43ed803602b2195c25b05a10ca6184836706ba04f46b3808106ce0d746bc854b1aea06e407d82c90be60ca41938eb71dc219cc33a8d1f0e061afc17083210e321bec1f684f6861331fc040813d0aa2352407d82c90aae355473a835b15ce00bc75d86730cea19b438186bf0e721aa472d868f028a05041c980cd02163444738832100a6074c0c981f8827b04f46ae835d06110c967088d7c827b04f41e7835b085e39f4564835d06ce325209ecee706ba04f4184cc970a9e324a09ecaf51dce0d7476183cf00ba0d6c21786231cee3abc77284230216048c093807b0bd6180c2fe852f090a04f42dc833701d63b241ff413d86ba0b2473786730cea19ac33687030d7e1cdc39c86bd0dba1a0c34782a1027a082406685b9074e0d741958327064a3894184800501b202b44f9808d1d3d3b9e63f8551190d35767738d3f0ab23572773c54f0aa2350a772c6231cee3b8e03d852c95eb2b241ae836715ea35e40db854b059235d407b8eb91a3e3b861ae83671af22bd4195832900ce19cc38187190d7a3b8415084f70412111c2278c3903522f12770c025064a) (ReplayFast.packedGroup 6 0x2bca67ac1b71d592b360758e21020e33d4566850f0ce21a4480748d18e9e32b42d086070b3e180c05880cd11a20ffc1e783d5203634145e4810f1962050c34886eb1bd2318a80dc5a12036407416582d71309407614682d7009a265280dc59f0b2a15ac47888e515ea0ef4476501982a630b2468c6030b3e181c2d08cad0e9e02c41ab88d0a02f03340a250159d4a039a809c69120231bac1be48d1809a02bc04588d1159a404446d48d1809a0b5c16588d101de03dc543474f8b42167c1fd874f0161235e17188d68e9f0fe41fd8cad0b42181c2cf859d0c061d3a805c0ed0a1d402601d837506252f9605f8e7a8e9f0134805874f2012318a3a7cc6301ee03bc3a7890717c9402e8058c6b01ee03bc809874f8e9e2a1a809c04b00de02bc00d817703914046076874f1791402e02690092015403e0a28cb1859a32c2806c3631c85402e2ac8cb0a0130b2c16b88d0a00f0d741be4ff1815a3fb600d81769f3b0d3c17f4cad8c06181c656494786d21cf24a2c36306f90a5e73d8f9d0769026604c802085230a4414b828512f9225e4a2892f112e09dc44d492f928a09ec1408946925b3fc449784a9125925864ae84af12c137a61af837c984f123c29581db00760ed418c494591322514146894c952306dc1358c5892af37a46138a9092a33fb455b494ba00e255c4a5827712a1401e803894d0506251a803c27d051e251205ecb6f02322f6a05cc0bd01720082802c2f1200739241be5001804a01927ffc201040e02ba613c1bb184d1c2e6d9867706da1c2a78fc0251e3d3ff606180209ff70d1c19e85b70b6a14c2607c1c30382303a613cc27196206f460e4c27836e06cc6134a9195222b340d88a9a90e326cc43883c113693fe633b8ff786c601e2548c1bb036a06e45484ff5868e3fce19a85049edf161c7b74ff1896a12ac4df4e23804a388a4e3c347067a27162db85b50a4d270633b8db490e721cc4e089c7077e27124e0c3c3078227027c9c0b1015608047c94fef8e8a014a495c92b096212d44de492b925e12bc4954fed87522af27f5c10b08493fa66ce80d89fcf373c1f44f839f061b9a7f2c3c906be0cba7f1c3cb01e23d8a7f0ce410a1d101e016820c8803100419a84069fbb3b7433b8fdd00c53f7e0128fb29fbb000403a4fdb87260df472482ee8a1f009403145078a0e0cdc2874fd9898a06b27ebc3db01c917760108e61030e08f22edc5db0bba0d327eac2ad060d1cfe18f80350e7d3f4e170834f06993f465648db705f90ede16e83b69f9f174c1834fcd89ba142a7e5c5d90c593f261e483ea9f8f0f3c1bb834c8d33112c34c4fc59f5a36d27b6c0f91f4a0df234fcf6d1c51114e0cb869f08a53f0e1a385089f830f541ff469f8db61a7a7dfc34707fd3ef62178e809f77041c0374fb99f5a0df23a8c3a30ea13ede1ed8fb5820238a27d9c0f900c53a061bb8e809f6316cc2664faf88ce3aca73ece7d0dc93eb633f86ec9f57043403a4fa98c0a0ff27d3c6b10dd13e9672080629d633ac41f74fa387960cba7d0c2e3088210f40108317062a0dc46d44e6781a2399a7cfc42f08053e761b883149f370f6c0994f9982e202c27cbc4dd0a591c6e091871a80fb0cf403e8e289ef716947bd4f95834a067c0af8f93811208f27c8cea50bce0d327b8c3931ee13e3e2f5850c9f1b009c7c546d38da6056a7c5c3930def3d8c37b82ee9f130f641eb8f669f0f0f2c7b14f85805a0da403a40039ec61bc437a8db30d9e036400182ee9f071bcc7b14f81822a3dfe1b6802d0752103c3828f7d8cfe3ca2737c08b120e39bc2154f7b82e237aa7bcc43d0312059c0a64f1786423c5a7bbc6230a4d3dd60ea80789ee7039c79080e29ee30bbc37b8eae9edf091c2df4f6d8576039a7b5c6df0bed3da61ef83dd1ecf117c238857c9ecb19fc37d4f6387260fa27b0c189088605327afc31d0e31397e1cf8e21015602bc2d28e5e9ebb0f1c3314f5b875225a27acc0c707710c960d183249eaf167423d4f5581da0f34087840f0dfe1c0419486b101b200141824f53871a15f27a8cf0f00d11ca607c87289e9f075c0ec823c9e9b0e64786413f877e04fa7a5c1271e9304a411e4913871239ea0f5c1eb12253d1e0818f458116039a7a1c34d01ce179c75243ad875a0e327a0c08d07560e3279fc16900413cf608783cd01b13cee19a83df07ba3ce672a82fe890f0d9c243466d824219b279bcddb08591a1e1e5810d0d0e0362394c2df0e513cd600881769e673a7c6df4f31885a109431184389e370b8c78d4f2f8d2219f2796c0cf04793cae01f823c9e530db408a80749e4f0d5430383a108093c9626e8dbf80be36fa791c40501ce3c8615d86fc9e3f3c3c031473f86e61cfa78ec359038a01ba78dc4dd11ad3c660d980649df7166c77d4f1786a2119c17d4f1584b606b2394c3930e513c4e05485a7015509ce2ef82729e2300940d9844d00ca3c3e70f82f09e1b138426f857c9e1702a405585a71bd53c2610681d3090a14aa783c3a906093c161ef8e289e0718542be84e106993c0602e837b1de713742348ef29dff111c1784efd85c20d441a64ecf86a23b3a708c4dd06e6384277dc2590b953be6046838c9def006c0ba4ef5841a38746da4ef388ba3baa766c3d307aa3b32778c35108be11c417b8615080a13e41a64eef87ba15f2776c7130db6))) (q (q (ReplayFast.packedGroup 6 0x454e1ae8e46a25702248954f3d8a72152c6ba4d0581da341479e515185ce052c0104f3d81da3cf28a7c59d090145367048306a297189411e514984a608f2369c44d0da5451e36781fea28b271c7355143811a0e928a0c523099944fe10980b0a27b39ec21645c3847a1a142e184cca277081c10080a88307060c0d651398216184289bc5a3074944d629c8c94a2670ea440d51319e8e10ca7a4cf4904262f12897cde919b1179e7ed8c5284eb179c13a512d89320c62895c08b025d44a61ae8fdaa24f07247dd512582961112891c0ef02893e7e1e78f9ea243189c2f4511f86ae041c2024f4582023d12776c43b1dda1222370c6e10e26129a88ec60f0cb543be04090eea1f7034487d4f499e9e357486b8f48a1df43bc553511b9b9a3e1a88cc393079603c437b5117874a02b288ac08f0041444e100820502ed44461ae835f1989443e1038201015944361b0835d1ab5442e0138fdaa213033c04480aa9c9339240ff510780020c12882c32300a5440e3088a86a20306940cf823ca1ff372c87ec6cf0dd2401a48bcde9157907c61d4840e83cf07c40f38916a1f7084c05450f9839a05d287bc0cf0112032a87ac0af00963fb2879c10f21c943c63368610a1df020487450ed8a9214dc67450eb8a8a155c6cb50e9a1d22a7a15cc2b903b943a62a88aae9d8b069476250e7803605ca872c0ef1d35438e0ec8de0a17f0dd485f50e19b52008286fc3cb01e20fa2819c357206543760ec81291ab91a160d08684a1b7023c07450d987aa101286bc4911bcd103e08783cd081d43560458101015542e602c90b88d770f6c35d50d39cce08f2868c2b505a1433e0808f06a19b03dc0a0412187aa04827a3c3d51e8d432e1658140a19301740178e60a18f06f460250c58d760422861cdcf00d1430619a83470a1542fe2db85b900760c6285ec3810749387e0348e1f05dd42ee2db83189e070d54781509b8662426a85cc3cd0cc542de103820301cd030606080bb015142d61c98e229ddf0f7c77750b382461842858c35f1fb5048602e861102060482857c01f02e542b61bc807ea1570cc419f850ca15316946f54fb18b6e3ec2853c0ed1e3d42962ce847ea14703e478f502f85e239246f44fa1818640ba369c0270da53df62b88fa08d0f03c43434f5586ca3d52716c0591c5924be1b48f7c85230a444974e6f9cde4272098c2470261413e6be904ea0bf18f482f4e1786d2385a835c1bb181d09ae0dd826a83ff009c749408783fe021a823c4a520d5101e1b484068e070aac82344a7894e1c0a850c37902520b0403f4fbb86ae3eea84fc6511ba542761a982fe88bb138c22e4da98b7236a284dc33f0a15426672482f0a12f02ec09950958792103a849c51b0821424670d8410a05f02fc1d7902ea11f169423c4845908a149a67dc43d097633ea846c02521170d8c7ed508988de0bf2308c1030c21370618e82fa890f00b41b484871b81421e2348174a10b09942e5508386e20d32840c3931d5d41fe04b802087e30fc41a6507d81f21c9a83dc34d1d170b947454f2386ae041c04583d51e463ed283cc1c50a1941de2cc85c6a0eb0b7c1e483650cc541ce374837ca0230fa41af8dcd202118be1a8862ea0e30c7417c48d186ae2342369c6d305e11aee04580e88a5f0e041d945298556175c0f086bb060d07ee297833f0a5104c60fd81311edd41be1ac806e9e0f022c0704e5785c600fc72b452586ca3c1a290c5210a4a0d32836c5890baa13bc2fb4a8380be016c53eca8314f941ae0c085190c3541a62c184b320cf09342df4e3d86960d0402e8e3d03bd4196390855ca0c70f8c21950618572076a82fc581096a16fa82ec58d041d1b1e36385f683f7161c0fd505b84a641662d08deaa0af194c12f8dbca0ab0fec21c50538ba61862828c2b90a59413e00b904d9df637640bb504b8b2e21d2824c0f100e5411e2eb8618a08b166c8225041a0820362822c2590b99410e12c859b1bd53c261b48f08a0830c9c03a4be585c60b945f2503f8c8a36f26fec25f0c9a37f281ec59910e940ee01684879c3a121a81cc23307691c1633f87048e7b1cf4372503781f2019a81acfb71a5540ce082806e9e33008c78c41218242022c7a15031829a0082014c029022201d2817cf13074a02aa816c01109060c52815c035062940a621e849a80e704340a0868f0d1a0ca433b807900e60c9c00280d8a04f03ec74d5025833e05240b950238112033c056502188e611842be4fc3866a3f0a154c1fd055204f239ec3690e79407e23984610c294076234901b86b207147594f09805a19dc36b8f0900ed3df670b802d1efa1b727f5c3cb01e20362354c0fb07921aa27f3c32105f51cf636b8677005a1cf403a83a71fd53f060dd80649f530b340a24f2b88be11c430a83fc9d5711a42834e2b87d63aac37d46f58dea1b3c1764d059c56018a67ac3cf085e3ea2658c0f9195b3f9c033431b86360bea01ec03d1e552b361a982f891a304147e0474f91a21d3c65686070b3e1674301859519ea2b3416b8cb1203533d62ca859d0b3e181c656874f11a2180c67a82cb1a0a0b5c80dc9a507862662756c96d07862592682c2d7059621ba67acd05019a2b340838e2115b60b2c16b8cf5197934160668acd01d60b2c0a2868f1dba143c7568d04a01f01ac0e64ead8ab2041c5604d05820e) (ReplayFast.packedGroup 6 0x15942bd910093a7190c4e949ab8c6e18ec31a89aa93a719044e951b7873e3c8a8dacdc1063a00d47be89ce9cbf022c0818e5e9c2f0df47d38e16a15b04541e483e90de21bec33b869500f207bc0a05083a13a10ac27f8404a02b0ddc2954fd7a18a3f5a73ac3db00be0b8c8414e53a1ca1a3c3468cf5865219dc6ce46d98cf21b6488e49cf9b8239d483848c586aa33d2461c02f2159110e0c48443093d13de0868f84865b019c33986711ca6373419684f6918302fc1868913093e01240c48020912f097c2cb86570b951b862d7843b0dc115ce04590fb00be15942bd8dd50e8a15cc05280cf047a44040a481770042168c74545738116375478983a5070640522b2c5650ae515ee2bd856d07490a4644b8291118a230413c88c2918b0a2c13f88c4935326a44d2863b139d06f60de8c4a9353190c31b89a8888b137c22251b38c8a149a740cf671b81389e1e78e811c4e1afa8d8cf3500a5106e2eb81e08827106c209834ca35f0d543028fcca34b16642e5519d840e28a28cbc337066a0adc15885e89d2300ec1ba831493ff0ddc748467b8b961332233c4dd06aa3f1a18dc35108ce0c6a103c2070cf601944ff519380ba465a33dc67b01053a8e0388082941f00bc6ae4a0d9d460502504c35d1403390c78c49fb86a2119c282420793f619ec10381c704560884168808313f20b241028203040243243ef87f10506205427f817713e3013c402420793f219ec4f8822b04420b44102820713f60b2471787bd232527c633d89f9233a06dc4fd49e9864e1bda33dd1a913f2280433d808113d119ee1ae822d045601c401681db13e219ec33b86b10dca101c6f48545090a15645048a0d03f6188c50749f18406081c7948075234a27c28d6c2c90f7946ae035887a826b21bc09a88d493e301d408689f09fff0e7c7ff51a980b646627eec6e71fba1b928d2c10b2349469e07b8066a34b03a41ed8a089f373e6c85b51a38de60d8c02b80f107960cbc27683eaa34319dc85bc6e51289403680680669f3719dc6d98d9c81c308ac1178203040e03847cd90b6a33f0d5478d519d845a08ac110822f1391466e08480b0a237446c3385195820a46527ffc1071ffd466617180351cc1465e0178e2ca32b0f5485b5193810600bc01050318156095c057466580760dd4171805d0cca0c546d48493206146462328f02a1c300ec1ba82e300ba199481690e0a2fb03ec8be518f8b4a15f28c2c46f2309463607b918b9c86019a802c447200946260458108a30f0cf42025185869e0bea8c1c5eb07dd46063028506a2ff048c35d517d8be60fba8bbc43f09cd0b1e0008524843f0b1c10f50a58dce401a4ffc05d005e27fc716c2e11cc112b671686f08897112c25649d98f6e055c3e14701817e0ee22eecc5f037a300206cc3a9021e103c1e680ef0dfe1c0419486b10bba03624ebc6cb03fd27264ec89d7047924c649884b5139141ee1738333068a142c852850892e3097c439496f86c20d7c580491581de2b2a256c96f122a12b44b8460781763c2a2ffc5ff0c0e13ec83d4feb804a1b348bb82f09c8339048034d01873202340554bc9979203cc07e8bea97932f2407a8d009b3b04346ce8feaa2f703dc6315179a2aa07fa8bbc4470a0d431e8638c628bbb0014292418b8bba062c11e517581fa1c9a8b9d109015e081c11e50c3804a03f486185f11f9145c61ae8e42a2df0d1c202516d86c22e0a8b5c641132945a62f883eea2cf1bf42835165863e0c4a8b1c5fb0af915ce2b983a4a2c304547c2515f856e14b2269c5b70b66134a8adc201040a05ca8aac6cf0dd225127dcc3630c22042c7dc8f849c8339047ef51498e7e2c8288ecdb50a32101a049c0e7012615f274bcdbd0b9616642024037a226004401b8e969e4303ac38d42a18c223d1c79082a0a21b08048a450f19cae19b2877c0ed1759435e01c90d6a1b3194477d4fc18c222e422b7c5650ade16d488e4fa5806a0c5a7a4c03d07620c62787c5b503f50f9e1e483e69d7b0d8c7234e838b6616d432f4ced9cae08f2666ceef01d1306e33d86b11c2d303e37e8ddb0cb91c96012839301fa387a332c03b06251126076810f1d050a8608190d880cb0a8462c90ef054211240328c0f0cca1c9429b8ccd18361cfc60f4ccd8cca454c6094a4981da3e92032d0ef04d6112415090ef0e4a14dc032915919ca338439f8a15a222391a032d0ef004a112429b80650cde1b3c71183930e4a0a84723854d06ba285452482a10e7e315a524c06119d233b48af8cde942b0a848778a17142a331c6618ccb1e923332224cc51054344348778025054229242248c371e1e3c62524d10d19264434150844f18090a868aa82a1221a44d2150d0ef22aa06ec15083b6889306ec1db42a1a1de00948aa8fc10ce21a4433986bd1cba112422381bb221a0184711839309de29240d482a094930dec5258a491ac6456c0c981a5033e43c45f18c630592439475e81f8a2b70184150cc6301ee0a82866c10b219945568868c928d070d1c1c68e9e8543318c1648683054144362a890ef22aa44328acc35f1c8d3d2601282f1088e018435f812702521a1487c80111e9144368778e23004a456403283931dba1b9c2a280611bd2391c2ac915b221a362c6ca8d9b22bf10bc18f915d839a256a8adc73f016545662a891578aae329a8aac1b718d5)) (q (ReplayFast.packedGroup 6 0x1f240f0495d881210cc46d48df80b6029400f833324360724037429d814a3c748218041053a2f9490948c7809a231a227c0a1089d237646f88dc896723c447784b31111113e90b921f056a3c1a0aed21f056a485c0758f0702b905ae4de89ba82bb03ac227895d066e01bc052815d05ae1954075895d0e8e0d14227805b02d60104896495d84ae057416b8655089e195c4ae89931ef626dc635804d0096135449580ef17ed26de1ac85049327025c4c9495d82ba0b5c22780970cae25744c9cfbb04ae03ac02d806f0666012c02092092449257690c921d02ba0b5c32a865712ba264c0b5c2571ef6029490b921902ba0b5c32a844f00b6195c90f823502ca05ac91180492435264e27481c892bb095c7bd80a501d6223c296804d00961354495895d01de312c2a88c6292bb2fe429b8be2911f0cc48c3415d81d6487c15a92171e0e0574227c44f01de03dc53c444f954203b45d1415da42e487c15a80eb1e0e025c052825700b6223c200919724522c441718035241241fc026815d053a489c1f2c0fb18d50a7602d8f1d22590576075840102ba113c1f28b9902ca31944ad829d136d0f964d883e5136d05760ae89c307ca272a0aec0eb08020574632899312b905760a38209035e05940ae8b98a44f31ac0778bea97332e640778c24a32f42747bd842a962303ac4479217243e0b5c11a92191622016c04b82b5046a0294100806f06660cd4910919700821c0483f912d071a08540a5857c9623029402d8b1102ca010490dc215012e080483f915106860d145f2921a9623410c32c488f80b603ac052825720b2223c7dd8b1102ca010483f488f8096487c15a921701d63c1c16b865304ae416402d8097244e01bc199888f244948a662f80fb18e9489e16b865304ae485c90f82b501d63c1c7bd9225809a488e49584d51119488619883350851487e12b82d0a43b095c8b7c2b305a144b612b8deb20fe15a40a650ef807e0dcc8965057829205d2588c33306860ffa3c3c0f116210d2e3b8834b06720a1428592150f0d1d1e19b916e86130c2463144158e8e105421b4fa59f4a0c4c1b984829507415c32b8400922b43bc48a8a8491fb11a426a488f80823cfa341c6830a5922364468bc701e233fa446c0fb01de2fa23feca830ef51f2647088c7050e22723bbc777096a12a44464777911e12ac47e42858eee1f243fe82850f0d486e1c685e90af948662da82b72219274604b915120fe0b8c24f49bf856616dc0c6910c937b129425789be9273111c257893891bf221c25988de937726f425489ba93270a741428992927b23e44658287114524e63d784b1109d24de49b893d1272274290bc25705620b4290ac4f318d5484e3c0877f077a1e12196c1c30be60cb2908c2b11d4923b643f88ed081623d2907d20d197e14dc65a520d8aa214e468f520b837206ec56252099e7e42a2903cfa7128d3f661318fd89eff04541e48f7ea40b13941a65203804a41d2900c0231c89424e013908a8dff04541e483630cf21bfc8498078a3ff422c8fec00121d941d607c89e889db41d42768fc8a3f7072421546b3879e0b841ab805b020e38841cf908307fe447c21785db0d6547e64228fcaa347009407c8f708d0f171c6be85950a0900361b1810d0d0e01d400691a30cf147de08a8f74a3eb05ac8a24e099eb236a41d9838701d1185e28d8637055a16fc704861693d30e4c4f48fdaa3c30d541e78605118a100c1c791e09b8b01741bd8dc49d633ac41be4fbf866e3efa8b1c5871ede3dae7b5872c88b31164786860108ca141a22cc5090a16119422c916281b30d9406c51f397e6045458c4441888205324c4c98904ee269a20cc4191eb11bd61c986f507dd47c62b38575090147be2bc8569074924e62558938a3db04540868bf0926f12d425484af126d47ae25f8dac8abf145c2af430f9b52008418780c9077147a628d855f860e157c8f3c7210e993e460ab8c0a824b0f6c7da8f45024a3e427cdc3631f3547967c291e39f5a401a8f0c0eb0e45477e0e08e44a3bb13741bb8efca3b714b4293818d093d47661a89070a3af3d9c17d51d581da1c2c335900a9de30cf477842ab8d6e0aaa81dd03b09ed474e0ec8d5ca38f0f7c1ee846aa28b095482c497d85320a1c4be4e138b0e384c7b7498184f20a4c1458980a1db37a47d68f289d030d4474050d7863a00d40294a919522471a83dc2e120f506860d090d69e7b154479e50eb8aa243aa737c55121d91a7e0808e6e888b1184222441b81161a7a155c2ab08353d061eb8f40a1ef0ddc8a2505f806243da766c24d20bd3ade0638eb69227030c4894a4d840e2932613c373184d1ce61a887388e6f3b3439b4f4380be3d0a778c2e11de147462f0834ca2d745ac4db4003821a0e4c1e580028ae7022c34f8572a39f1874293411982320f347bf51cd811604041ed810b01c5472e0858fb49deb00b431183770a5a149c0e984851de9385e1b18e168cc70cd4212400986da015c33b866300123ca28e4c38f1cb5471e1358c6aa38b06bc7234e71863a00d40d4846f00a6370417e83311ce139ce1908e7299eb1b9c67a86e4a387043443f51c1838a3eea8c8c459232111160a58495088946fe2bc847aa37b071428451bb908a076a19fc33f0a093dd61b78f749d6f106475b51b99df602a270ece1d128d1c960db87248acb) (ReplayFast.packedGroup 6 0x1c56118849f1089158e452835105f5086e21d87150ac6086c30d48e7849237d446548e585663a22471c5df0c1d2386762801b21f500c602f80312229237e25c902891bb0e0c1d248d9817e02ec21648cf86420c7424f48cd8d560842465c64103ee0b3a463c06b038d19d627f8674826312d40a98130918305fc0cd48bf807a0c62154c3b320bd0916122905c816b02d415448bd803a02a20c6c5b7031a08f245dce3521a122e6293818d0a591c161a884750a111bfe1a891d68a2b110c24f82e70041144e1e4836300ae1bfc7f285150a2601e43828410916f1374293445787320e84763445588aa158422b48b383aa31f2458c4dd06aa0dec4e28e8b0c2a37123e4c8a71b890e5e3e4874686930d3c8388397073a370401a831d067a0d241e9831123323df42be48af9afa41dc7ce43118b7216dc18848ab8c2a0e5c74f8fd29153089c111813289f313e427e834c914f0f441a4833d232122967c491dc9147094c12d817684f707dc13d489f809602b213dc343003a01ac3b7829504f61ec43cf8f731bc922761a282e705ca0cec23684b9239e15f244cc59f074922562fd86011d15147e0c0851f0c35224e1b191a100e922461b1908b06fa000473e488f87b6038a445c3c92021221e02d8353236922161bb8c669107074c309852c910300d418f8052836b06d4625487da38e3ed243dc3ab06311f261a38f271e991dee21791e0862b016c187403f807e126418a4777864246123b9c3511d020e6c83843f989ba10cc4ff843887e30fe41f847718c8a3f2a2e4c25f0b911cee12f865723491c0e2cc908481bb03746eb40c981923ff2380c3f707491b8e1fa83a48d6f13641b786e28d0726ac4e989ae8cd3091c70945d780ca464c5144583840e281224ed20b1899120e1738345069510062f48e8a86970b84199850b09010c2e5548c530366301a155c0f123850a8e0328082853b16dc7d8893714a909b60328cbc82bb06cc8ac4117833e415a05ecdfb017a03e454240bd81e237ea028c333068a1432024c35105fd010612b8041008f08c416840418082128c82280410142025c0ae8257008e045c19c833300924824136404982ba025c0508041008e014402488dc80a3095c90b815d012e028402080bd008e48747bd8049110e1f24457889d03ca312a023c4a304ae06b4023805102c20a163bd877d004109b602688dc822f02f402084a30142057490b80a504ae1ddc08b85a5215205a47bd843d1d860d2c7e689d108f2012417c411782ba028402087770946095c4958e31022e37ac2b48049093e0b8c896411782ba02840208e3112561ddc05e80410946025c90f8235243a486490b80a500920854100921b22a2007c221848311820c2c341404184ae01042d081170ca6172a08bc041017b02f4050815d243e0a8c90e9219242e0b5c31880a50096045a0f0c51b1fa9045e464870311e902f632a82d6808302840ae81e1008223c405292172432487c15a815d0142095c1428f7b03c201044778117243a0a8c45a88c911e623d431980bd00a2236a08bc5830b1e23a205ec87f11e2222408b88f480830a1405e921f046a486490b80a5208605940208e2f2435078612b82851ef602f4050815d243e0ad4151921d2432485c05282d70c62195c14e81e1116221ec45f88bb116e163c025888520ce1cac71990531f9e102420585110a2e22cc45c8af50e0215e418684d50939078612b80a505463dec14e82ab1196220447d88e711ee078443e81178baa07f42d5817d049a419c39586b71c6619a4829811704d90aae12b80a505463dec14e8401119e174c15544018b12175415589010096224c0be824d20ce07b470342ab89de16246e887490dbe17d41f184331186020a14ec8cd120622f447588f911fe175c2c7851b060e1d2c3979067112201444704285817a02840ae921d2432485c142844705560a7420082d70a0e18c439d88a709e2316239dc73b09ea2a44560473b9152146c6e8844f89de479c2ae4401a42e48740ae80bd0142486414282ab053a07a4142921702ba02f40509219243a0aac14e81ed0096220a155c4470802113c45388a91132229431982ab0e7641b2227c50718963b7c63544019896111c2008edf0a0e31aa200d0430ee21dcc44a81ed11060584023907e850b02f4050815d243a486490b828518961004821888b02de113c44a81ed1105222e45b81e91145100662580a504ae100445b88a303ca21f6025888a880342a40b78401089f3b7c635846918d11006453889f1152226445288830b1618cc155872b20cd0a16050815d242e24f412b90a902d2029490b815d01420a1490f82352432486c02487c8853b22ac45e8287112907862c2858b11fd02f605081e1014a0b5c541825703c248740ae844f06ae0b5c3188fbb1ef6029402d921f056a0a8c90c9217080210bc32a804d0e8e223c202804b008224ac26a852d07a202041a1907f10fa2bd4816829d017a0ea446c487d853a47b45bf44018802232447a91f50e07175c38141e182ba487c151921d2432029412b81e10b42028482c8f1d0c1a183c31886550ca61744025870391ea22d447288f11112161428d914d0d7312d483341e183c20b5a14ec04d10f9078690c815d243e08d4050829d242e0a8c463805b009a010446f907f225a059431888e30bae257438187490d72)))) (q (q (ReplayFast.packedGroup 6 0x2b2140c01f08d205da120c8b3048216542d9834506660b9c17082e500320cec00e8dbd1df6374c1108ed9222d090620b88b305021cf458184e900a20d1419982e705c6284456f8da70a12133477491f50c86213c42a87fb0fd610ec12082770b22114256fc05105ae17fa508c2d700a217fc459873d082e014417082e50b6a176470a82cd1421105e16b87a11166014420b8c070bfd105e16b88b30f420a041608fcb082e301c409441785c20b94406841710120ef440386e38b3e1b8a459c2d70e7a014445982d700a231a43d0428185ae014414087a115be31a632087b095bf014416b82810f4231a42d9879b05c2165431d81ef0f66284456f4c698f42190c3d7428185ae1cf40288281116713b41a28333098a14122eecb3311663132140c05105ae0a041018ddb0dfa177c11a8e8b0b2a17fa140ccaf228a014439e82d70bba0b841408c5f02fa0b2c3f8428180a20b841404c0784c636f2140cc5f05960a022eec2e1038e17746038c690f7a1f1c8a286390f9a376c3dd817d18bd32be0d4873c98df0b2c1668cae98d30d14199850a980f0d1419984c50a111c3e1e0875488a311443878667041d1cf6581873c85a708941694bef882e0eca5ccc855095e213251cca3910a92c0e02882e10aaa154c65a4afd8b6a2b7e2ec8e8a9527013405645dd8bba2b1455a81b1152529562cb847e8e7b0b8463c473780a2380482185d90bff17fc31d864310b917fe40b8637102513b627688150c7a204a276c6430c82216a15dc643108d0a2607c84ec80a30b8c6458c9700a20a241ae88e91c8d0a2617080511a420d741be86e71dba31bc47491a680a30a2415d8a8b05c22b7c57b90070dca19dc27b8a7500ca17fc57e839300a117fe39b8c5d0bfe0d141998c6f05ae0b24077877907f6142a39bcc5d18de0b5c164880c85770a2415d8a750e7a3ee457b42bb8e7a0ccc7a390b30c22040c15d84370e6d1cf614482e115be2bf41c9873d14ea01462ff82e105ca019421c882b074a167c2d180508e7b0a241a1833b125e2c0c57b84390e79294e33b86d72239294625484ab0f5d28e625a87ac9453061425045ff8bfe29424f8c0f7201917fe2ff8a5300e20a241038c6f035e0b8c07b80671dba1b9c62e82d705921de451c8a550aae151451489f1200e35645cc8d5e93e30b244f84a3985c217fc529828918de03dc62e85571a6228e416b82c90ef2081c2a285511a6e34d45cc89f18fa207b44f887a097330d141a1833300320cec03d81c708d23bcc5f7850494a70a24637801d18ba0b5c1648805009a1d6c4068437087242cc54580ef0ef20fdc40380ad07863bec40945ff8bfe294614480828bff06bc1448af705c234840128c6f01ee01a433786cf00ca17fc5288a53068a0d0c19982e700320cec1788447173201ec2828eeb17df3ba48624b99835e0a2457b82e11a42009407b806918ba0b24338869100260cec866807e8bff0a2457b8c6f01ee0b5c3bc82c918b90a262ff8c96850301ac3f8877905120a048fa87de971f1f7c14187f08f6b1eac25a884e8bff17fc62e478f8f1e09e413e87ca8f1f1ef4143881482fb05f43de827f0fbd05f613c82770f6d02d614387b50f321edc3c7817d208602843e380b50ead2c462d587b70fda0a1c3ee45ab8b561eec14c87fe8b5709fc14187ca816b16ac1268ecd016a1cd2541c8130eb60f044044a6f8b6e08d411c85b51cc517fe2a28a290aa2155c103834506860ccc17382e100320cec5378d311a6e34d45888c6f05ae06c416487bd0bfe2012537c2e3191615442a28a6f16222a0c6cd4b118aae31bc16b82c9100a2c44605804f038a1e840f987bc9623081c2a28a2905ae31bc1648805068a0d0c19982e700320cec5888c49171e17fe5cc806b1dd617fc25c82891bb622da5c7c345066614243de84c703e61e82588c345066611a48de4a6f94de2c445c78b998a8a0b5c6378557068a0d0c19d801d05922014035877901de03ec5f78d8d1b12039c7b98ddb136e12e445b4b8f86ba15442a28345067601946cd8b8f06fa3c243724b1198de0b5c0d891ac94df15142a88b1114de366a588ca6f150715441a2833b00ca2e3c78490b694df009c2a28a29040e0d14173801906763bac22390fd05e128a61a2833b145129768b8850e94ab31740328551171d28a64e28a5c940b0b8c170832293cb20543f682770ffd274640d8be50eb9272e2ce8478938726f441d83bf0ed126f61de83c30ec10a263bc87f1051220524ddc37900ba0f6490249af82ca00824c9c03522c9257602f83d5233d24f61b2802d022a01d4481cf2f1d3524061fe80a7080523fe0589143015123ee234847515b2111c57888fb14de23fc57c839322aa0bb247fc363128a1b9c37286cd0cee0bc40008fab00ea44e454248fb88d2279c230847313ca111c23a88fb15f2185402e8af1157e23fc234847515b2279c230847313ca111c47d8af90c2a1b9c37286cd0dae0bc41768001120211a455f8af10a8a2c1a480c02f06aa0174578919f1b8a2b94191835d1cce0c142e683bd104923fe803854515ca467c58348fb95b22bc41f1839305da1b443678dcd0dd237a41be8aff064e0fa4075871b01791cf639e894491f30ed473a8e7a91ef154c62e48f59172368c29348f18b6e16cc49648ef8ca61722475c3d7204123a663781b718b9) (q (ReplayFast.packedGroup 6 0x9342dd82e705ca17ac76688b30cb61cb439a86ab1bfe1e643f985e51bda1ef42d187e110320a3c2c9470185c20b942d1870093a30ef41e189d0980f165457e8221207d20ae17382e310552fbe10085a10af92f9614587ba978717642ca8ebe9003204430687b883c30b9c17181e1060e1f3c28885171a761fa23e6c80104f21f325d2c2a7054a200215dc2bb101916f62de880c973308a411a82d08dc70b8417286e2971f167c57e4b0385ce0b9449c82410b6e29542ce8df094ab0b9c17188cd09351c7628d871c947328e46698f3d1ae528e68758e6f19cd129e3888517094d28a617082e50b4e0e92508c4ef106127960b8878293b30d1419985051ef6142a4e9c06516a125f60128f509273294451c421d843a2792477c4ef0f6123361a2801900260cec00e82e311721454293478385ce0b843c147bd85ce0b94100918e8f6f1ef414787b6843b08745c748b38b6616d432d4897909e1d941e0883690bf2e6425284a9109d1cde262873690b331440ea8b36908f0b9c1718a2890570614260849e8ec720ac3b183c3108d1ee641a87b91055214640887d58ec61f5441a481186860b9419d82e3076610a673d80c708511f5e2c685810fd51f561e088468f730efc3b1426f84de056440a445182b2114442f4737868a0ccc17382e10e6e165c0b6850b08f117fe3dc85ff0f951ee627984f110a11c7e0ac8631104a1fcc3f082830cd11c7628c88588d8b145c3ea46a38e3e1c743978e331d9a1f5c6e8885c843b0a3c13e87dc833709243dc86c50f3208743fd819b0d463b323ccc2490f310876124821d02fe232c13e87f88f731cbc3508ecd033605fc42a4799854a09f4465444f8946056431882e705c634ec25b8511103e113c1834739854a09f4167473785ce0b8452a4703855a47a227ac22f09e9100615b84008b27164c107429d8b660a7231fc35920f118ee01a8fa48c670a4c4be45ef8c76274a0f8c36503e1163e1a88fae8343075c0d0456f8b2a23ba01fc373007d05662f581588a6b271c39c403986d23bd201bc039006d13d61138f48800703c400144ed869e420a264c42f1c4d114e2d9856e887703ec865424385ce0b8c8f5419d89921f5a0acc2d7033905560aa87ab0f3a05643cc419d833a09bc27687df0b1a01444028a050f72130c25184bd0f42203c408824302ae05fc277843b08a6150c77644ed9df60672264c7c70fd6007c3d7817303ca38e224ec3c30ed510061a28343046a0ac4200445188a2014431b863510b511460288451093a11542768efb09ea1fb42c98d69112e132441344f58c6a0142264c7b9097a1322276c63510611326028863510a21fb43d888570486055c28b84a7119a1c4a24ec6351091114613780510c6a2052137c2c500a213b4228826f104e130c502426f88a20144428826f08aa20c42c78827140a1ee425184bd0f623bec42b824903ee05fc3f6843b02ae065c22985350d39115600e8703234a0fdc71f44518c8201421fbc2e105ca0fdc39b419d89da014206ac19d01aa1324075801d015e1c0c054426f8c8221220cecefb01ab132407582d700a209bc2288813102a18cc40b880d08aa36c426480eb05ae09bc228881500a2204c3198817033a0b8463d85ef101a115406a849d0f2503563f882e101a911561a1801d01ce1154071426f89ea067413784c9003a03ac1a180e705c22e9417080ef18bd13d626480eb05ae014400e80af0b3e18fc1fa880d09ea1f9e2da85d90f87160c745463f899203ac00e80af0c1b167c17082e5074909be2d0826e8bdb0b9c170908e8b7b18ec42544c980a213241708c6e8b2320ac42383c3077a1d8c5f2883489eb212c31c884689930b5c0ce805105ce0b8426484f509020b6c2ce859089eb17b431f82d7101e13d4306881489eb06741708c7b05ae13d42de87bc8eb70f0c3ad45bd899218fc0ce81d089931f0c16b85bd00a213b43f38efb09911f9e00f904c8f8717b431f82d70c1916f62f6863f05ae16f4306c3fb101916f616b819d00a2164440a82e118f617bc1738cf308f2165c2de88128993014400f8591100a13240bb45ed8bda18323dac2e505c62fba2f6c051033a0b8463d85ed18e918360ce860d087221223c1c5a509011cf61658c4a8a6b1c4429a84a68e6f16641d2463f8c7e10e43c1463f85ae1de4028863f0c861e1231fc78305ae1de431f909f0ea60fd43bf834306660b941718e97044e39ec1df87808c7f01441a18333003a1e24202863f0f0a1c0c8dc47098566457a343c2e105c6344c6968cf701b22f5a2ffc4ef0f85127620f843688ab107c357428185c231ea120c9390f69086624e8c7a833b0b5c45984510482064c170819d0f7a1cf410c8c5f0362300210cc01f210d067610c81c7050205c41a2819d066614120cec281116611441208b0309d2014417382e309fe203c0f68543033a1f440a784550e121c4425388111b4e1f9a140c2190482064c00f8e030482064c0288345066617fc140868709d917fe0e3821988a20904028834506660b9c17081c5033a1f7c10c850509da165c2c8847e84330b8427f880f02ae30020cec051068a0b9c00c833b0402410c27685ff09fe1cdc2da8eea81ab03545e14199833a08640cc47e79df617fa0aac9d902a605543f348b385c231322c8c805098613b2228c2e1189a0b340284417803a) (ReplayFast.packedGroup 6 0x177e020804d003a03ac05545bd84660ad42ad459b80a2010402683450666007428284650b0e11e674c80ac83eb010402681f488a71e143a983c30efd07d60fa87628497089c75441f580a2097c00e910f015a166c20082d083a30b9c171885f1b5a09020ccc2e705c2272a0bec80d03ee1ea20b7c4c30081014631b816f049605f42de805082fb05bc31b8041009a05f4302880082fb010431b816f04960aec027817d0b2a074488986db0bfa06620e8c2e705c2130c23c417d82de18dc12582bb08a6010402781f50d86410c0e8817d02aa2ffa229c2030bbe1b6a1fdc04f0081092e16b865304950a763b781ed0ee907d6020801d03ea013412585b301520a342fe8efa849705bc020804d0c6e21420fac041009a05bc31b8800839f1d4c3c283c10f010666026880082df010400e804d0dc602ac0cc86c102de080403581f50452084c0e741f58d8243640b7806b07f606648fa820105c63dec12081f5112a0a8a0fac29d1f62292c5208e4113cd066636090d90c6e2b7a0b7c01d02de010402686e3015505be3608041009a029c82a86550ca21c0c82a86510caa18c436085a1014e0fec020804d0c6e0b8417282e302de114c471860f174a174419184330946013c032840905461c1c73d8227046608dc6f581db029e07d462587cd0c321d2c39786a103321ebc3d2824b072a16fa383c4090946007c31880a704020d0c19d842d0e42053c0ba889d03be1c1c0fac1f51da51c1e5d28c4b0f9a18643a586a103321c1a390d059020238d2383c7af137a1e920b7c201068a0ccc44a8509045242a4234816f160628941648a1c8d831b041fd8041009a007430680ac8e07201c3ad88128ddf0b841718323009e133230bc6170f9d1b6e2d985951d1505f60be87f117ca1f72361c2e705c2453a360c0410d5b007433ac04d015118de02082e105c618dc5c7822f04423894026903f0af60fd43ea4637808201342da85d9051a105a31aca0500810a2e1a1833b0c3e108a0e7c895039d0986145881504c21f7a145c6350fda0a2c3e5463585261eda2f6c70718c5179616d85ed215d164e3b781f70ef1161e11584008ab70d0c172833b05c644f2131c26310b5147e0aa8c0a85770aec32f8050894f212c3ca840b1069115607d90ac85ab0d0c19d881108450b3e26a884709950a5647787aa851b0b9c1728bee850b0b84172913684c713cc3e3426184120a643db42558b02092c7b585be8307167457e4047844a011a020c81d05aa098c412818304aa092c1278247100a1d743f080a50082206405f83bd1035095641288290c6e01441838255100a195412d88270b0216fc3958e331ba245bc3e94255904a20a431b8051060e0b9c17282c50cb61794395872d0e6a1c443558dff04aa09843f982030bbe0a143f085a10afa08d437e428584c21fcc2ef8829068a007c009833b003a0a3414582850f7e0fec77486750a5a1f4c40f88470a3e2082130c27704f21f848fa87be84ab0a9c31b82cf03ea1efc8fa87e10b0e083a0c1c2d504c6209418382950c62191c3278827100a160412585bf0e5a1aac0c1825504c21f843ae828f04890c1e17382e3094612a46d6882083070b540258263104a0b5414a864f100a092c32388270b0218c422a88190306128c2df87330e42129c40f84ef060d129e131882505aa0a5432388270b02193c402824b0c62128c2df87351bfe1cb436f82e705ca168c6f687f30baa09f439c85f703ea13a43df89e50e3d060e4138581068a0ccc17382e105c636b441084a90b7e1cac39987110dde060c40f85a31bba11fc0b6850a83070b8c1738dad104213bc8238da10fa6053c0c144558eba0f0c412430785ce0b8c25184cb1b4e211c3e9851103de157214ac0510c861ab4402426384c620a43258159180e209a131c2d504c60a5441386511b790a5616a82431042145c2f581590c6a174c39b8657103e20142778589094a0a9c7e787490e9a1b6c36f87211b4217dc2fa855b004e0a544f442d585c61e8c16a882508aa209c0ac86310cae192c4028829049207dc2e982a7060e295446688210a2e12ac0bf855f1f9e355c803874b0e9a1b9c35087210d9a065c6e5855c860f0b544128455104e056432b88050c9620a415385d30f4607dc1248631094e232c3608e331ba20c1c3e98517089e2082253c7a308aa209c16a882502b2195c402864b1052174c15384a70fc2171425181f70c620d1400f8013067600741718293052a410c4ec87bf050a05c4035881f099e13bc227852d0fa6146c3818b0922a6356a253c2490b1a0a3c36188ca88ab0b54412801d213e194422a90d901590b563d1801f0b7612d42c984d5103e1f9c41384a700a2190c31b880510520adc16a87e102ee3e42253c6310c8e41a44148a550e56129c41047e7903e12d41a283330bd6056476684ef0a0a1cd46ff87e70c9e20143cc8ddb0fe51f9e4148a55119a208428b8d968b27164c02881590c6e209c414859d0fcd164e3d18593100a1954327882710523b343958e331ba21f4c15980131d12014a2c9c6310f46093425a82e705ca07dc2c18593104e16743238829054e179439a8dff059e296444a857d0bfa167463487e113ca238c3df82790fe529661a2833b0b6e27142698a590a2e2082634c59d04ee0a2c3f987bf09fe238a2f2c5bf0b0a1b8c40c4593858a))) (q (q (ReplayFast.packedGroup 6 0x192c02084bd009a293474582950ba20abc16d83b3081210bc30c83a50e961e940ac8807105e1a8412488c085b7011c16d8041009a202409c876085b70144023826f00ee192c1a1833b02160e9c21681fd0c6a0ccc1a280b70a0a0b8c0208065097a01342938295081635446ca8d6d1702146c7e29006852b011c40b81390ed9087610e829504370144023826f00ee192c0fe8333068a02dc28282e505c60e4c10d83b3085e01946a48d6516f60a96903900684370e541c8839303fa01dc31a84a3016e0144023826f0c6220f441b883f0b5a174c02085f5097a1d0441c851704350a561c7810b03fa18d4028804704de01dc2e08333068a02dc28288b306860b9c172801d0cba0ff46f680e90726295c5f58e8b0c3e043c6c0421d87260dfc1c7810b03fa18d4028804704de01dc2e08333068a02dc28288b3067608743258041097a01342938a4d1d1617441df83950eaa1d9c3b6876504f7145c50586e0843b0e9c0fe805106660d1405b850506860cec17183fd084a35241d48d8083fb114405b80510bfe0b941718635008e09bc03b81fd1cf60d142e088b3045e3a2c1d9861f06760b840638e79074a0ccc28282a300d644220fec1fd043a02dc02384ef101d08760fe827b00a2011c137863500ee170405b82e705ca087415382a509de214c6f687f684f702dc0288294843b02dc0fe81f503ee18d4028804704de01dc2e084a3116602dc318834505c20b9419d82e30b063a2c2e884ef106e0efc0208841105a0bb425e864b074a1b3c426852710a610bc374855f084e0df20fec051008e01dc40a876b107a0efc424883102760fdc3c44077816e0144023826f0082198432d804d0f6a225c0fe84ef0c6a02dc266848500820144023826f0cc2196c3da804d00ee087413d90070dce1b344e182ee84f70104028804704de198432d87b5009a0ccc1a280b70a0a01945bb89c31d2a101a10ec63500ee02dc266848500820144023826f0cc2196c3da804d06660d14282801f00020094013821d048a2bcc61b817519aa09ec635424586ba07be8038fa7041901de0208051008e09bc330865b0f6a01341998345016e14141718d3f00ca2dc41b189450dce1b943668677043a270c177800100ee07bc66441fd80a2011c137865b008219843da804d080107866aa8b871b1e385c6b9416f9ada34fc4978b76816f0b9c05b85a305ca05bc6f6863509460144023826f0082013426384c3097219843da81fd043a066c0f087ae843b011c541419b83ee066a0fec051080105be31a8051008e09bc0b7865a82b307dc40340b780a2011c13788b30c6a0b9c1728041098e130c25c86610cb601343da85b102b216943de8ded0ba2187c10e82db048a204c3d7876910761fec42a8249016e07f43cc82a502fe248a122c9e509d218d40288041098e128c023826f0c6209143d0879f04fa0952122c58113ca13a402886350946011c137863120ce1cb436f90630be908761738051008e09bc31a80410986196c17281590b4a37b410e83450666142c45987bd0c3e0b8c30e84270cc21ed4026844718c631ac1be82630dce1b344de82ec843b011c028878f0fe21ffc14987ba82b30074549804082af011c028821c808f01440ab8041008e0074122867506660d140288047093a168c2828157048a11b40ac84790cb2403c2ff8c6b1bb62c4224ec051008e055c236815908f219642da834306660b8417282e3074a100c05185831d16187c1d987d488f311b40ac8157008e01441a2834306660b8417285b30b3219342c383a50806040c2c18ea11d1511b60ab845380a22122122c3430666084605384031451078638787a682af011c0ab85a700a2114a0abc051008e1cec020804f009a11b40ac87d70c62193c0ab87ef0eb21e743f585d30d720f0439587e51c663adc0f082af0f21055e02880470e76010423681590c9e055c0ac86310fae0134108885d0ed2174c12286670e8617dc2fc84ef07c60a14427421182b218c417082e30646128c334415780a2011c39d804105c20b8c191804f08da056431887d70946013414d829904963894108824702ad0846028834506661e143e3870100d6141415141578b7e1cb4355821108f20f043a981570ea911e63d3878102af055c380889688db0b8c026873b05ca216c3b583c1107a092c73d44538b0e3a62200c83d10b60f043b542b1942220b20fac4ef0ec9011e200804700a2114415881f502b111460268040880337f402342db80a20ac624e885a853b0744653423f85c217920fac64f0ec5067617090af05b6147a023c2e105c6010419181f500a2114432b8041009a166c2ef82a3008e06740358452833b013422886570c1d011e020804d008e0acc05ac01d08f1011e028845103ea195c020859b009e0a8c2ef84a30c62011c035876f0f161e243ba829d0ab9011e02881f50082166c02780650546128c199806f016a10cc22885bd08120d1400f833b0a5a195c17382e3008e31ac25086ef05a2089c11f82530ab605cc06e834b0b5606742bf86170fdd02d6199806f08a20d1419d852d149a013432b82e705ca0b8c21781051d960ecc5cc804718d612843778637056210042d5846d0b4a1fb405a87dc8c6f007400980cb1bbe44342d587590fc60efc3f2460f84c6127427987c107861d5a24ec49d10611576351851b0ab9) (ReplayFast.packedGroup 6 0x1e143bc82550f11087611489d8829f07d41008485008203541708219043622541148a3120b211a40a791f5099907d610c81f5043a010406a8605037222545cc8e8283730b840dc421d80a200743718a9283eb07d410e8219043601041708c7906660d142828469118d087610c8051003a053c02790af009a120c2d180ac84330104170813b18f507d63568050837f0d14199859f0b4614120dac2e105c60c8c028413b80a2013c0da84e900a20b9c170801d027612043c185a3152504ee52881b500a2010406a834505c20cec09d920f138a22740df41b5890a06d20e1c5a115fa0aea0dfc04105c2346c2a88cba80ef010406a82e105ca167c03b83a4837315ec2c841b58dde0142098c051003e06bc098814f02fe013c0ba8158832f06fc0da415980820b840ac8c5e82ff0104140415980820b840df8c0082a701041708d2f19e606e465d414f868a0ccc2844131835e0d1419981310a1604c40ac8193035e010406a82e105ca17ec0a78a5122b611a45189020829f010406a85fb035e0d1417082e5067641ec09d8e15030608a44e28a3713ee41640a985170fdd04c60d7815900820b8409881f3029e098c65e414f835e04c40ac819303321214020834505c20cec0c18527043a2172098c1af02b2064c09890af029e06640e1817f00820354318824d032e1a7435287110e6a16fc2b085850b0212240fa81830432145c4194219814a1b8c42841f5835e0104170883114523eec10c419783e6065a098c1af02b20b8436191f10f0604c41309211162104c609881af00820b8413190190fd504c602080d50c6204c490a87ec83330b9c170856d22b612020acc1af00a201041a282e705c2086c0ac819903ea15b4517834b098e456a0fac051009e05640cc87b109e631ac02082e103321ec42798a33035e08fc02880d505ce0b9414c82870f3a1e7c2d287831bda22740fa87b2833306bc242805100820d14170833b03321b0c263915b0306149c3d9821d8a2e31f20acc21b035e014402080d5068a0ccc170850b02b2131c5178a31112905661a28333035e142c09d8485008203541a282e10676060c44a852702b21eca10dca5103fb013c02841c3894606bc028804f047d05be07b81c300cd055e2ee8db4816f1c7436287da80a3014440c80b7103a010406a8631068a0cec32b864b0ca220144148827054e05bc56487a303ee07f441085270a2e12ac7e7874d02ae41920fec4b714a905be02080d50ca2209c32588290ba6195c40282a7068a0ccc170833b0a0a207c277816f1a5e07f412187a303ee113c3e9852d0a3634ca0fec82900820d14170833b1042149c0fac5171a6505be25184a514aa208205bc9d1104901de2fe8e8a80eb0454289405180ee01d402883e30082035431883430666004c0b780b702763a2c56485d10bfa014c3d18827014a028c3f084030efa163439d864b0536201441482a711cd01de03a8051008203541a282e105c63b840b7807702763a2c68881f510360ea4695842f051507d602080d505ca0cec17183b31cf6031c30f8e7882fb07d43b540758b46166403a415780820b8490740b782de014409d8e8b016e055a0b7c041068a0b8419d85b70b6a2714410882902b3145c51b4157904a0f8c02080d50c6217442fe88270b0217d43a0872f1d9a1e8c18385bf1ede093c3f080a50eb902de02880b707ea207205bc82505c20b9c2748ddd0946168c028804101aa18c441380b709e61c043df877d13ca1f8414d866882770104170919c816f010406a834306660b9c17288270cb224046f6871e80eb014402082e100ea02dc0e88a3100ed02de03a8051099616dc03bc04101aa0b8440f84ef104e167c2fe919d1d1501d6028804101aa0d1477082e105ca0b8c6888825103e12bc69782cf09920ecc8998d2a80a3010406a8631068a0ccc17082e50c1a0a141d28a290a0a16644138825103e1f84257866905360a643be900f0f7d011e42b85190fb101061fd8451008e014413780410cba07f431a80770b820ccc1a280b70a0a22cc17282e3149a3a2c30f83b30f720b9c028804704de18d403b85c105ca010432e8ded03fa0ccc1a280b70a0a0d0c17083a51202055c635404182fa07f431a8051008e09bc03b85c10b760ccc1a280b70a0a0b84172833b05c6192c09d838f074a10bc0208065097a149c213815906fa1b9c37286e90d9a19dc35a82ef078a000403a8b7107522e020acc2e302dd04ee2288051008e09bc03b864b027618d41a280b7067605643ae876b0eda1d943af84bd0ba6162c1c8852704f61d9a0acc051008e09bc03b864b027605f40fe863509460ccc1a280b70a0a18c419d82e3043620c40ac88071066174c1538041097a0194293882f0a2e157c5c691e51ab5086e1df821a827705f4171878d043a10643d3813b0f4a010402683bf0ea904ee0238077043a1e8422883f70eaa04ec3b7421d80a21ec405b80470f4207f431a826f00ee170419983450a0a0b9c172865d1bda1e7c13e8c6a82fb0874124817d0f51092610e8047101905f610e804702fa09241738051008e09bc31a80770b820b9410e865d1bda07f445986310b063a2c2e887f508a609f415787390b121b1a157c0b710810a5630f8e7b045e3a2a10ec21d03fa18d4028804704de01dc2e084a306660d1405b8505116618c417082e505c6)) (q (ReplayFast.packedGroup 6 0x106c30883571e86100c03e841d1152181c099407786aa0a82028c0130312063c010404780263b5c8e8862c808324ac6d1892c803f03b471b401d8066064200cc31d2011004e00c8051008203541a2833305c20b9419d82e3003e00743258323098612f42828527008e10241d980131a2234cc1d488390a2e20fa009c0470082035400c801d068a192c19d805105c20b8c19184bd0a4e004c1d48d130a6e3422023c04101aa006400e83450c960cec02882e105c60c8c25e85270b820b9403b8047074a10bc69685371a31011e023801900a20b8417183230986007c026807702fa0efc1584077808e0e9c02080d5003200741a2864b0676014417082e3064612f42938333003e130c28283431a2234ac6998d1d06ce10b405b871d06fa01ec37289c116c9011e02080d5003200741a2864b0676014417082e3064612f42938333003e130c28280131a2234ac6998d1d06ce10bc098837d1a4e2b6c37386e501f23b7436b910700c5004e02080d5003200741a2864b0676014417082e3064612f429385c1003e16cc1a182e50026011c20c8e7b045e08dc74585e9057202dc03f8d1316ce0a9468f40478032014417082e30646130c00f8046803b007c00c8051008203541a2833305c206d426185c10a0a02cc03b8d2b003e007203bc333068a006402881b5003e130c282804105c20b8c03b83a9003a344203bc04101aa00640da85c100ee20d2059c077003216cc02080d505161f0a03bc0190b66010406a82e505c60ecc14a8810808f20f42778836803f0064028804101aa0d14170833b0c8a194416a8811003e12f42938047045608b451a8a2d016e129c03d81e2808f0064028804101aa194432288110b6601dc02687b8803f010406a80190ca2191440885950b66007c2e687b9044201da00fc04d00a1007642484ef10810066028834506660b84171801f003a006428284b90645006600e801900820354330804700a201343b388550032007402080d50cb61ed41e08838803b011c00e8843008e007442a801f0082035417086e3233a20bc44a85b9077a20e200ec01f0082035417085b7233a225200cc04101aa006400f86050caa2e640dc8894803301440aa8019009e24e200cc0b306660d1400f804101aa14140a78153056e16d4173801900260074171849b0a2a187411680b482ab02cc1998345003e010406a8505029e054c15b85b505ce0b841718a2f02aa126c30e80b59d1606fc74480b482ab007c059814f056e011c17382e510ae1fa40aa82831d121fe46f681bf01690556023885500820354318801f029e1fa47b7872d0d56091c42b8581041d054e00f84e9008e014402080d50c620b9c17284a308ca12e46f6885510ae1fa43fc85d50506458a059c051009a007c059814f84a62762059c01f008203541a28333003a105c28286590e0202a200fc04700a202cc0a7801f098e20ac3e2884d09e205fa00fc14f0166011c028804105c2054c25c81990f5a1f140f9817f09e6215c0c18155003e0acc47280b5142601da00fc0b302a6011c0a7805109721f140bf84f310ae007c361817310aa066c02686e30ece0f0c4174155868a0cec293804105c202dc63e41538166054c2ff817e82a701041708c7b0166007c0ba81530b42416c6f5819b04ae1b8c0ac87570f820f0c3e341538166007c0ba804105c20554600414f8166010406a82e705c20b8c0fe823f04820a740a78a31033a17fc24d8a550c3a0a320a7c04701661f140e881528167403c059413b86ba462a059c051009a22f409d82e100820b8c0288d09008e06bc0e18ad303ba19ac36b840716ba32d433886910ce61af4515814f009a082406a83430166318c18180f705920e9c1d4829f1d36073c68c8269021610bc86241dda2f6019a0e1c2e300820b8468480d5068a020465a8b5d080e24bc36e8d190cfe00e46e48d1e8337080402080d50386198209dc13b13ca014417082e306461bbc2db84c103360204023804105c207741ae837d0dca1b5c20385511685077602082e105c61544659419b808203541a282e105c6066c568814f03ba0d841af83631a2634345ad8625085e403c74c8d0b196603e42c941dd80820b84171837d0dce3b740b78cee833706bc023835d03de00041ae804105c239142a88ab4829f08041a183330b2201dc108413b835e011c02082e105c6344468e835d02622b6c09d820d0002391209dc2e100820b8c688835d0d6241ca098c2e105c6010468880d5068a020465e8b65125e151469580391a65011e10c814f068a0ccc285814f008203540fa89d904a60ccc1a2850502e208743de865b0c3a0b8c30f84270ba2086c09882e1008e066c6318c21027601ac9008ac4833707d41998345029e141410e87bd008203544ec82530cb6187c17385a505ca37b43309131029e010406a81f513b2094c1738333068a14142d282e50cb637b40b8821d0f7a187c02882570446089c170847f098e086c097814f00820354330865b0f6a090c541814f033609f409c876a808f07d41998345029e14140b8821d0f7a010406a89d904a6196c30f861d05ce16941728ded00a2088c11282e108fe131c10d8343003a03ac073868703ba011a0cdc14f090a1ffc0cd879e808f14640a784850f36011c0cd87d08487053c24287970f26066c3c6413b829e04ec02080d50c62) (ReplayFast.packedGroup 6 0x2dc54f855102b10d6e29b8ab0832f0194551415982622abc05bc367016e154462b40b7874a0d9c2058453016e1194190855106a6065c62581c90a6e0d6c1ca815918b6135c10e44659f3615445d040b79f3602dc5c8445386ce1146040844f8aa22cba205c367074a102c2a8844f21263132227c02d001a4794876842782162e4c7db8c188817154420590ff1899102e6088065163d10060328b2a86cf0e942008367081624bc7cd8bbf23423e1408581010116223c671440b8816329a20bc1db03f5102e1038321082e15141a98fe723423e146da810b03a6102a212c10123f5105e566838f175e13dc7b290de8817102c7da8ffb238d102e52d887c86cf0e94200840b212600b44978f9b1126042c1b34413805a47948768f9b021636547db8bfa881700b48f290ed1f36042c1bf4401874a0fec2008081170d10060408b4f01020c8456683531fce081c4f6838f06ba0df437386ed0de61a5486f8b19238e31ac8e5902687f731ec1fbc06516790fc6594806518590e961d283c506950fa605d842a878b1544629434b805a43b46c090070dca19dc27b834b1f090e960408b3886b717cc1a98acd05f60e3c223835b22f90e568b08f650d510dfe5ce8fb718850d9e81a8bd4845f0404045841b045d0d361bb89c71cd10d2e8e68bea868b0b2489142cf81d60e3c16d42b1a00e009c84c42af86ee0904171413182620abc16782b106770cec551433386a209bc1e3805d1e2e229413182ff017a38ea15dc3c9075210341818613090a22da158c2b10576315c19980fb06ba0df437686950dca1b5c37386f300b60b248138145021602041a2892f128e0efc1f483c723ba32821a2c0fb06b2016c1038345162e098c34f8101219e10cc5bf852f1bb623b21a2c9eb01b2437c5bf838f114a0122199c35901022d5c4978f9b18ce098c5e342bb86b202045b1892f1f3634a41318bd2856313741ae8f1706fa1b9415882bb05c302045a142bb925e3c241bb8cb885630d741be86ed0d2a1b9437386f31e2e081c04082b101f60b2481381450216033415d82e106660d0e4978c7686672d84757838f21a90b86199892f05c10cce58980d916c10aee1ac805b09ba0ddc13190f704323c241ec83d70576385476442e19f362f42158cf1709ba02045a9892f05610b3e1578131059e2be478b8ad4859f326c1ac8f17196e33c40408b5f24520b82157c131055e0b3c199833b9e2e2ab2199c131055e2a8c167c2cf1e2e315c1ae837d0a8a1bb434a86e70de63c5c1998bf91a0e03ec813810b1f6a393434f43339e2e33d40408b88859f31341ae837d0dca19dc2a282ce862b020459942cf81020b3a175c0fb22d10abe63a8f17193504c61ae813109ba0bac80386e70dca1bcc36b82af1fb60e4c000802721be09142928a77090a2a641bb8f09116e21145308627061f3a948bf42f1872626c2157c359200e1b9436b86e70d9a1bcc26e835d1fb60e4c000802705da437c29282af01f6319c1318b9485d704c455490070dca0bac04082f0860f13dc5dc42f189ba1b9c366802705e2111c4db82ef071e1b9433b8257167200b48768f0909ee0ddc5f342eb89ba0204592802d21da3c241bb8c3c82630d74175813122162a742a28a8e82630d74885813085d72aa462980810a8a0b9e5be802d23ca43b4153c2a71b050b961648eda85c70ddc4e28dc304310b8649e8d2304c62f3c27b810d12050b6e2f58eb085ab3e6c5d942cf82ae2d9a15dc2bb07d60f1c1e5821906ee3f2458a42bb81f61e1a158c8851e110abe22382eb230626da12bd0d5120e095c82c42a7821604347db8bec854b01647d142a186ba391214fc5b70b66134214ec24107c10a6e296807b24410a5622080c88027004c4d74031802600c2146c01313750a2e00984f8850f004c1f8418b8026062a064c01301910a160098314824b004c09240b9802602e2140c01320fd09ee009920884df004c6e2426980260c3a131c0131e490986009841284ab004c233424f80263cfa126c0132191048600981208493004c78142478026148204cc0130131090e0098e608483004c2ed423f80263f1a117c0131e8508b60098f948457004c799421d802636fa10dc0131b550866009834c812b004c04a415f8026057a010c0130041085e19081a900a611bc17e80a5178908461c78048841f188c219420986ba47147f590a483fb071c284419d80260d546e288a7033907d626483fe83df181462e41e38e161b9201cc4dd007107761c5902083a3004c26e83591b8a0dec02d84670332229c24589b71dc247e445b41cf8b6e3c3a0e1c62311e906fe3a7860883730f3c7de41b59f760e7c0838f991c4106760e38fc283371c641cf81071c423bc42764199802613741bd805d06aa1f2477541918026393a0c2c1850976368a0c7ce7705f5062621580a7213904de26f8efd23dd04d609a8139026e218a0c1c5a31d8105fe0838fbb00b60f5405d417d9d221234332415999a202045a5842b1f3604045dd4155871e0bf20a9c2cb01de235205dc01301163d14071841b026622a405d80c51e26085c05440b7816e053a098c131029f020458e4131980a4794497810b021a30247db8b9081ab03548f28c0481ab042c0868fc0816f022c0808c0523ca042c08a888f181102d62a88c0c8167155c605407d8026040c1ea808b1ee6))))) (q (q (q (ReplayFast.packedGroup 6 0x2a8a163c1a906ee13741ae8305041a0e9c24284cd0a5622dc5e1807b0c46141421c86628573376c35d42758116042c336814101d643ea0cec00f02220034554412b8c5e3bf474789fa801b06740958275005a00342a891e3056345847c2810b18aa3edc5d0427588a204aa122c081165d0786064905e833b0f14095c27502560914038819d03c247947cd810b1f6e2fda0cec2750256091478e8f9b033909d60958245203a00b41ae837d11263e6c372810b0cee1b5c6da840703a612145d78fb5219e0cf41a38ddb0a6109161228d8506b200b48768d7f04c604f45f4425187b2139410c4245a03a0d2a095c35d025602041228e73170e137478e84750c5e0b3c31f4245810204ac1228b8716c63c7480380eb0dce04043798f87162d091680e8b6518d62d3c80386ed0d2a1b9c37980fb1d36042c1c98f6321be0f1c7da8b18825702045bd901d16f10446095811106b614dc227824523ca042c01690ed001a15445e08fb719c9091629b82e68223003c0958111156207462a28a9e82230744128811104ea0782088c111048a0d7416f90070dca19dc36b8b3d00ae00b47cd889321da36d42038bf3021614747ae8fb484a3074464f8b39005a43b42a28cd883a3074412882751b2e151467342759e3a09d478e8b3b0a8a3e6c0808bbc84eb2e247cd810117f109460888245167a15148f28f9b239a2efa122c4131719044623482451e3a0d7416f90070dce04442a28101174109162348f1d06ba0b7c80386e70222082e0808bb083a3327464f8f1d200e1b9433b81010a8a0c1c5a4412b801e020409584e90336054c556419b89d2065a095c08102562ab478b8aae8257066c095808115562a8c1ae90070dca1b5c1638fda837f019456d419d82022eb20cdc081155104ae007808102562ab478b8153805e085a095c0811546003c0408aa9200e1b9c55086f300ba00bc0958a79024645fc04588c3004205460a482b8825703ec7c341118de63c7407582a50796135c1f585eb0c7d035e11d8235025639aa06acef908d502de1bd84dd138a067202cc05d04aa0192007c00f155a02dc75c80b7001e016455184e9200e1b9c37286cd0cee372c0328a6123ca13dc08580d680b3003c05b80d500b2003c05b894523ca1b9c085810d0d9a035c01382ef071e440c03b8a7881af184453b4059801e02dc02c80d586762c1475c8ada80b302dc0078059151a009c06a8a7114da37a437386e50d9a1a04177838f03e201dc52f40d5816e003c546805900ca003c01390070dce1b34177838f0dca1a0405b8aab00ee07c453c405980b20cec5574059951a401c01386e70dda1b3434a82ef071e298c0328a9f079e01741bc83550432135c462835d05be42cc53c8059065e29e455982cd038e09d416b8aa10362439406b894c801f02dc00780d5022205441a189450dca19dc7c2807102fe3ae48f6415181aa0c540408eb91675053e02d819a822303541bb81110d661544626411180b60ddc12a80d50d6631ea06ac14f01aa044487f811100e2041c0bf812d05624794223810d041647ca088c02d21da01c48f2810d02fe2e6a06ac14f022243fc06a4111a1fa081c088802705de0e3c1ab805b047e139412a83cf02a2447c21781be8223016c01690ed0221053e0a790ff09d2019458e415186ee0f3c734835700b608fc272810708ae3efa0a7c14f004e05440a990070dce1b34177838f1e46020458b8b7f01b22d5a0a9c20703a205fc0a941d1810e01920a9c027020e020409681531bd240bc37284470d020744105c4dd1dc2055a0e8c1f11631060626e8ed482af10dc1ca82d712162654026813482a7041c5c08b15056213742238c671dc20b5c21b81531709054602d825507ed053e02d82071816053c12a8087164e37a4372817f0d0207c4585414f85d20fc2089c4bf108a0c92088cc0d04aa3022043c4dd03a20dec4e2400f816e003c29b80870222044c8db8eb917f204f61b38944822701c44a286e50cee055a088c0870222020475c8b88822302045b340878a6e021c87f8396810f13a487f8400801f02dc007814f010e15148f2810b021a18445df4087805a43b46ca83cf23ca042c0868fb517f5003e05b814f001e021c07f8f170a8a315a07fc5451899021e0438f17125e36441e78107073e13b2043ccbf19ee0b2403885dd00fa2f5c0778072801f02dc0a7800f128a294c372400f816e0e5c0078605004e00b487690070dce1b9437686cd0dae1a541778947077e0e92007c027141600b402b83e305be0e548f29007048a043408981110dce1b9437685af05621b3433b86d70d2a0bbc6da8947072206041df83bd0c36051438987170d12021c09e80ff001e082c0a88250872f00b48768c45079e4794085810d1f6a2e7a1b3cfad09ed0b2e16b83951329053e0a780811679053e0a782cb072e0d9a1d2c357020e01f47cf8bf518ce0d146724397804e0ac480384470dce1b34177838f0c0a041c3a38ee085973eec165836781020d9a1cac2e50e7a31721b3cb3b1e2e2cca165c2d706ae009c1b3843700d6020480386e70dda1b3434a82ef071e23441ff83d107660b2a1b3c3cf0102009c16b835700b6041c03e90070dce1bb4366869505de0e3c88f83ff09f60a1c20a82cb965e2c345a08b31068a03bc16583bf11a5056627d83968263020458f40b78262) (q (ReplayFast.packedGroup 6 0x1646f48d92818b13741aa821d0189065e00682090c0a04f62ab88f682430034090819718f904860dc813d18ea00b48768f9b128a224c37386e502163b7433b86d71b6a251c20381d3074e12140908bb3057232e209ec00d1c8232740068e411936003401690ed1c82155c2a9813d19b106e60dc8c79001a390464d41b98372155c0f241b983e206e463e41f18262020c0f884dd001a0d741bd85570aa632dc62e837d1eda1b9400086d7041a14942428f77197107c60068e4106b506e600681979c82327a090c00d016b40dc0db8c5e801b0b3c122800d016a003c3bb813103e22ab205ac121016a065a090c197001a048409881b9060615345594197826204840cb4303801a04c48f2810b021a440a0f8c12102620c0a0cbc19714c5048618a800f001a0d54098839111f606041ca82070686020c1bd839707320484087839d02821a3434081f0873b0e64077891513ba3c021ccc35504de0f5454289d51e010e5e4f18f0115fd0e460068355040e003c09885570aa629944ed8c5d04de407c0c040c589ba0d5402f83d502061844045821904de106c09980c50182004c1278f7321550d0e1aa83cf04de020a15cc2b9072d0cee3a882f8801b0c0400681310aae2a7a181c54905bf155c560418186aa0602167c13103a104d62708134854b137c89242a180a21452007c00f05420cea122c1311561003e0988ea30686003c1cc835d06fa1b9c1678245040e0a8409882df0722299455a89db1c620dec1a88303054a098c53d430389ba0c047188efd078e04c4150835d06fa1b9434086d7157a2544181840d090a184c29342a586a21bcc15290df09ae0e3c77e8f8905fd0e6612283990542003c098853d0aae154c5618c5d007224bc55e4399848a0a8400784a302620d74180853d0aae154c55d8a65158631741aa805d09ba0dec0c0826f047e23d41e38abd12a2184c2068e1b200d0e5e1bb842d068e14c20dcc6bf0372042c1d38e1d1f090a861c882a117f90e462ab800e85430d740118f6d0542003c1adc55718a50a86122800f0aae008c1a1855318ba46bc0d782a08687003c2ab853d18b50916007855704890cf680181fe85cf03e475841bd8586474a05ace170679003e180800f016a06f452e81f781ee312a05ac2e703ee06f405a835d004a0d0a0fbd153037902d62a281bd02620d6c60580b5041218142ac8c4911d207dc75e8b2c86b70d740de81b31c8d0d0e7ed8131061506f60988343153e0d6c1a181bd072233a460f802306ba3c5c8ef8cea87230d0c5fe839106b60d0c1ae80230a6e0e5c78b8f6d19b50e5e1ae8f6d19b90e461ad83431d72315a1adc343189907062fd865a837b0b9c1a181c1189a0d6c01181bd05410d6e4fc8c0b13ea0d6c60b836786420d2a1adc35d06fa1b9c76e8f17183a41ac81b41c186860b9c18a835d16862c7c5a680231c8a06bc0e0858f169d0d0e173835d14020b9c1a18c0086970d3c1bd805d05f20bec1ce845b11550d0e5048c0b1d7204c41ae8f1706fa1b9c76e8343187e255c81b4343837605bc81b8c2483ef081c05b4193832607dc80b8052867b04c4555433b82622a32197c4dd13fd0c56038813101050b9e180800e82ab111c0aa42e1866a0f5c2358fe683eb10bc0fa42c78c5614b2136c051119d08ae0328c4c8453113481741e584da2d3a0f1c1e31bd104f601c8c5c8263079409e8611021646dc114835d02620df437286771f0a0b82098c1e5027a184408383d508363d1c098835700b601940bf81250dfa0c5209ec08104522cbc114813d174108a62a881e504520b9c0988f23236e28cc1cc83a1232a0d5c040817f0456151469942298aa2079409882e704520b1c0408b65036b1c6402681b485cf04c40f28065020e0d5c02d82e707aa05fc0458611024a3dcc18ac41d08050b9e09880650452154459e42298262154409e8bae826304c417381e5040e31340838f1d0e320e7c710814f009a02c411490a885cf07940838f1d058f0c040308557001d04c60f281071e3a0c04030800f00b6155c1678131005a43b429e8c1904aa307a158c25519c109162a48c5883cb07941228557058d07960f2854905620b9c64e43079e3a071423a8ecf0c5e013c75a43059756098c64c42e78562079429e85570aa6337c62e892f007233620f2c2b103ca326a167d0fd03fd0ac6163835d06fa3e6c37286770aae0ac2163c06106020032128d13f1f25070e1bb81c283cb018418084a3001906761bb8250826b0f6410c411183ca25e2006c00f022200340ce8135155a020c803846f03520c8417e802f00a606841c78fe7066a0cc478b845d1cb20e8c1cd80cf01461b9c37990df058e106c4e442c7840e2a1c4ea8a7b0a9e15f47a7870d151504d60ce800f0222003409a8aac837f45fc1ed81231e6d066e2da808b1bb6333209acea306ba0df409a819b14c504d60df88fb026906fe0df8a70826b0b1c53184330dca1b5c1ae82cf000204d4242830322520ea456b413586f606a426e84cf099a14ac45b88450ee237f46ed807b0a0a013419a90c51c5204d453e887e859f06a40d0837b1f6213741ae8207060a08341d38485099a14ac45b88450ee2376c03d850520be0cd411e90c50b8a055a163c6e50dae0d741bb82c714ce29947ed8001041a121445b86230ab229d2163c6e50dae0d7416380011fb6) (ReplayFast.packedGroup 6 0x13741ac821d00720bdc191807d020210cc46d83a71a8e03ec67c43a7874e318217bc4dd06b2087401c807d02021a7c0458433071e0bdc6a38cc719f211546a742f798c20bdc1d3c0fb0aae330a17bc8db009a013c17b8f0b0152096425943a580720e9c1d241e381de078a1d3c39d18050e9601c83a516422a544f88c22874b00e41d283a716aa29a45b78b5b01ee0b3a1d3c36324022b948bc8ad0874b13741a88e5f043a0d6c1d2920114d10e969008ac715c22b8c07d89451116045437286ed0d021a5409f9094873b0d74552432f83a60cba1ccd0ef04790e5e6d181fa872300fc6f190d7035a089c1da4365807231fa1aec1b3189d0d6e1af836316d90d0e0c091af088e06bc4be42ef8dce1bcc1f342db8e8a024401042cf889a25f215dcdcf1f910a7e28182411c01095e1aa83d504dd04660118fb3191903fe7948d608073046407f901d238200e207fc2cf01fd046608c829f00720b3c00684dd1e2e095c55c8c15196a016c1ac802718c603ec1c98f710dee33441e383770431095e08c80391e2e137415d805b06b20b6c040810104c6038483780bb07be0f744e38e15136e226412b42db82320aec1ac805b00723c5c14f800d09ba17b416d837704320f1c177808116463e345ae42ef801a2ea400684f70cf21bcc7b18c7285b7003408c82bb0bda318c01c8f17053e0b6c006868a85b724f45f080031a310aee08c80391e2e0a7c167800d09ba2a5c569802706860e4c17786cb0dae1a0416d8a6b06f600bc0c88dc705762bbc8bf90dd038e11048b342bb86ca0aea1a1c00d152e00e478b8ad30263009c88c8a8082330464167813082330b3c08c835504c601c4006892f02fe2bba08cc4dd06aa0b3c07f805b047e00346478119001a2ea2173c06101050b3e0308083059e0b9c1aa826f07aa00341d48f5517510b9e1aa84dd00ba08fc17343159e0202da182c35504de0f4c0c0830388c211cc458430186020bfa167c0391e2e0b3a180c2410ea10b8e0ce82e285cf003464742db805a003433b8f091e520ddc57740398072003462841fd889a428a01cc00d192207f40068555125e325c01c8c8e853f003464641fd801a2cdc180813105ce03141a8806109ba07f48c9802f06a209bc02e845f05b614d414f40c589ba0dec4e2835108ea14148c980c485cf0b3c09842db86a213741bd826f2326271447a85e31f123da41f042cf801a32343948c72857306cc60242a596ea428c5ae429f8716008213dce8d0c5d09460268872848b017c08487fc842f04240c8c05f032108263238fca83e346ec29541ef801e3b5a0dcc05f1ed2086201bc14b00ba00dc8a881770502026c04f8250833302b48c4825082df18941bd89c500ba00dc0b781650426004c140809b011a022404f82510afa3d3c24b8de682df05dc0a984432365054e0bb8443126d04ee0d88c04826304c40068b368263020407fc00d154d0296137828d11d5003e1188da3108900360528c4b001e00341ae8e4302dd03ce65d8065169902d612780ae814b1544007c0f3001e003405281990eee04ec65e824503c9029607980b5040e003c006813101fe066419081a908de0a7c7f382fd066a054c10b811b1e6a06bc10980a5014e3fbc20d8bc900ce3b7436c8545169d066607980b50a7a329a0cbc08904f503ce09d800f032e3b9c05a80f31899065e0cb800d01ee003407c8c64832f03fc007862f07460e6c1c783511e2e11d405a820706ba14f42a28cdb143a3c3416d850481ff02d407f854503e104ee2a280b481e7003410485450a8207ba05ac207016a03cc62c8207016a03cc006835d18d606dc8c640f3801e3b9c0cb80f3001e18bc1c7835108ea003409d8cdf1896288c4a280fd0dce3b74379839b0746019c1f78f0d035e3e3a09dc19701e600340dc800d041a4032079c00f1dce003c1a8862f08ea0e6c1d1813b216e003400786770dae3e14203810b090a0a940cc8c6501e6385c182419981d603f407a89fd17463c142be413b89ba003c0068705035e04ea0cbc00f1dce065c62d800f001a0d7426e862f071e0d4423a85050bd60b9c5a48a1b0189065e007862f071e3c5c0068197041a06640dcc0f901ee340a0ccc0670aae3a1472d8d86832f003c006835d09ba18bc1c783511e2e11d40cb85050bd60b9c2ab8b78832f13741a8847506f6065c4e280c4832f137428240c58c5e0e8c017837b00ba13741a884750482182c3a8862502964544382822d013e05da05ac19718f6065c05a80c5040e0c540078199197e284c7808b428333003c006835d033233dc106918c833306a4234845d03023ec40cc855916d1065e0068197037209165488ebc83730fec0cbc0b5018a0034007835d0372316c2348355032d06e6006835d0372083472341b9801a003c234835506ba065e8e28eb2816b06e462681b9001a0d7405a8197231a33c205ac37d0dce3b7405a420d836e31b20dcc1b903e300347208c52837300341ae8e411c8e065e0db8c64818b031463c80c50243155c62640c5824203140cb81310545065e00682090c0a065c75e88e90ab2315a0cbc00d14ba155c0fb40c582420fdc0068355041218140cb80c5169a33a4625805d06f609bc26e82d7050e0fcc1ca80f711a9031600682090c0a03142ac8d98818b00341048605001e04c406289150a1e156476e8b8b0dce))) (q (q (ReplayFast.packedGroup 6 0xd7c1e2415b804e41d20abc00704ae034c01c802715c642c457041318072009c66191111fb5034e01c84dd01a608741a881310e7e048463c413189ba08741a88c7081a7001c12b80d3040e0dec26e81310e7e42fc114815715b20d942008d2482af095c2ab8cb9196e100455a413184ae0dec01c84dd0262055c78b8ad11a1a10046854157840e331c5208ae51a8e353c68781b301f20f241a881b9042232b2098c55700172adc888835d2401001e0f1800718c6055c4ae8ba901de078c59b815703c6001c4ae800b00b62ea48cf83c700b609546318c8f021a0db422890e518a1002e0ab800712ba078c184800a82332e5c0768a968017002c0ab800712ba078c39f8119172e2a5c591850f021a0d0c3388c3b0d22432c6314119954e431c1678c908017055c00381e31ebe31ca003c1e302ae1cfc16a813116ea30cc6b18ccf032a001c2f68bdf021a318c0d8800a800f055c26e811900b60d6446b82d505d20dcc01a83dd000e03ac205400783c604c45ba8c3305aa009c0ab873f1ac6113408c8ccf032a0d641318c630362001c6b081151d35001e347868d0d2e19dc0ad800701fd04c616a81e3026217b419e8b9700062c8a19ec2d5004e055c26e811900b60d6446b83c71f150cbe08682ab00d62422005c1ff0da61b2c003800b0cee36cc820413182320d6416a81e304c6318c07d81311646305461a81151d361a3c37990808263078c08c8c6301f60d640ab84dd00b6235c1e38f8d05a9046616a81e302ae1cfc08c813118662bb46b18bdf089a429a098c11905aa078c0ab873f0262302c5788be3017a009c88d8fb28263046416a81e30262009407c81fd172e0a961e58f8a8263046416a81e302622a5a08cc2d503c6055c39f82a518662bb46b181ff0daa3a1408c42a585aa078c0ab873f054a41f457842a585aa078c19782a50e4e2a5a197c1e301f6318a152c2d5089a3c7c16a844d054a055c0f180350dea0644631815703c60dcc2f88af70c463d8445b42a585aa078c1528a97234630d2152c2d505d2078c226832f054a29aa197c2d503c6055c1b98035065e03e45778115079206444eb836d09ba19dc34080790822074c3098f610a610cbe16a844d1e3e0b5401381e31ee22bba16ac1e302ae1cfc1b984dd0106016c1ac91a90722235c65a8d1b18562d7468b83c7032a0b545e68c6301e21cfc68d82c9067a34642aa8073065e348219ec0f1021a0db422890f285ab32d41ac84dd04c6318c68c80fb03620b2408a836d02821a4c3468e5d0d0207e444184108453017c01a83511c5a100c77e41e382ae1cfc041805b05aa078c19e825504522cea19ec1e305aa055c041873f067a2de439f8c0b004e13741ac805b11ae0f1c5ab80fb1f150cf604182d503c60cf42ab8b1f16922c3c01383ea867b0d6413182298aae2c7c1148b4a83c70b540ab808300b61cfc1b1833d12ba09540968407181647b40f18413089d1146347868d065219dc7f4444f80b609544ae873f17e2319c20ad01321c9104e0138255205e111c0c0839505ae104a0f1c95d177a33840f18c4a880f055c19e895d0106016c12a82d509ba0d6446b83c70aae101a209c4371215101e1b18c4b080e2eec60c810d01de07fc36586771b663fa2203cde90dce1b9436681ff172603bc385433d85aa055c39f833d1816009c203908b19b62fa408689450dda1a544468e9b19fd101e4a2808306b2098c0ab873f067a104c6bf84dd00b6235c1b986e50cee1a04203441382ae0b5419e873f07fd0cf616a84130aae0d8c20a833d182d10567cd89451c922e4a209c2d50106055c26e835900b6235c1e382630aae312c2098cd90452305a209c94501f63e0a205c1911ec20c647d088f885ab055c04182d5040e1cfc1c88b630aae2d0a16ac15709ba020c1ac805b11ae1cfc16a895d04aa0d242058cbb17a633cc69491ed081b03bc385868d21c9102e2ab84dd06b2016c46b834904aa257465c8c4b03c62eca16ac3630106081c0ab873f07220b546928cbb08162f4c0868e5319e5102e39f8a3119760d64103837309ba034c131836519e6045407d8e9b0d221bac4a242d582ae020c10383910816155c16a8cb68817020c0ab820707220d6426e805b11ae0dcc1ac8263128a1b9433b8681080e155c65c440786c60f1c08a8ff70822074c3098f968723016c1c8831186e60c741888562872313741ac805b11ae1cfc01a9071063a0e0c1c88df88807370418e83111ed11006011835f1ed90ffe8498c0a8453009c11443f787b648846ed8fd686cb34a41b28bf087e73d840c843f186e600d426e835120e2370418e8efd1bf20c441c18f691b522bd41da8109044e3c2a1b2c351037237020abc15706c90fbe77f818087d703c44f441578072055c59a43e7832607e217bd1fd205d055e01c8c0301060bdc78b803907ce055c630805b04aa00e4641803900fa0fac0778ba687d7045474d868d0e162e9a0abc08300b6095417b8f17007232cc6628027205e111c083807d030204b40ab43e7807231c4013908b190104e609c8860878b2b847238d0a874f0b248248bdb043a353c08a90271e5e3fda1d2cff90dc90bde01c8c7f00720e9c01c82f70106321402d83a504aa155c6258cc503c62ed21d2c55706b7330c7cd8bb485ef00e426e83a506b208741ad82f7074f2d142ab8b6e85ef) (ReplayFast.packedGroup 6 0x13744e28445007a080410a82130136029c05081f30dfa042400a808321e2333201ec007006a3b4400e80eb06e613744e2810900be022c0c891991cae06c41c7821101ba037c0ab8f1b0b3236dc2e6817b04be020c03d850302460fe401e827304ae26244c8425784ae0a3c141898c84af25fc13e89848423042402f919901163b441b984dd138a11146ea80f50421055e00e810900be037c78d800701ba042c8cc837309ba27140458e57006a06440d880a3071e3b44075808300f604748bf866d2202099c0bd83f9058a06bc281825704e6055c152829903da0ac4257891f12760a0c48d42b1927e2484141891c854b32d455c90b5199d0a6614c84af096a246214cc97312ea0a0c4bd415782ae12c4257893484e7318c2ab8c4a84af007c68d8af1216a358a108cccd218a167c7f941f38a0a141c19c8012833f22e40ed852c829f198430e8ee481972bd46fc401d86e6137413c801c807b007c57887231a35007e00f87231a52222c692401f95fe222c57c401d8106001c0cf820104260dcc26e89c5003e006c044823d1e9e440424c801c803f0174003819f04260b44100837309ba271400f803d088a0084009821102c2141c0a7807b04e629f41fc88a104ae22240f98c4a803f0dcc26e89c5088a0d44317801f0a0a0e6c0658e3d0a59067e0cf84dd05270dcc13c419f800e0dcc26e89c51da209fc0cf81a522e61594060c035018109fe88981770036052405490fb1e5909e6131803523a6020a131c2c3057e14b2065c59f1be103060448fa1019e030406542579192228413c88d484530dcc293830d0859084672b823d1f42417a0fec2ed1cfe1b420adc15b129618cc4c3827f131d078e4d586830bde18f44d641b985320a4c4c241b187da408c743415d938a0e3c6ea80f5199a042c0ad815782ae0d7c506837c82af055c0a0415b858a26044a541578d1e1a543668e5b05da348a057c08b0ae602ba0a7c08b00be08541098eef08363dcc01e824f0a0d04c67ff814e8243045459b411985de37a207acddb20a23a92069c4dd0c4a3a9a05ec10120dd02de0f88237076a43ba059d17518c501667778f1a803f0d44180850480170d7c848837c800f001c040800b000e017400f825704aa02f402c80b701662e5c08c8c35201619c43488449068630ea059c00700ba007c12a800b191e02f405b80591e3219c4348866f0d9e0094003801f04ae02cc39f800b1e222f8c22483ef1aed02de0058c50803f002c02c80bd004a034c00f8c33016e2e5a00fc0bd001602cc02c80d3003e1cfc07a8f111ac503d602c80bd001602cc069801f1e3219c46e6873f01f203d47c38be281eb03e40d982ce803f00946678bb7003e0a92069c0bd00b202cc005800701a603d461982b9216903d60178191028e1cfc0d98f190ce61a6c6dd8c9081a7016405e80b30e7e002c6698c1503fa333a05ec00b154d0166059800b000e0dec02e8c7323320162059c03918fe002e00380810016001c01c80bd01a61cfc05940d38072002c60140bd80ba304c54780bd1726034c60880f504aa30640768fe11bd103d66088025172602dc60b40d3840e0dec02e8058817b0dec26e82570452305c9018c108017001c040800a809332cc78b8cc68017001c069800b009203d4011873f00ba048478c81b30cde3b7436786e71d2604c412a80bd1936008c4f441319bd242d41db85591afe111c0c08d928243008c090844d177a03b48058edd13d21b9c66d8de90561048678f902f003e03b412a8bba81eb0124003800b01a61cfc103837b00ba016407a855718f103d602e837b040e016439f80f519750166188805881eb008c103837b00ba03d4188812081eb081c02c8cb9176629246f440b7879603d47c5405989ba3bf41a483f08093002c39f80d3000e017402480b704aa016455d855715f10166013805903fe1b446e685571fc629ea05bc04900161cfc06980b7157e2a1457f810f06be105456540b783fe155c36786e9122d016605e89e88093002c39f8207000e0174024831115b2155c55a404980161cfc003805d00b202dc8cf834915b2001c005805900ba13741bd8557009102de103805d07e22b52024cab500922aea02cc3e3040e01741f88aa280930d2477e400b800e00e400580b700b23204005802720ea012205bc0070092002c01382e9040e00e40988f19036619bc3678e9302b6055c05b81b08263001c024800b01a6081c01c8bb50262402c05b866f228e331a024c00b004e001c069803914fe012402c83eb15c1012655b8027040e2b8c1af855715ca02dc7ed8ae08017001c069805d00722a94011800b04aa01240ae8d0b1e2e155c6a3415d80722a9402e802300923c643388dcd040e155c0dc805d04aa343c5208332809309541038cb3142e330c00f88a51f66012474291c8801700e4552800b02ba06e678b8c7082bb3c6476e86e70aae37a46a74157a2b2353a069c0070072095c069802702ae06e439f815d02b60c2c800866f0d9e3a4c64d415d84ae2aa4013815c8373095c1ce81b9216a32020dcc257004e2b840aecf2113d1055e0698027000e095c0ab873f0372078c1088d7f02ba2be2108c02720ea1cfc01390b115fd078e39f8abf20ea336a0dcc0271d261b543678e850dd2155c8978fb3122d055e003825701a604c40ab81b300720ba40ad81b19a8a)) (q (ReplayFast.packedGroup 6 0x21dc7f84017800e13740b480b706ee271428285070672005c01790dd045a005426e81690a0a0d44191800709ba14141a880150072056a00bc039002a001c26e81690a0a0d4428380b706ee271419c80170c560c8c0d2815b83ba24ac0ad401789ba141419a8377002a22e4293819f093e08cc00b85791cf505a605b816900ba095400a803902e235f421c815682d3001c2398461016e059604184dd00b60d64171415b9ab205a466340b789ba066c2828351002a0c8c05b84dd000e056c0cd850506621c244e28339034a001c74c8e89236102de26e819b0a0a0d4400a8323016d03d67f685a9040502de00380b70336056c07a84dd0c4a00bc2828331138a0ce411680f5016e066c0c0820f005e001c02984dd0336141419c815b041205941404209805e001c029903d016e13740cd8505066227143128177029206c2101d1511ea506960d287450459066e003815b016e005426e846108e6059c28080f500ba0dec017830504de00844e2819b11e907ce11882b705660e5a07ac00701ea056a0cdc5e31dde0e2c1f0416395ca351c85a8d0e82b702dc00a800709ba46bc2838fcd2182426c19c835903362714007861d2042057c0ad82d1044a094c6d190e702c614ac908807b218a43ea0b1d02503e5057e0d2816305b644020adc007002a02dc2838fcd0336376c26e909b138a1874810800f06b20ce42238705007202cc0ad808d0426057a100c259011a057e3a2824e816f001c05b91c1016e001c04182031c42057c0d7820084070d5413783d30605080601c801503fb05c40b481fc83bb37dc1918dd91b3e46c20b4c5550ab234f20afc0b706aa0054003803909ba1434230847302d2020a05bc007016e0d640e28fcc816f137405b815f06a214120afc1dd007200540d7817102be15540feccc1156e285465941fb95a203f468541dd816e141a0d3c1dd18c102de0038461002a13740d380b70a02020c02e837b0e2a011a05bc1a70d5e001c239847508c2111c00a803909ba02dc041837b005e10d40b8871502ae0b646dc81a5220907ce6d181f283bb077462741f389ba0cc40f841dd836e2a920dfc8f503f60dec0ed41a7802a001c23a8323002a066c00380391afa3f3423a81af02da05c40af81e305a60102073c38901cd066e26e833111e905c66a18d590aae31720b4c26f140618520afcae51a8e353c68790c319f105761398cf8829f076401b403b93be289c51e803b147d02de05b80b281cf03241dd40b79bee17240ad40b398c62b1c6338cef007700948174015800e005401d858306e6123c45b85d909ba21144e28469088a02cc27a86230d0a133477d85951e6a21ec2be40b386e613742478845116e27142348e11088a3f2c10487710c9245040a781a70d0a0ebc45f403b802a13740038469203a0c6c28283550076081c8ce89e10166291a01dc01509ba001c234850506720dcc24788b7108a2714222803b09ea188c3138685099a3bec7f68f3506320eac72b85c28077005426e800708d2141419c8eab06e6123c45b8845138a111405b861d007607c48778da91cad00ee24783730076068418c8da902be13342e285c1047a0ebc2be40b786e6123c422862d0aee159c05b8373091e211401d81a10632309c6d4822702be19ea00ac01501ce38c412a40e78b06039a07ac1c50105039e718800706e600d401e801506aa13742228ed911ae0f4c1e890210302143430a80e702be013c10e40e787a600d401e83d12042039c10a83a10b51039e1e98035007a0f448108df70b9e41dc0bb8225044606c206ec709033d03067568868815b0e1c02cc38310e5005e131862b0859005600a800723520d6402d81c520363f341b98035007a3c6c1208059204205a400b8387009a37e2052c2230b9902264a9894904ee253a02cc373006a00f48cc802103ba3c6a00fc373006a00f40298df902c6032488040158112001c00a83730426137438482d0802b02241628373006a00f4003801508e611d4223844509ba1c2474488ff01d60b5c1688109010608841128e6704be064404580591dde039c0cc816709fa19641c7819b0c46007c085815d03fa31ca044c015000e00d405284dd06e605a40c881f3011213f40568e051c5e0902056c007002a00d405284dd06e600f41008169032207cc04485fb2042023471780208113084c0b8820106e600f426e8fcd21820ce4127808d0112408406e85e91b5218a41cc4017806a11cc23a808d015a0e0c85e828b0626005c0278172814b001c0609025014a03ac1b98035007a00542398475088a13740848083032201641268211036213f41c790bd1baa06fc07a815b003d03060528035000e00540b38216814b00540038475014a409447080c10406081c133c29118c503060608373006a00f426e8293047902961b98035007a001c239847502ce140447f804d010640ac804805d049a0294134420f8cc2083c32d405986e600d401e805f2332016212bc5cd0cb5016602f8058845322e470c852c843b36a46fc401f98c609cc00f409389ba271430085fb1dde03d4049421186e6098c87141f39bb641446ef40e789ba10cc1fc862300f608a2072c0e501ce04748808fec82af055c4e68643134d055e320863d1349037e0128e1e81bb0f64890403d8b7242ea00ec3f7043900561b984dd04f200d4003801d06e6) (ReplayFast.packedGroup 6 0x18748a0807f025e039470480f501d60e3c022868f04e9011676e86f300ce2b8c7578ae080870b5c020c0110076005401c80b709ba0dec4e28087000e11742348041016618042fd857d005e06a421980c51786450447e807f009a3d64021850300b209ba021c0110076005401c80b709ba0dec4e28087000e407402085eb08d202cc0d3845d00ba04ac01781a9018a2f0c8a0804300fe3d6430085fb0afa3f0c77b804507190316008803b002a00e405b84dd06f627140438007035202cc2198625116e3e5c32f85c5097a3fbc067818c81670104008803b002a00e405b84dd06f6271404380070342017480e8469035210d40b28f9703b2069c1ca89550a060a7c12081771d1a06c2020c0070022117401d837b09ba005401c80b700ba271404381a1203a11a47558505066a0104312802f0352083c21985c50b821974607823d0c3a15f40488013019e46c425e852b00f6431413f4041800e00ec00880b31d5606bc22e837b09ba005401c80b700ba2714043812b203a00bc21a8395037a18b42bb85671baa01041d989991336055c2e58265077e21ba059c00700223aac0d7845d00760dec26e8015007202dc02e89c5010e04ac80e80b303c60102059c03b06f6004445b84bd09ba001c755845d002a00e405b805d138a021c095901d035e0104218916a810f021c18a40a587b20b82044c5b90305005e1eb801680af015c35b405180be049200dc239003501161c78e231549010e6858ad119de34340fd82bb00cd01066a68aeb216a345201dc00700224074041401b846a076c0e7401781220eb2008c039002a02dc00380170036181401d80c5000e00ec76784dd003611d4317838f0072005405b80170c0a1c1400886490bd603741a08377008601040ae4043800e053c01d40418ade054c04f8045002500ee021803b00720054191801b016e005c00886490ade17ec30285eb000e13740e181f311ea0d0419580411a7a343c6a38d4f07260462021c01b0072005405b80170022192400384dd06f6189447a85270886228c168403b8086001a008c039002a02dc00b801b0c0a001c02880c5000e014401c8015016e006c26e837b138a005c008803b0c4a017408d81a7011218141918163034a2582044c03b0072005405b80170036180443b403b802200e400a80b7002e006c30280070076014406280070036137401c8015016e005c08d81a70bf618043028163126e110c0b7817480a3001c008804389ba046c041403b802200e400a80b7002e006c00384dd0b66191401d8007002200e400a80b7002e006c3228601208a17340bb82250446110c20b403b86f6189445c8527006e127a008c039002a02dc00b801b0bf6001c01d805b002201440218137043501460448a40802300ec04080070076016c00a801b007202dc00b84750bf6004402883230081022650b85571479014601c8015016e005c00d860509ba13f427f8d3d198e2dbc6a38cf905920e9c0f681e9121d00460038475002a0c8c00a801b007202dc00b80070bf616cc810805b09fe180405285b3040205cc2e680111ccd00ee26e8015003600e405b8017000e17ec01d808300ba0dec31289c502bd00ee00a800708ea0c8c01c8015016e005c2f5801b0c0a001c23a84dd0386111c05980510bf600ec1228040807700e400a80b7002e17ac00d8605000e11d426e81c3088e02cc02885fb0076408427f864511ea0d0404482311b46069c48884ab12bd022627f80b704021bf404440519a9e343c5728d470792009407e8e2a808323c4020892d20420234028401b85ae045c0b4835906ee016c01c8015016e005c09a82551d1a001c0ad81c51c0205e400d889f02f505a608b8039002a02dc00b800702d20d44317816b00ba0a3412a8e8c82d705a400381170c5e41dc01c8015016e005c0b5825507ea202c645416b800e05a408b83770072005405b801709ba09ec2ba85d90e2a067a0b4c11700720054003816904aa05c482783231006190c4114169822e056c01c8015016e005c003808300ba05ac642818102d6013c0b4418186ee24dc0a98443053e05d20b5cdf71be616540bd860b0a060a320b4c16b1b5a15a42ba860a822f001c08b84dd02b6046a0a7c04f1d9d045e01c8015016e005c08b8df309ba053c041805d06f60a1c64581651351053e21a8083022e00e400a80b7002e322c0b28039002a02dc00b8df3009e26d44ca8639137104460f38111124d045e0ad8039002a02dc00b800709ba045c1bd89c502ca22e47cb8527029e127a0b2cfcb05860b04507411789ba001c0ad811b022e056c01c8015016e005c0038c8b0c5e41dc2cf8e210c1610c42ec89a882bb351c69e81191a9d046e1ac91bc822f056c00a80070072045c0d781fc822f137475d85091dee046c19c8117054207c20adc4dd0072005405b801709fa001c230847302b60b8c02e81648113069c044815c82bf057c810415b8072005405b8017000e11cc27f84dd02b613f40b481811f76020a0c0c60b086a17644d4817082d313741bd826f03de23d20adce0f1b4a08941118fcb037d04de0469020816f081c51d4017802a001c26e80b706ee005c09b8623138a1c2447a88b90a4e127c0cf832b006d04de16b8017816e0ddc00a800709ba005c311865d0cb623d445c8527085e41147fa8505093e0ce42b4813710ea)))) (q (q (ReplayFast.packedGroup 6 0xdc45b9411b993a044e0038c9e813f057c4f4409b8b72046a04bc5410001004e009809b012e027c08940138026093c0c4416387b60ddc117415f81d603c438d8a8882bb001c082415b801a32220a9c0071679054658d80071631053e5b9800716e104e60038c7c825704042b9406b928201ac45641218c620002081c02f024645fc0c88151118503ce1b8831f205600d41f940e781f6045448191f680370d7c00d40db836e39b2059c021015b15e40a640699e262374055405583aa327a01dc5450aae2e22015c0cd022d00a629f8a3880370d8c8b6400b80d21a9c0fc4001805a000462c400980b6039a002c0b3005a00040028cd515820034664835f1ebe079465e807123aa2efc1ea8e4b071e040c07f4005800200b45608cdd19aa10cc0028ac1001a332418e8a9122b9001666a81e5211a32f2000c001010202b2000c001005a02cc00280091ebe0492004cb47125e3d7c6604005805a048400680050076330a002c02d024204940028549169a1cfc29b8b50800b0484059802d0a6e31740568001024a001439f8a21143e0024625400586a641c46e085a3063a016c01a8f7d0866160c06e801b1cdd0006015802d000202cc0568c5101e600a2000c0b3005a02b40158c510052019401d8b2f05ba0d7c2a4817f000a1cfc4a290ed0dca000429b902f178213ac85c4005822a2ef46f490ed079a1b9c37280050a6e002c194870b01b603bc294403b8a9214dc02a4029824a32d4667806500520f340bf8bb6805702cc016802b18a200ec079c537197e1cfc2a48cba807747fc29b854913a61cfc079402b8056019401d8cb480570f24014800d196647fc5a2402999823e045a3400986da0f2435480290de213640044029822a0f2435480fb0de21bec33b868100121a54794802900f2104426d814100563f54156821e815b00b4090812b0106049418e80ad026f152462b412b8456020a092c00d189d04860168c50823716dc18b40b5868210f473240579c42397c1cf8103011602d202accdb0e7e337a016c055005a015c63d4119a1f633b202bc55100aa31cc016c06500ae2cf402b8065005a02cc1518c6b022a10340bf8bae80af1544059802d00ae01941518c6302fe04842068ba8822f06a444040ff9c52106c8848132805b01540168c7b005a327405980ff005a0e4c1f2888a81ff00b464940fd81021cfc5b3402d8aa200b202bc065166d00b602a8c73191a00b403280b3166e0f242a58c910e7e325416e805723ed031618f899320563d84142402d80ca02cc0628b751a7200b460d80fe818b31fc05980651efe2cda02ac0c501fa0154082c00d190d031607e80b300aa04140628f5f0e7e0d4c838838f01020d7c2a28d8b171a0f9485640c580b60d4c838831d05f600d4443809d0856059c0b6809921ad027601a809d01460312089c42b1f324272082c10500aa03f40598aaf0e7e39c41af85451402311a082c05522ae03f62a8805481cf040477783e881bb00d41c283810c76008202ac0551925006e00d857d06e63a7c30e824101ba1972067c56b237d015602a854b1921015602a873f2269015619080550166020407380cf1efe31fa067cacd07c610cc29780cf1365039e75c8c8c819f0ea45b54055954e039c059832108de06a48898e71230a0154041802f00a6033c08b4055837614e46b38055206d039e29c80e70e7e3252073caa7010602cc07380fd0642012c2eb81050226045e19084d31fce133c17e84d5066e12442cc82652296172a089c32101ce02cc02580fd005e04141bd85d709a6116c72c8f4f141e044c19b84e50675044e29582631bdd041602e8237017211047b084ce81cf02cc04183210bae03f40738a070695039e1bd8321005e014c21980e70a5e21c42d98ac9097e3f9c19b81130a5601ec82f40e7864200bc02981a300ba0bf426284410042039c43940fd8a7230e478c8eb900ab19c46e6866b00aa35041448d6681eb08dc0a640b381663152072cf6104d1034e08690e4818b086c86b40b38166328a05bc1bb032a1a62059c551191d02b6738817c80af19fc02b4093988203e454e4059800e32a2020c04100b1021e0828f1d00f901660038c950a863142022d0bf148901062ac804080873f7c64f40418a82007201dc00d196500760038c5a802b005400e8c90807310c44d4401d8a76155466b40158ab204f42a08ce880230cc419f400789ba001c00a80110072117405b803b00ba0dec020801d0c46011430082af0536195402280070022117401d805d09ba005401c80b70082007430082af0a060cd402186fd203a069c31189ff06f62714043807b053606a4862865111fa024c0268a7d113604e443c404580720054008800708d202dc01d8041003a40741bd8623116e13744ff8043138a021c0d08ff5008a3a2412589bf00f610b47128198808b188c0d0837b12b2196c11e84bf097a23647f7401d8082004401d8015007202dc26e837b138a021c003901d05ae0e5421c801d021229f446a401d82460072021c37b03b20b1a020c0110076005401c80b709ba0dec4e2800708ba11a402087090086011430085fb0caa194c2be82d11d12096c129817b0a0602b413740458022001c00a8039016e00ec80e84690086069c26e837b00821c2416289c5010e068402e8ff505a2092c1958e9904be3cd421980d31bb6) (q (ReplayFast.packedGroup 6 0x22202ac11102ad004602080110046001c006805508d206a47518f1d038a05ec7dd80bd0142045c6a58f9b17b9015602080110046001c02a8f1d038a3eec03a8f9b041501d602081130045015602a80410046001c2ab8b0680ab010400883630046001c02a81c5128a1b9c3728fbb017a0ca433b8cdf1b3a2f0202ac023000e2b0c020c07105ce151402a8a9f0022008c0208469035207140bd8f1d00ea008c00881c5001a02f41ad40758142045a02ac023000e01c4008804103be11a402a81d51d463c740e2903301d6460416b839500ea0e540ea800d00e62e9a03ac31f12ed0156008802323822a7a020c07105ce1514020804900aa14f40118011038a336c00180bd1779015629e8545157d0126008802323823a8a020c0090a7a151465d40118092004201cd1ab12090046008810523fe004402a810500ea008c00390931889004602a807501060104008894500f21b92008c039063e015404e810500ea01540518027004600e41b186051d464014011801101890106041803500720c7c04d802300aa01040828075040e001c60f8ac319ca337c62e8027205e111c0ac8ee0810701d402a800d06c6008c0038ae91a96332c6a9811519fa10540438bdc807301d402a8023020a0d8c038800706fa1b9c37286cd0cee020c2ab8d91022a00e47fb4083983e07fc674405580aa04141b1910b06c601d41f180b50106008c0038f9b01e62e7a05ac00d0046001c61880270171020e1b1807507c602d42ab83fe80ab102403a83630046001c0698083016a2bec4a28055054e0e92041c371006a00f4011820706aa0f3c04140d380ea0034011800715d2352c66583590ab2034c6af41058046001c0048c7d00eb04642a2801305ba041403a909318310416082854518a5046602484090a8a04141b180130232009c2f34119820a15141b18c17151e0df44488cf5084d041608c81050a8a0d8c0b48c548233008c2a2854118ba1814082853d002607440928c57018a004422382f718a9004e2a28012820b008c1aa85410a8a3a8c62e80d3885e181474e40798cee0d8c01180071b06045402a80788173003401180071fb6352a05ac023000e002466f8c1f221632fa051c3630046001c54e8c45022a30a420a8087173d027621b82ca8107020c7514089801204e4011408380b605aa011c0890106008c0448065167a027487480a3005a02d40118c6b040e039405189450dda1a5406980b881cb00d41b8803d00b604047db808b07b6106c08f81188173008c5d7409d813a008c00483fa813b028c01680b5013a008c635802301462514376869501a6151439f80f317f5027605c80a30046449c2ab809d1b0902e61518088816b008c08240a38046316204ec08900463e6c8458891004e042c08a837f15350226004802318f5020e03082a2809301c4173403ba2922caa011c0a30aa202240924013989a00260048007002600b4006809d0012001c664873f19ce004c00480070aa60002009c02301720c7401a8207001237e41d8809b007e04dc004809d0026054a011c03b0046020c02480f90172002439f8035063a003405a809d000e302c78c81b30ce619c472e869118d60b2474d810b032609c46f0403b8aae008e041804901f202e4004873f040e00d418e8df90762026c01f800d016a437411e803b07c602740038c1d19ce008c7b683271c5603442a985eb21ae317478a820e810702741038009000e003409a811b005e4374072831d007e37e404d8082826b0034004809d000e02d4072873f01020b7c5824049840e002402480b9063a00d401f8df901360ec409a8137a1ba434a09ac09d002600240038f5f16f502e60068009013a02e2024c09d0012001c09a873f009236142ab8cdc826b003405a809d040e00240038cc9148635241b385571aa9046e04e8013040e0024003851114e2007c0a740e581022b9a05ac09d0026002428880b5029d03761b98e65006a0c746fc805d01c902762a8809d0012022639f813680770c747e8803a81070ec486940138026081c03880b50012020c00fc3731cca125401a831d1bf21cfc02d835313e62b3404480dd033a378c81c801e8173001c6434013802605740044013801202741b98e65092a01c405a8035063a37e410380131d4502760068551189d004e02d835313e62b34044819d013a36a46f18013015102d600483731cca125439f831d000e063c1a98082812f3fbc22080b88077099486b40098012056c00682e9007600267af800880930d3c6e091b5016a273a004c00d00123224006800905d200ee2a285371992151429e804880130024051811b0a8a314c004c135063a025c78b90e1063a0d4417d847108be47641c78f17026a081c01a809b010605d401d80f1001100ee01d888b19c900ee00d803b0aae42b46c8400981f600245e541759e2e05c62a2853d18ad025e0518cab012e04d6051813502e232aa0b9c3cb021a11448134171814604d42a28c58826b0c7401a837106260eac103809901360d4437f808300ba04d2051c5370aa2316a04cc31d006a0dc4732805b13e62b3467d8053014602647bc842a82af250c0f5895480732cec0ea8ca8800b0014318843100723f2c0ab4151a1e605420b7c007191105b61e7816b82b208620b4c1151bd207dc7ee4159820e05647dd416786c20d7c672416586ee) (ReplayFast.packedGroup 6 0x65401d4003803a00f400680b9000601d200ec03d010601c402f808b003a0ddc1ed8ea302023edc070841b023e00d40198069087239a404f832502c601b403580d120623c4c05491ef1c4a0b5c2408efb0846450402a406b9c1a062c02a40699f6e0ddc3118163066e08a2019c101006a00cc21c806b0236152c0444033820203843118163066e3edc08f83db0202106c7a283770116017c537809f00d206440198e190e623a9201ac08b006a03940c88163066e01a61ed8f61202a061c039401d807a020c03884331d46040404380ef003a0b3403483351c5203fc20d88a91eb238348d29097133626941e0886e80d301c407781010866022c03780bb00d20134165406b80d60c8c37c854f0271021e08080350322021c71480ff083647bc09580f50265021e01a808b07ba01a402680ca807b020c0388ea300b6041c1ab803d014e0ddc1e7819d047e02bc04380d7009202e408680b51a0244ec1ab810700b6115c74f911f0b4202c205ac2cd019a050c34686771f0a153c09b408780e2021a057c3cf03e9007607e892f003900f675183571f76041c02d91a906e600d401e80a7079e067411f845709c63d0488f857d0b3a16840e490f50161029e0168082810f0d5c0b1817e80e7386483080e8803f0d4c00f873f2369018607b832d02aa45f2028c0430073029c7518051001a0184038803880a301cc1c980510106041405c4051814e3a8c2888071010e077c0ac800d0202021c1ac814501f622d42198fb7083a0142053c1350a72020a04fc08b020204ac87d80af21aa08f43a281490501026607c82c9036e40dc33986711cba1a441f34039a38200e2039c0a701e23a8c03a8061060e04ec006814501f60b240ea807301ce0f8c78b851100b2121c05a809902ba027a05ac15d0169041608690df1eca3dd2078c0751d46029c0788e73005103c67518061014e04ec006802906422b341c78425026a0dbc26c80f1017100a62888028814f057c7518117022204140988f170136312c07d815d013a0f2c08689f906de1444038815b08a202648ec877308760504219812d18ba0b14155832f0bf6029c0dc890c82bb1444038810103be05640ae88b5013210ca0afcea3022e057c088c06100e204440da803882bf04640af8e7302c9057e08c84d906de057c0b2c5330135057e1908acd071e03c4212809c827701c401c40f181e2043425690de82430dec14d40bb820202ea072d1a901c903be003812080d7367c035401fa352007a02bc05f00ad02ee02f80ba80fb08140d840378ae200da035cdf720ee02c201cc00b00fa020c0a281590a22077c09d82c9017204340778039117601aa0aec083090e01e20adc53f004640ec04e40098012099a09dc00902750566004885882af00242f64153801235e20a8c0091ae9053e0048a4e828b0024631413d80122bca09cc0091ae504de0048d3e826b00246494125801235b208dc0091af504660048cd4822f002465a41138012335a088c009199d04160048a18820700246b040fd801235c2079c0091a39034e0048d6e818b002466840bd8012281a05cc009175102d60048be0814700245ef409f80122f6204ec009176d026e0048cd2812700246b54089801235da041c00918a101e60048c7e80eb002463940638012323a02cc009192101260048c96808b002459b404380123252020c0091a8100ee0048c2e8057002469e4027801234e2011c009198100760048d4280370024602401380122a5a008c00915e100360048c8c80172a9c004c0090136009483a8023000e002c0098c9e8013002c00980430046001c004800d00c6004418f808120122bec1c9801b086625bc58082f11fb6222c6f18027022e024a00dc023000e004c02180090022020402c800d00c6002c57d839302be027c72d80270d2a020c08b8103019a2a241a28ace8023003400480130046001c04440098016004c02180110046001c274800916ce01245be8393001a053c5ac80fb059227a472d80270d2a00ec01581448017008c005801b003a001c009820d01364564652400b808601e418f80751d22124c246900906ea006c04d80250026008c003801d001a0114017805d040e0f3c1d58249008239647938f4b01d6378428782e5041a074c338800b0d22064a020c023040e01d41ba8013000e006c006804500860c7c748848d00ba40241d5824900c2010203cc00d002601e204dc0090046001c0098c7c80eb0b9c00dc0130046001c03a801a8113020457440638026010c0088023000e002456e80fd1a25006e00980110046001c53980130046001c0088b59003a13a4031801b17060df43768695010e0542031c02300260044003800d00b627bc1aa820702ca05b200ec0230026007202cc0130046001c03180488027151400940418112010c0d480230b8223f2009c01300b20d84020408980460d540218207038e116202cc0590102074202cc545009300445974043808605c402c8022808705c402480430112008c003855720fa337a044c049008602242ab8023000e059c020408980460124021877b0279020e011800701022a7203cc16f004501260b88023000e012403ac0811561018e0408ac2809305c40088023000e2cfa021c17101110106012837d0dce3b740fb8062802300440208023000e01d402489450dce3b7402140758082))) (q (q (ReplayFast.packedGroup 6 0x74022802900120c8418e8015083e10843118081000600a400381cb12ae25a44b283bf077a21a46cf896c802b000c0148007008a10cc1dc80810396255c03c8f5b00c500260018045003a00a400380810396255c004801d0866256a004c003008a001400e80290b6a464c03d82f9066e0cd4003808103960bf4161802f0246108431386231b5e006400a80531b7203540038045005e017480a843d088611ec2d28095001100560c29014800b000c00e802900220074022802f00ba001c1bd8d5d03ae001417f82fd066a0c8418e80131e620052009c913016639ea002c0450102001c0e58957005e35740eb801d00ba1104010800506420c7402682f51226001c00a804506f60174798834711ea070c1308d7d01810016022802f00ba00840098d5d0102474c1bd8007002200748c982f900a60cd400b86c909a63d3c12e826512263cc40024017866e0cd4022802f1aba0dec04091d3000e27147a7825d04ca001400b8f30802701140178d5d03ae0dec8e980070022464c02782f905fa0cdc7ec80130356096c00d8015802a000200dc2f9066a0114017837b1aba007479882f905fa004400e8017800e033c19b8045005e0a5c291843d02423d5c10784388027271411e401180060074022919300ba089c11b823b002e00a41bd8023024e00440d6804f014a0bf414a8f30802301140118017024e08dc02e801108820782008c003008a005c00e8029003e0c8401890d7004e008c0408007024e072c4ab837b005e017417f83351e62030c06482a1028e004449b801b02710046008813d0896004a00dc059003602dc04140278006011400e80290046049c1bd8017046e089c02e8027003e0c842e685690b2e053417f80c9066a3cc2013cac9009e0bf2011c003008a005c00e8029006208dc11380dd0866009c4398023159239440d64023800600740228433002e00a406e8027006221cc00f8321004500c6026804b003d009e11b805d019202b41d9401f847608dc11982272326017404b82fc802f000c00e802904760074022919306f6007c0938017004e3cc419a83d91e71009e00f80452326049c11d8081002e00cc00e802f00ba030c1d89151004e00ac17f83350062442486282331d4900c619b804506f6189c8ed402b85ea0a3472a4027817e030c11d8233044e0bf410d8fee80474114811401f808a007c19a8023023a00c404790db01c6408c11981611d4a028486b85770551008e00f8353003a0424884401f849600cc83882ff008a464c3178477003a10cc11385cd00460d1c013837b0cc2464c11d8f3b068e0bfc017805d003e0e2c1279022804f01141bd805d004d008e022837b047608cc113802f00ba086474f8091071a031c6ae8247000218c416c89a8803b00741138f9d008a00bc02e8197204500761a790711f3a01148c9802f005608d4011801d007218c400086051e5500e61a782f9064222bc022801d20e200bc7ce802b00460ee41284023846201741bc90dd079e42840948fd3085a10fc4898e7b004215dc220862f09cd0076015834f20e2011401d8055085e0ee4000801d058a0d3c11a91931f3a117c238861504460be419085cd1df200e200ec223069e0be41908f9d00aa10bc01d8045005e015c8e9800108e217348c9845f046218bc0d6860520e2368c00e82b3010201fc0e3909a803b10bc02d847d003a008a02bc055085e00ec1a782f906423e7411182b505860004302847104ad0156024803b869e0be4190801480570d3c17c8321005600563188014805701140178049005600ec02b812e80770d3c17c832120e23e748c9805d06f20f3c21788c500763f4c1fe8e69087e180c23d857d011a00bc02e80418042093c0a4807c805701241a790711f3a011402e802b06f20f3c35f842f118a00ec8bb8fd280570154000834f20e2008c17c83210056001c29f804080ab0d3c83883b9009201540a28045005e0b2406280d900ae027202ac34f05f20c848388f9d008a464c02a8001000e181422f847111be016c32b82d104b6016403083a900be0312030c931095212ac499405b828a22cc30a840500c20ea44ce805b0c962b244d189250a2e12ac0a8405b9342196c15e898b00b60a0c050898280c30314049805f8a7e034a02dc99f10da0f0c4cb405580aa3a244b882d080ab26644cd83bd077e2694825886e802b005400380510272153c04d40518aaa151c08c404580060112023c003000e00a201ec0f701bd00ee2bb83d9007610a4211403b87b2178410c40399ece18840e04035836e020a016c10f0a1e19ac33886810d22103c09f87228053011400680290102002a014c14501ee00d403281450052044c08c811704d6019c19686710a66111c6e6809b22fa0e3c728402981b601940a280670ce21a446e69027021600e4014815300c20c8479e402980ca00e4017802d1186074c04c8321005100e690680f2806b020c01a80751e2e010c29f8058806b1c940a2403386424222013c8f5001e011a00fc29d0431000e02880070072010c001803d010600cc0a28ea300b6007c013814500b6007c0ab807906d205cc05c40278146009c08684f70cfa1a448724033800600f4041807100be3a8c1a9801f020201bc0a2869f02c60b2421980bb07be24a401980fb11aa23cc76585f310fe04540924033804e24bc081401d8056) (ReplayFast.packedGroup 4 0x440401b400f8012005c002862f008a18c4000802f21ba003c19b84e505fe0c3c0228009000a00748c9804d1c16023405e802a802f0014317801700a2000200bc045003a10e40048005232600bc02e90dd069a005c19b84e505fe3ce40468040802f011400e800f087200241a680052326004401790dd220218bc02e80170032052c87c4019808a01748c980050012003c00b82ff066a007421c834d002200bc86e910100260dec00c856b1cf63cc400d826d00f614aa00dc2151fd90066019862f0b8e24dc13681cd1ded005e23b846305ea0b8a00ac63103860002007c2f9066e0bf40098045001200140198011005e0054231837b232601744e291db001e44044968da705423574046912b0c4e3952009c045001200140089193005e41c418e90bf007e0cdc10890d28013000c00e8028800b000c00982f9066e011400e802906f600247718004802b3f442cb887500a5004e00e80050022011418e801302460052009c003008a00741908011000a00a4003808112ae072c18e807b009a004c11280150032030420c80168033173c2e6859705fe0cdc4ff401380060134022801d0642004401480070102255c0e5831d005e01740098017208a466a00bc01710ce25ac1e18962802f005c43283c112cd005e1df83bd10d5002600180050022)) (q (ReplayFast.packedGroup 3 0x11c0324003800a011400380030052051400880eb0106003c002804500ea010c00580650a1e19c43488077017243cc03188c50a860122008c00500ea000c014804500ca004c0468085002200bc02e8243001e0d5402e80bd001602e40128d0500c60de41e782191e4e3c32009c0030022020c007804501560334014801300ca010c00580b9201603b433886911f520124462806306d600b2009c00500e900460018045000a00a403b8010800f001c008c06500e9003e04080448013000c0144005808a0204002803300b2004c022800906f60014019862f0022464c01780170c62000486e8623001e271400a91db1172) (ReplayFast.packedGroup 2 0x1450002000c1cf8075001e0e3c003803d001500060228003000a0e8c1cd80810016011c041800700120034001838f206e19c46e682eb000245f4022837b005e01741218003071e053c08d8cb11d3e27fc1e381d304320bcc04c4007806a002a002c04500ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26255 : (runProg 6 (evenMask 217) (s26255,get4 s26255 0) p26255).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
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
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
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
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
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
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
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
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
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
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h36 h38 h44 h48 h56 h68 h72 h74 h80 h85 h88 h94 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have u4 := (R u68 Z141 68)
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s26255 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4512,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6414 u21 21) u85 85),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2378,(R (R Z7491 u21 21) u85 85),Z2378,Z2378⟩,Z3195⟩,⟨⟨(R u72 (R u68 Z380 68) 72),Z5067,(R u72 (R u68 Z380 68) 72),(R u72 (R u68 Z380 68) 72)⟩,⟨Z1506,(R Z6924 u104 104),Z1506,Z1506⟩,⟨Z2592,(R (R Z7599 u21 21) u85 85),Z2592,Z2592⟩,Z3403⟩,⟨⟨(R u74 Z702 74),Z5191,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1765,Z7029,Z1765,Z1765⟩,⟨Z2798,(R Z7720 u94 94),Z2798,Z2798⟩,Z3753⟩,⟨⟨(R u27 Z954 27),Z5596,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u121 Z2093 121),Z7164,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2947 57),Z7834,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4160⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4572 u36 36),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u91 Z1378 91),(R Z6487 u88 88),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2427,(R Z7512 u94 94),Z2427,Z2427⟩,Z3241⟩,⟨⟨(R u74 Z497 74),(R Z5095 u48 48),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1526,(R (R (R Z6960 u21 21) u85 85) u94 94),Z1526,Z1526⟩,⟨Z2646,(R (R Z7623 u21 21) u85 85),Z2646,Z2646⟩,Z3510⟩,⟨⟨Z764,Z5360,Z764,Z764⟩,⟨(R u68 Z1860 68),Z7086,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2847,(R Z7747 u104 104),Z2847,Z2847⟩,Z3829⟩,⟨⟨Z1019,Z5730,Z1019,Z1019⟩,⟨(R u74 Z2162 74),(R (R (R Z7320 u21 21) u85 85) u88 88),(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u121 Z2979 121),Z4272⟩⟩,⟨⟨⟨(R u72 (R u68 Z172 68) 72),(R Z4652 u48 48),(R u72 (R u68 Z172 68) 72),(R u72 (R u68 Z172 68) 72)⟩,⟨(R u27 Z1395 27),Z6588,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u121 Z2523 121),Z7555,(R u121 Z2523 121),(R u121 Z2523 121)⟩,(R u56 Z3279 56)⟩,⟨⟨(R u91 Z550 91),Z5115,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1597 91),(R Z6979 u88 88),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2683,(R (R Z7652 u88 88) u104 104),Z2683,Z2683⟩,Z3614⟩,⟨⟨(R (R u16 (R Z801 u8 8) 16) u48 48),Z5420,(R (R u16 (R Z801 u8 8) 16) u48 48),(R (R u16 (R Z801 u8 8) 16) u48 48)⟩,⟨(R u101 Z1897 101),(R (R Z7106 u21 21) u85 85),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u56 Z2867 56),(R Z7774 u104 104),(R u56 Z2867 56),(R u56 Z2867 56)⟩,Z3876⟩,⟨⟨Z1114,(R Z5789 u48 48),Z1114,Z1114⟩,⟨(R u44 Z2233 44),(R Z7341 u88 88),(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3089,Z4336⟩⟩,⟨⟨⟨Z247,Z4906,Z247,Z247⟩,⟨(R u91 Z1428 91),Z6887,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2574,(R (R (R Z7579 u21 21) u85 85) u94 94),Z2574,Z2574⟩,(R Z3316 u120 120)⟩,⟨⟨Z665,(R Z5155 u36 36),Z665,Z665⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7003,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u101 Z2734 101),(R Z7678 u88 88),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3663⟩,⟨⟨Z911,(R Z5470 u36 36),Z911,Z911⟩,⟨(R u37 Z1961 37),Z7132,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2916 57),(R Z7803 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z4092⟩,⟨⟨(R (R Z1198 u85 85) u88 88),(R Z6070 u104 104),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2325,(R Z7372 u104 104),Z2325,Z2325⟩,(R u121 Z3142 121),(R Z4432 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4524,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1307,(R (R Z6430 u21 21) u85 85),Z1307,Z1307⟩,⟨Z2382,(R (R Z7496 u21 21) u85 85),Z2382,Z2382⟩,(R Z3206 u94 94)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z5081 u48 48),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1510,Z6930,Z1510,Z1510⟩,⟨Z2616,(R (R Z7603 u21 21) u85 85),Z2616,Z2616⟩,Z3452⟩,⟨⟨(R (R Z721 u80 80) u94 94),(R Z5215 u48 48),(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨(R Z1789 u36 36),Z7034,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2802 u120 120),(R Z7733 u104 104),(R Z2802 u120 120),(R Z2802 u120 120)⟩,Z3775⟩,⟨⟨(R u91 Z977 91),(R Z5636 u48 48),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u121 Z2106 121),Z7168,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2951 57),Z7839,(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4184⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4588 u36 36),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z1382 91),(R Z6538 u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2432,(R Z7520 u94 94),Z2432,Z2432⟩,Z3252⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z5101,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u27 Z1565 27),(R (R Z6965 u21 21) u85 85),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u56 Z2652 56),(R (R Z7628 u21 21) u85 85),(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3550⟩,⟨⟨Z770,Z5370,Z770,Z770⟩,⟨(R u37 Z1880 37),Z7092,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2854 u120 120),Z7759,(R Z2854 u120 120),(R Z2854 u120 120)⟩,Z3854⟩,⟨⟨(R u68 Z1031 68),(R Z5737 u48 48),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u44 Z2175 44),(R (R (R Z7324 u21 21) u85 85) u104 104),(R u44 Z2175 44),(R u44 Z2175 44)⟩,Z2998,(R Z4288 u48 48)⟩⟩,⟨⟨⟨(R u68 Z176 68),(R Z4668 u48 48),(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R u27 Z1399 27),(R Z6614 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2553,Z7566,Z2553,Z2553⟩,Z3294⟩,⟨⟨(R u91 Z558 91),(R Z5131 u48 48),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u16 Z1620 16),(R Z6986 u94 94),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2693,(R Z7657 u88 88),Z2693,Z2693⟩,Z3620⟩,⟨⟨(R u65 Z859 65),(R Z5433 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1902 101),(R Z7112 u88 88),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u56 Z2871 56),Z7784,(R u56 Z2871 56),(R u56 Z2871 56)⟩,Z3882⟩,⟨⟨(R (R (R Z1143 u85 85) u88 88) u94 94),Z5829,(R (R (R Z1143 u85 85) u88 88) u94 94),(R (R (R Z1143 u85 85) u88 88) u94 94)⟩,⟨(R u37 Z2278 37),(R Z7350 u94 94),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3100,Z4362⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z4959 u48 48),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1447,Z6892,Z1447,Z1447⟩,⟨Z2580,(R (R (R Z7584 u21 21) u85 85) u94 94),Z2580,Z2580⟩,Z3341⟩,⟨⟨Z670,Z5162,Z670,Z670⟩,⟨Z1712,Z7007,Z1712,Z1712⟩,⟨Z2753,(R Z7683 u88 88),Z2753,Z2753⟩,Z3691⟩,⟨⟨Z918,(R Z5481 u48 48),Z918,Z918⟩,⟨(R u37 Z1971 37),Z7136,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2932 121),(R Z7807 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4112⟩,⟨⟨(R u56 Z1205 56),(R (R Z6118 u21 21) u85 85),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R (R Z2351 u38 38) u48 48),Z7384,(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,Z3155,Z4452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4536,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1331 u10 10),(R Z6454 u88 88),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R Z2406 u48 48),(R Z7502 u88 88),(R Z2406 u48 48),(R Z2406 u48 48)⟩,(R Z3210 u94 94)⟩,⟨⟨(R u65 Z447 65),Z5086,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1514,(R Z6948 u94 94),Z1514,Z1514⟩,⟨Z2627,(R (R (R Z7608 u21 21) u85 85) u104 104),Z2627,Z2627⟩,Z3472⟩,⟨⟨(R u16 Z729 16),(R Z5317 u36 36),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1812,(R Z7057 u94 94),Z1812,Z1812⟩,⟨Z2806,Z7738,Z2806,Z2806⟩,Z3784⟩,⟨⟨Z985,(R Z5691 u48 48),Z985,Z985⟩,⟨(R u44 Z2119 44),(R (R Z7307 u21 21) u85 85),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u57 Z2955 57),Z7844,(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z4204⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4616,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u91 Z1387 91),Z6556,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2482 u104 104) u108 108),Z7537,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3264⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5106,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u91 Z1580 91),(R (R Z6969 u21 21) u85 85),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u56 Z2660 56),(R (R Z7640 u88 88) u94 94),(R u56 Z2660 56),(R u56 Z2660 56)⟩,Z3575⟩,⟨⟨(R Z774 u80 80),Z5392,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u101 Z1889 101),(R (R (R Z7096 u21 21) u85 85) u94 94),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2858,Z7765,Z2858,Z2858⟩,Z3861⟩,⟨⟨Z1106,(R (R Z5754 u36 36) u48 48),Z1106,Z1106⟩,⟨Z2214,(R (R Z7330 u21 21) u85 85),Z2214,Z2214⟩,(R u57 (R u27 Z3015 27) 57),Z4308⟩⟩,⟨⟨⟨(R u68 Z187 68),Z4688,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1420,(R Z6626 u104 104),Z1420,Z1420⟩,⟨Z2562,(R (R (R (R Z7570 u21 21) u85 85) u88 88) u104 104),Z2562,Z2562⟩,Z3302⟩,⟨⟨(R u74 (R u68 Z605 68) 74),(R Z5138 u36 36),(R u74 (R u68 Z605 68) 74),(R u74 (R u68 Z605 68) 74)⟩,⟨(R (R (R Z1653 u80 80) u88 88) u94 94),Z6992,(R (R (R Z1653 u80 80) u88 88) u94 94),(R (R (R Z1653 u80 80) u88 88) u94 94)⟩,⟨Z2697,(R (R Z7662 u88 88) u104 104),Z2697,Z2697⟩,Z3637⟩,⟨⟨Z887,Z5452,Z887,Z887⟩,⟨(R u101 Z1937 101),(R Z7116 u88 88),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u56 Z2875 56),Z7788,(R u56 Z2875 56),(R u56 Z2875 56)⟩,Z3886⟩,⟨⟨(R (R Z1147 u88 88) u94 94),Z5854,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u101 Z2307 101),Z7357,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3105,Z4380⟩⟩,⟨⟨⟨Z300,(R (R Z5014 u36 36) u48 48),Z300,Z300⟩,⟨(R (R Z1495 u85 85) u94 94),Z6898,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2584,(R (R Z7588 u21 21) u85 85),Z2584,Z2584⟩,Z3376⟩,⟨⟨(R u16 Z675 16),(R Z5175 u48 48),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z7012 u104 104),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u56 Z2766 56),(R Z7691 u94 94),(R u56 Z2766 56),(R u56 Z2766 56)⟩,Z3742⟩,⟨⟨Z927,Z5496,Z927,Z927⟩,⟨(R u101 Z1995 101),Z7142,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2936 121),(R Z7811 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z4130⟩,⟨⟨Z1212,(R (R Z6242 u21 21) u85 85),Z1212,Z1212⟩,⟨Z2358,Z7388,Z2358,Z2358⟩,Z3174,Z4472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4556 u36 36),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u27 Z1364 27),(R (R Z6464 u88 88) u104 104),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2415,(R Z7507 u88 88),Z2415,Z2415⟩,Z3234⟩,⟨⟨(R u74 Z489 74),Z5090,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1518,Z6954,Z1518,Z1518⟩,⟨Z2639,(R (R Z7618 u21 21) u85 85),Z2639,Z2639⟩,Z3491⟩,⟨⟨Z739,Z5334,Z739,Z739⟩,⟨Z1817,Z7065,Z1817,Z1817⟩,⟨(R u56 Z2813 56),(R Z7743 u104 104),(R u56 Z2813 56),(R u56 Z2813 56)⟩,Z3816⟩,⟨⟨(R Z1012 u4 4),(R Z5718 u48 48),(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u74 Z2150 74),Z7314,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2975 121),Z7851,(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z4256⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4632,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z1391 91),Z6568,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),(R Z7544 u104 104),(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,Z3271⟩,⟨⟨(R u91 Z541 91),Z5110,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1590 91),(R (R Z6974 u88 88) u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2676,(R Z7647 u88 88),Z2676,Z2676⟩,Z3591⟩,⟨⟨(R u16 Z783 16),Z5405,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u101 Z1893 101),(R (R Z7101 u21 21) u85 85),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u56 Z2863 56),(R Z7770 u104 104),(R u56 Z2863 56),(R u56 Z2863 56)⟩,Z3868⟩,⟨⟨Z1110,(R (R Z5773 u36 36) u48 48),Z1110,Z1110⟩,⟨(R Z2221 u108 108),(R Z7337 u88 88),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 (R u91 Z3041 91) 121),Z4322⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4708,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1424 91),Z6696,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2568,(R (R (R Z7575 u21 21) u85 85) u88 88),Z2568,Z2568⟩,(R Z3311 u120 120)⟩,⟨⟨Z640,(R Z5149 u36 36),Z640,Z640⟩,⟨(R (R Z1657 u80 80) u88 88),Z6997,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u37 Z2703 37),(R Z7673 u88 88),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3644⟩,⟨⟨Z901,Z5463,Z901,Z901⟩,⟨(R u101 Z1941 101),(R Z7126 u94 94),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u56 Z2879 56),Z7793,(R u56 Z2879 56),(R u56 Z2879 56)⟩,Z4072⟩,⟨⟨Z1194,(R (R Z6052 u21 21) u85 85),Z1194,Z1194⟩,⟨(R u101 Z2316 101),(R Z7362 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3132 121),Z4416⟩⟩,⟨⟨⟨(R Z324 u8 8),Z5058,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1502,(R (R Z6919 u21 21) u85 85),Z1502,Z1502⟩,⟨Z2588,(R (R Z7593 u21 21) u85 85),Z2588,Z2588⟩,Z3384⟩,⟨⟨(R u16 Z686 16),Z5181,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R Z1760 u66 66),Z7023,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2784,(R Z7701 u94 94),Z2784,Z2784⟩,Z3747⟩,⟨⟨(R Z934 u66 66),(R Z5535 u48 48),(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u101 Z1999 101),Z7159,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2942 121),(R Z7815 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4148⟩,⟨⟨(R Z1222 u8 8),(R (R (R Z6402 u21 21) u85 85) u88 88),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2369,Z7393,Z2369,Z2369⟩,Z3181,Z4496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4514 u36 36),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6416 u21 21) u85 85),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2379,(R (R Z7492 u21 21) u85 85),Z2379,Z2379⟩,Z3196⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),Z5073,(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨Z1507,Z6926,Z1507,Z1507⟩,⟨Z2593,(R (R Z7600 u21 21) u85 85),Z2593,Z2593⟩,Z3441⟩,⟨⟨(R u74 Z704 74),Z5192,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R Z1786 u36 36),Z7030,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2799,(R Z7721 u94 94),Z2799,Z2799⟩,Z3756⟩,⟨⟨(R u91 Z967 91),Z5600,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u121 Z2096 121),Z7165,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2948 57),Z7835,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4164 u48 48)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4578 u36 36),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z1379 91),(R Z6488 u88 88),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2429,(R Z7513 u94 94),Z2429,Z2429⟩,Z3245⟩,⟨⟨(R u74 Z498 74),Z5096,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1553,(R (R Z6961 u21 21) u85 85),Z1553,Z1553⟩,⟨Z2647,(R (R Z7624 u21 21) u85 85),Z2647,Z2647⟩,Z3512⟩,⟨⟨Z765,Z5364,Z765,Z765⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z7087 u104 104),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2850,Z7754,Z2850,Z2850⟩,Z3830⟩,⟨⟨(R u68 Z1025 68),Z5731,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u74 Z2163 74),(R (R (R Z7321 u21 21) u85 85) u94 94),(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R u121 Z2980 121),(R Z4276 u36 36)⟩⟩,⟨⟨⟨(R u72 (R u68 Z173 68) 72),(R Z4656 u48 48),(R u72 (R u68 Z173 68) 72),(R u72 (R u68 Z173 68) 72)⟩,⟨(R u27 Z1396 27),Z6592,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u121 Z2529 121),Z7558,(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R u56 Z3282 56)⟩,⟨⟨(R u91 Z554 91),Z5116,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1598 91),(R Z6980 u88 88),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2687,(R Z7654 u88 88),Z2687,Z2687⟩,Z3615⟩,⟨⟨(R (R u16 (R Z802 u8 8) 16) u48 48),(R Z5424 u48 48),(R (R u16 (R Z802 u8 8) 16) u48 48),(R (R u16 (R Z802 u8 8) 16) u48 48)⟩,⟨(R u101 Z1898 101),(R Z7108 u88 88),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u56 Z2868 56),(R Z7775 u104 104),(R u56 Z2868 56),(R u56 Z2868 56)⟩,Z3879⟩,⟨⟨Z1115,(R Z5796 u48 48),Z1115,Z1115⟩,⟨(R u44 Z2239 44),(R Z7343 u94 94),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3093,Z4348⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R Z4914 u48 48),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z1429 91),(R (R Z6888 u21 21) u85 85),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2577,(R (R (R (R Z7580 u21 21) u85 85) u94 94) u104 104),Z2577,Z2577⟩,Z3317⟩,⟨⟨Z666,(R Z5156 u36 36),Z666,Z666⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7004,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 Z2738 101),(R Z7679 u88 88),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3670⟩,⟨⟨Z913,Z5473,Z913,Z913⟩,⟨(R u37 Z1962 37),Z7133,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2929 57),(R Z7804 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4096 u48 48)⟩,⟨⟨(R Z1199 u88 88),Z6084,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2329,(R Z7373 u104 104),Z2329,Z2329⟩,(R u121 Z3143 121),Z4436⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4526 u48 48),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1318,(R (R Z6441 u21 21) u85 85),Z1318,Z1318⟩,⟨Z2401,(R (R Z7497 u21 21) u85 85),Z2401,Z2401⟩,(R Z3207 u94 94)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z5082,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1511,Z6931,Z1511,Z1511⟩,⟨Z2621,(R (R Z7604 u21 21) u85 85),Z2621,Z2621⟩,Z3465⟩,⟨⟨Z724,(R Z5261 u48 48),Z724,Z724⟩,⟨Z1797,Z7054,Z1797,Z1797⟩,⟨(R Z2803 u120 120),Z7735,(R Z2803 u120 120),(R Z2803 u120 120)⟩,Z3776⟩,⟨⟨(R u91 Z979 91),Z5655,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u121 Z2109 121),Z7169,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2952 57),Z7840,(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4188⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4596 u48 48),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z1383 91),(R Z6540 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2433,(R Z7523 u104 104),Z2433,Z2433⟩,Z3257⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z5103,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u27 Z1566 27),(R (R Z6966 u21 21) u85 85),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u56 Z2654 56),(R (R Z7630 u21 21) u85 85),(R u56 Z2654 56),(R u56 Z2654 56)⟩,Z3564⟩,⟨⟨(R Z771 u80 80),(R Z5376 u36 36),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u37 Z1881 37),Z7093,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2855 u120 120),Z7760,(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3858⟩,⟨⟨(R u68 Z1035 68),Z5750,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z2207,(R (R Z7326 u21 21) u85 85),Z2207,Z2207⟩,(R u57 (R u27 Z3003 27) 57),Z4292⟩⟩,⟨⟨⟨(R u72 (R u68 Z184 68) 72),(R Z4672 u48 48),(R u72 (R u68 Z184 68) 72),(R u72 (R u68 Z184 68) 72)⟩,⟨(R u27 Z1401 27),(R Z6616 u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2554,(R (R (R (R Z7567 u21 21) u85 85) u88 88) u94 94),Z2554,Z2554⟩,Z3296⟩,⟨⟨Z560,Z5132,Z560,Z560⟩,⟨(R u16 Z1622 16),(R Z6988 u94 94),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R Z2694 u120 120),(R Z7658 u88 88),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3632⟩,⟨⟨(R u65 Z866 65),Z5441,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1903 101),(R Z7113 u88 88),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u56 Z2872 56),Z7785,(R u56 Z2872 56),(R u56 Z2872 56)⟩,Z3883⟩,⟨⟨(R (R Z1144 u85 85) u88 88),(R Z5841 u48 48),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u37 Z2285 37),(R Z7351 u94 94),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R Z3101 u108 108),Z4364⟩⟩,⟨⟨⟨(R u72 Z287 72),Z4963,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z1469 u21 21),(R Z6893 u104 104),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2581,(R (R (R Z7585 u21 21) u85 85) u94 94),Z2581,Z2581⟩,Z3372⟩,⟨⟨Z671,Z5163,Z671,Z671⟩,⟨Z1732,Z7008,Z1732,Z1732⟩,⟨(R u56 Z2754 56),(R Z7685 u88 88),(R u56 Z2754 56),(R u56 Z2754 56)⟩,Z3692⟩,⟨⟨Z920,Z5485,Z920,Z920⟩,⟨(R u37 Z1972 37),(R Z7137 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2933 121),(R Z7808 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z4116⟩,⟨⟨Z1206,Z6156,Z1206,Z1206⟩,⟨(R (R Z2353 u38 38) u48 48),Z7385,(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,Z3158,Z4460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4544,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u74 Z1347 74),(R Z6456 u88 88),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2411,(R Z7503 u88 88),Z2411,Z2411⟩,Z3211⟩,⟨⟨(R u65 Z450 65),Z5087,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1515,Z6949,Z1515,Z1515⟩,⟨Z2630,(R (R (R Z7609 u21 21) u85 85) u104 104),Z2630,Z2630⟩,Z3473⟩,⟨⟨(R u16 Z732 16),(R Z5320 u48 48),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1813,Z7058,Z1813,Z1813⟩,⟨(R u56 Z2808 56),Z7739,(R u56 Z2808 56),(R u56 Z2808 56)⟩,Z3786⟩,⟨⟨Z989,Z5696,Z989,Z989⟩,⟨(R u44 Z2128 44),(R Z7308 u88 88),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u57 Z2956 57),Z7845,(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z4212⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4620,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u91 Z1388 91),Z6560,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),(R Z7540 u104 104),(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,Z3265⟩,⟨⟨Z512,Z5107,Z512,Z512⟩,⟨(R u91 Z1584 91),(R (R Z6970 u21 21) u85 85),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2662,(R Z7643 u88 88),Z2662,Z2662⟩,Z3579⟩,⟨⟨(R Z775 u80 80),Z5394,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u101 Z1890 101),(R (R Z7097 u21 21) u85 85),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u56 Z2860 56),Z7766,(R u56 Z2860 56),(R u56 Z2860 56)⟩,Z3862⟩,⟨⟨Z1107,(R (R Z5761 u36 36) u48 48),Z1107,Z1107⟩,⟨(R Z2217 u108 108),(R Z7333 u88 88),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 (R u91 Z3029 91) 121),Z4312⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z4692,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨(R u91 Z1421 91),(R Z6628 u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2563,(R (R (R Z7572 u21 21) u85 85) u88 88),Z2563,Z2563⟩,Z3303⟩,⟨⟨Z618,Z5140,Z618,Z618⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z6993 u104 104),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R Z2698 u120 120),(R (R Z7663 u88 88) u104 104),(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3639⟩,⟨⟨Z894,(R Z5454 u36 36),Z894,Z894⟩,⟨(R u101 Z1938 101),(R Z7118 u94 94),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u56 Z2876 56),Z7789,(R u56 Z2876 56),(R u56 Z2876 56)⟩,Z4052⟩,⟨⟨Z1148,Z5872,Z1148,Z1148⟩,⟨(R u101 Z2310 101),Z7358,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u57 Z3106 57),(R Z4384 u36 36)⟩⟩,⟨⟨⟨(R Z321 u8 8),(R Z5022 u48 48),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1496 u94 94),Z6899,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2585,(R (R (R Z7589 u21 21) u85 85) u104 104),Z2585,Z2585⟩,Z3378⟩,⟨⟨Z679,(R Z5176 u48 48),Z679,Z679⟩,⟨Z1749,(R Z7013 u104 104),Z1749,Z1749⟩,⟨(R u56 Z2768 56),(R Z7693 u94 94),(R u56 Z2768 56),(R u56 Z2768 56)⟩,Z3743⟩,⟨⟨(R Z930 u66 66),Z5518,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u101 Z1996 101),Z7143,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2937 121),(R Z7812 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z4132⟩,⟨⟨(R u56 Z1214 56),(R Z6262 u104 104),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2365,Z7389,Z2365,Z2365⟩,Z3178,(R Z4476 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4560 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z1368 27),(R Z6472 u88 88),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2416,(R Z7508 u88 88),Z2416,Z2416⟩,Z3236⟩,⟨⟨(R u74 Z491 74),Z5091,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1519,Z6956,Z1519,Z1519⟩,⟨Z2641,(R (R Z7619 u21 21) u85 85),Z2641,Z2641⟩,Z3495⟩,⟨⟨Z750,Z5346,Z750,Z750⟩,⟨Z1847,Z7066,Z1847,Z1847⟩,⟨(R u56 Z2815 56),(R Z7744 u104 104),(R u56 Z2815 56),(R u56 Z2815 56)⟩,Z3823⟩,⟨⟨(R Z1014 u4 4),(R Z5725 u48 48),(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u74 Z2152 74),Z7315,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2976 121),Z7852,(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z4260⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4640,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z1392 91),(R Z6570 u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u57 Z2490 57),(R Z7545 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,(R u56 Z3273 56)⟩,⟨⟨(R u91 Z544 91),Z5112,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1591 91),(R Z6976 u88 88),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2677,(R Z7648 u88 88),Z2677,Z2677⟩,Z3596⟩,⟨⟨(R u16 Z789 16),Z5406,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u101 Z1894 101),(R (R Z7103 u21 21) u85 85),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u56 Z2864 56),(R Z7771 u104 104),(R u56 Z2864 56),(R u56 Z2864 56)⟩,Z3873⟩,⟨⟨Z1111,(R Z5774 u36 36),Z1111,Z1111⟩,⟨Z2222,(R Z7338 u88 88),Z2222,Z2222⟩,Z3052,Z4324⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4724,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1425 91),Z6704,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2570,(R (R (R Z7576 u21 21) u85 85) u88 88),Z2570,Z2570⟩,(R Z3312 u120 120)⟩,⟨⟨Z644,(R (R Z5150 u36 36) u48 48),Z644,Z644⟩,⟨(R (R (R Z1658 u80 80) u88 88) u94 94),Z6998,(R (R (R Z1658 u80 80) u88 88) u94 94),(R (R (R Z1658 u80 80) u88 88) u94 94)⟩,⟨(R u37 Z2708 37),(R Z7674 u88 88),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3645⟩,⟨⟨Z906,(R (R Z5466 u36 36) u48 48),Z906,Z906⟩,⟨Z1958,Z7128,Z1958,Z1958⟩,⟨(R u56 Z2880 56),Z7794,(R u56 Z2880 56),(R u56 Z2880 56)⟩,Z4080⟩,⟨⟨(R (R Z1195 u85 85) u88 88),(R Z6056 u88 88),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u101 Z2317 101),Z7366,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3136 121),Z4420⟩⟩,⟨⟨⟨(R u72 Z334 72),Z5059,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1503,(R Z6920 u88 88),Z1503,Z1503⟩,⟨Z2589,(R (R Z7594 u21 21) u85 85),Z2589,Z2589⟩,Z3385⟩,⟨⟨(R u16 Z687 16),Z5182,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R Z1761 u66 66),Z7025,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2788,(R Z7702 u94 94),Z2788,Z2788⟩,Z3749⟩,⟨⟨(R Z935 u66 66),Z5584,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R u101 Z2000 101),Z7160,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2944 121),(R Z7816 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4150 u36 36)⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R (R (R Z6406 u21 21) u85 85) u94 94),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2371,Z7395,Z2371,Z2371⟩,Z3186,Z4504⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4516 u36 36),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R (R Z6418 u21 21) u85 85) u104 104),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2380,(R (R (R Z7493 u21 21) u85 85) u104 104),Z2380,Z2380⟩,Z3198⟩,⟨⟨Z406,Z5074,Z406,Z406⟩,⟨Z1508,Z6928,Z1508,Z1508⟩,⟨Z2594,(R (R Z7601 u21 21) u85 85),Z2594,Z2594⟩,Z3443⟩,⟨⟨Z706,Z5208,Z706,Z706⟩,⟨(R Z1787 u36 36),Z7031,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2800 u120 120),(R Z7724 u94 94),(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3757⟩,⟨⟨(R u91 Z971 91),(R Z5601 u48 48),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u121 Z2100 121),Z7166,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2949 57),Z7837,(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z4180⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4580 u36 36),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z1380 91),(R Z6520 u94 94),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2430,(R Z7516 u94 94),Z2430,Z2430⟩,Z3246⟩,⟨⟨(R u74 Z501 74),Z5099,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u27 Z1554 27),(R (R Z6962 u21 21) u85 85),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u56 Z2648 56),(R (R Z7625 u21 21) u85 85),(R u56 Z2648 56),(R u56 Z2648 56)⟩,Z3515⟩,⟨⟨Z766,Z5365,Z766,Z766⟩,⟨(R u37 Z1878 37),Z7089,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2852,Z7755,Z2852,Z2852⟩,Z3835⟩,⟨⟨(R u68 Z1029 68),(R Z5735 u48 48),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R Z2164 u108 108),(R (R Z7322 u21 21) u85 85),(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u121 Z2981 121),Z4280⟩⟩,⟨⟨⟨(R u72 (R u68 Z174 68) 72),(R Z4662 u48 48),(R u72 (R u68 Z174 68) 72),(R u72 (R u68 Z174 68) 72)⟩,⟨(R u27 Z1397 27),Z6596,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2537,Z7559,Z2537,Z2537⟩,Z3291⟩,⟨⟨(R u91 Z555 91),Z5127,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1606,(R Z6982 u94 94),Z1606,Z1606⟩,⟨Z2688,(R Z7655 u88 88),Z2688,Z2688⟩,Z3616⟩,⟨⟨(R (R u16 (R Z803 u8 8) 16) u48 48),Z5431,(R (R u16 (R Z803 u8 8) 16) u48 48),(R (R u16 (R Z803 u8 8) 16) u48 48)⟩,⟨(R u101 Z1899 101),(R Z7109 u88 88),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u56 Z2869 56),Z7782,(R u56 Z2869 56),(R u56 Z2869 56)⟩,Z3880⟩,⟨⟨Z1140,(R Z5799 u48 48),Z1140,Z1140⟩,⟨(R (R u44 (R Z2244 u36 36) 44) u48 48),(R Z7347 u94 94),(R (R u44 (R Z2244 u36 36) 44) u48 48),(R (R u44 (R Z2244 u36 36) 44) u48 48)⟩,Z3096,Z4352⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z4957,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z1430 91),(R Z6889 u88 88),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2578,(R (R (R Z7582 u21 21) u85 85) u94 94),Z2578,Z2578⟩,Z3322⟩,⟨⟨Z668,(R Z5158 u48 48),Z668,Z668⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7005,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2740 101),(R Z7680 u88 88),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3689⟩,⟨⟨Z914,(R Z5474 u48 48),Z914,Z914⟩,⟨(R u37 Z1969 37),Z7134,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2930 121),(R Z7805 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4100⟩,⟨⟨Z1202,Z6086,Z1202,Z1202⟩,⟨Z2348,(R Z7374 u104 104),Z2348,Z2348⟩,(R u121 Z3144 121),Z4440⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4528 u48 48),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1329,(R (R Z6442 u21 21) u85 85),Z1329,Z1329⟩,⟨(R Z2403 u48 48),(R (R Z7498 u21 21) u85 85),(R Z2403 u48 48),(R Z2403 u48 48)⟩,(R Z3208 u94 94)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5083,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1512,(R (R Z6946 u21 21) u85 85),Z1512,Z1512⟩,⟨Z2623,(R (R (R Z7606 u21 21) u85 85) u104 104),Z2623,Z2623⟩,Z3469⟩,⟨⟨(R u16 Z726 16),(R Z5296 u48 48),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1799,(R (R Z7055 u21 21) u85 85),Z1799,Z1799⟩,⟨Z2804,Z7736,Z2804,Z2804⟩,Z3780⟩,⟨⟨(R u91 Z980 91),(R Z5656 u48 48),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2112,Z7170,Z2112,Z2112⟩,⟨(R u57 Z2953 57),Z7842,(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4192⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4600,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1384 91),Z6550,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2434,Z7528,Z2434,Z2434⟩,Z3260⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z5104,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u27 Z1571 27),(R (R Z6967 u21 21) u85 85),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2656,(R (R Z7631 u21 21) u85 85),Z2656,Z2656⟩,Z3570⟩,⟨⟨(R Z772 u80 80),(R Z5377 u36 36),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u37 Z1885 37),Z7094,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2856 u120 120),Z7761,(R Z2856 u120 120),(R Z2856 u120 120)⟩,Z3859⟩,⟨⟨(R Z1037 u88 88),Z5751,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2209,(R (R Z7328 u21 21) u85 85),Z2209,Z2209⟩,(R u57 (R u27 Z3012 27) 57),Z4296⟩⟩,⟨⟨⟨(R u72 (R u68 Z185 68) 72),Z4676,(R u72 (R u68 Z185 68) 72),(R u72 (R u68 Z185 68) 72)⟩,⟨(R u27 Z1403 27),(R Z6618 u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2557,(R (R (R Z7568 u21 21) u85 85) u88 88),Z2557,Z2557⟩,Z3297⟩,⟨⟨Z565,Z5136,Z565,Z565⟩,⟨(R u16 Z1626 16),(R Z6989 u94 94),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R Z2695 u120 120),(R Z7659 u88 88),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3633⟩,⟨⟨(R Z878 u85 85),Z5443,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 Z1904 101),(R Z7114 u88 88),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u56 Z2873 56),Z7786,(R u56 Z2873 56),(R u56 Z2873 56)⟩,Z3884⟩,⟨⟨(R (R (R Z1145 u85 85) u88 88) u94 94),(R Z5850 u48 48),(R (R (R Z1145 u85 85) u88 88) u94 94),(R (R (R Z1145 u85 85) u88 88) u94 94)⟩,⟨(R u37 Z2291 37),(R Z7354 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R Z3102 u108 108),Z4368⟩⟩,⟨⟨⟨(R u72 Z289 72),Z5004,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R Z1473 u21 21),Z6896,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2582,(R (R (R Z7586 u21 21) u85 85) u94 94),Z2582,Z2582⟩,Z3373⟩,⟨⟨(R u16 Z673 16),(R Z5165 u48 48),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z7010 u104 104),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u56 Z2755 56),(R Z7687 u88 88),(R u56 Z2755 56),(R u56 Z2755 56)⟩,Z3696⟩,⟨⟨Z922,(R Z5491 u48 48),Z922,Z922⟩,⟨(R u37 Z1973 37),Z7140,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2934 121),(R Z7809 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4120⟩,⟨⟨(R u56 Z1208 56),Z6160,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R Z2354 u38 38),Z7386,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3172,Z4464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4548,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u74 Z1353 74),(R Z6458 u88 88),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2413,(R (R Z7504 u88 88) u104 104),Z2413,Z2413⟩,Z3232⟩,⟨⟨(R u74 Z486 74),Z5088,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1516,Z6950,Z1516,Z1516⟩,⟨Z2632,(R (R (R Z7610 u21 21) u85 85) u104 104),Z2632,Z2632⟩,Z3475⟩,⟨⟨(R u16 Z733 16),Z5321,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1814,Z7063,Z1814,Z1814⟩,⟨(R u56 Z2810 56),Z7740,(R u56 Z2810 56),(R u56 Z2810 56)⟩,Z3787⟩,⟨⟨Z1002,(R (R Z5710 u36 36) u48 48),Z1002,Z1002⟩,⟨(R u44 Z2131 44),(R Z7309 u94 94),(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u121 Z2973 121),Z7846,(R u121 Z2973 121),(R u121 Z2973 121)⟩,(R Z4228 u48 48)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4624 u48 48),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u91 Z1389 91),Z6562,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7541 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,(R u56 Z3266 56)⟩,⟨⟨(R u27 Z518 27),(R Z5108 u48 48),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1585 91),(R Z6972 u88 88),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u56 Z2665 56),(R (R Z7644 u88 88) u104 104),(R u56 Z2665 56),(R u56 Z2665 56)⟩,Z3587⟩,⟨⟨(R u16 Z778 16),(R Z5400 u48 48),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u101 Z1891 101),(R (R Z7098 u21 21) u85 85),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u56 Z2861 56),Z7767,(R u56 Z2861 56),(R u56 Z2861 56)⟩,Z3864⟩,⟨⟨Z1108,(R (R Z5771 u36 36) u48 48),Z1108,Z1108⟩,⟨(R Z2219 u108 108),(R Z7334 u88 88),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 (R u91 Z3038 91) 121),Z4316⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4700,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1422 91),Z6660,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2564,(R (R (R Z7573 u21 21) u85 85) u88 88),Z2564,Z2564⟩,Z3306⟩,⟨⟨Z621,(R Z5141 u48 48),Z621,Z621⟩,⟨(R (R Z1655 u80 80) u94 94),Z6995,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R Z2699 u120 120),(R (R Z7664 u88 88) u104 104),(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3641⟩,⟨⟨Z896,(R Z5457 u48 48),Z896,Z896⟩,⟨(R u101 Z1939 101),(R Z7119 u94 94),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u56 Z2877 56),Z7791,(R u56 Z2877 56),(R u56 Z2877 56)⟩,Z4060⟩,⟨⟨Z1158,Z6040,Z1158,Z1158⟩,⟨(R u101 Z2311 101),Z7359,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u57 Z3112 57),Z4404⟩⟩,⟨⟨⟨(R Z322 u8 8),(R Z5029 u48 48),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R (R Z1498 u85 85) u94 94),Z6900,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2586,(R (R Z7591 u21 21) u85 85),Z2586,Z2586⟩,Z3380⟩,⟨⟨Z680,(R Z5177 u48 48),Z680,Z680⟩,⟨Z1750,(R Z7014 u104 104),Z1750,Z1750⟩,⟨Z2771,(R Z7694 u94 94),Z2771,Z2771⟩,Z3745⟩,⟨⟨(R Z932 u66 66),Z5529,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u101 Z1997 101),(R Z7146 u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2939 121),(R Z7813 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z4136⟩,⟨⟨(R u56 Z1216 56),(R Z6356 u88 88),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2367,Z7390,Z2367,Z2367⟩,Z3179,(R Z4488 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4564 u36 36) u48 48),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z1371 27),(R Z6480 u88 88),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2417,(R Z7509 u88 88),Z2417,Z2417⟩,Z3239⟩,⟨⟨(R u74 Z492 74),(R Z5092 u36 36),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1520,Z6957,Z1520,Z1520⟩,⟨Z2642,(R (R Z7620 u21 21) u85 85),Z2642,Z2642⟩,Z3508⟩,⟨⟨Z761,Z5349,Z761,Z761⟩,⟨(R u68 Z1848 68),(R (R Z7082 u21 21) u85 85),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2819,(R Z7745 u104 104),Z2819,Z2819⟩,Z3826⟩,⟨⟨(R Z1015 u4 4),Z5727,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z2160,Z7317,Z2160,Z2160⟩,(R u121 Z2977 121),Z4264⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4644,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1393 91),(R Z6572 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u121 Z2516 121),Z7552,(R u121 Z2516 121),(R u121 Z2516 121)⟩,(R u56 Z3275 56)⟩,⟨⟨(R u91 Z546 91),Z5113,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1592 91),(R Z6977 u88 88),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2681,(R Z7649 u88 88),Z2681,Z2681⟩,Z3603⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z5409,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u101 Z1895 101),(R (R Z7104 u21 21) u85 85),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u56 Z2865 56),(R Z7772 u104 104),(R u56 Z2865 56),(R u56 Z2865 56)⟩,Z3874⟩,⟨⟨Z1112,(R Z5776 u36 36),Z1112,Z1112⟩,⟨(R u44 Z2226 44),(R Z7339 u88 88),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u44 Z3069 44),Z4328⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4728,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1426 91),Z6712,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2571,(R (R (R Z7577 u21 21) u85 85) u88 88),Z2571,Z2571⟩,(R Z3314 u120 120)⟩,⟨⟨Z647,(R Z5151 u36 36),Z647,Z647⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6999,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u101 Z2729 101),(R Z7675 u88 88),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3651⟩,⟨⟨Z908,(R Z5467 u36 36),Z908,Z908⟩,⟨(R u37 Z1959 37),(R Z7129 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 Z2881 56),Z7795,(R u56 Z2881 56),(R u56 Z2881 56)⟩,(R Z4084 u36 36)⟩,⟨⟨(R (R Z1196 u85 85) u88 88),(R Z6060 u94 94),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u101 Z2320 101),Z7368,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3137 121),Z4424⟩⟩,⟨⟨⟨(R u72 Z335 72),(R Z5063 u36 36),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1504,(R Z6921 u94 94),Z1504,Z1504⟩,⟨Z2590,(R (R Z7595 u21 21) u85 85),Z2590,Z2590⟩,Z3386⟩,⟨⟨Z691,Z5184,Z691,Z691⟩,⟨(R Z1762 u66 66),Z7026,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2796,(R Z7703 u94 94),Z2796,Z2796⟩,Z3750⟩,⟨⟨(R u27 Z941 27),Z5587,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),Z7161,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48)⟩,⟨(R u121 Z2945 121),(R Z7817 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z4152 u36 36)⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z6408 u21 21) u85 85) u94 94),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2376,(R (R (R Z7489 u21 21) u85 85) u88 88),Z2376,Z2376⟩,Z3187,Z4506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4520,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R (R Z6420 u21 21) u85 85) u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2381,(R (R Z7495 u21 21) u85 85),Z2381,Z2381⟩,Z3201⟩,⟨⟨(R Z429 u10 10),(R Z5078 u36 36),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1509,Z6929,Z1509,Z1509⟩,⟨Z2600,(R (R Z7602 u21 21) u85 85),Z2600,Z2600⟩,Z3446⟩,⟨⟨(R u74 Z715 74),Z5211,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R Z1788 u36 36),Z7032,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2801 u120 120),(R Z7728 u94 94),(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3763⟩,⟨⟨(R u91 Z973 91),Z5606,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u121 Z2102 121),Z7167,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2950 57),Z7838,(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z4182⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4584 u36 36),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z1381 91),Z6536,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2431,(R Z7519 u94 94),Z2431,Z2431⟩,Z3251⟩,⟨⟨(R u74 Z504 74),Z5100,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u27 Z1560 27),(R (R (R Z6963 u21 21) u85 85) u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2651,(R (R Z7627 u21 21) u85 85),Z2651,Z2651⟩,Z3546⟩,⟨⟨Z768,(R Z5366 u48 48),Z768,Z768⟩,⟨(R u37 Z1879 37),Z7090,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2853 u120 120),Z7756,(R Z2853 u120 120),(R Z2853 u120 120)⟩,Z3837⟩,⟨⟨Z1030,(R Z5736 u48 48),Z1030,Z1030⟩,⟨Z2170,(R (R Z7323 u21 21) u85 85),Z2170,Z2170⟩,(R u121 Z2982 121),Z4284⟩⟩,⟨⟨⟨(R u68 Z175 68),(R Z4664 u48 48),(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R u27 Z1398 27),(R Z6606 u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2541,Z7564,Z2541,Z2541⟩,Z3293⟩,⟨⟨(R u91 Z557 91),(R Z5128 u36 36),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u16 Z1618 16),(R Z6983 u94 94),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2689,(R Z7656 u88 88),Z2689,Z2689⟩,Z3619⟩,⟨⟨Z830,Z5432,Z830,Z830⟩,⟨(R u101 Z1901 101),(R (R Z7110 u88 88) u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u56 Z2870 56),Z7783,(R u56 Z2870 56),(R u56 Z2870 56)⟩,Z3881⟩,⟨⟨(R (R (R Z1142 u85 85) u88 88) u94 94),(R Z5820 u48 48),(R (R (R Z1142 u85 85) u88 88) u94 94),(R (R (R Z1142 u85 85) u88 88) u94 94)⟩,⟨Z2276,(R Z7349 u94 94),Z2276,Z2276⟩,(R Z3099 u108 108),Z4360⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z4958,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1446,Z6891,Z1446,Z1446⟩,⟨Z2579,(R (R (R Z7583 u21 21) u85 85) u94 94),Z2579,Z2579⟩,Z3339⟩,⟨⟨Z669,Z5159,Z669,Z669⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7006,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2748 u85 85),(R Z7682 u88 88),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3690⟩,⟨⟨Z916,Z5478,Z916,Z916⟩,⟨(R u37 Z1970 37),Z7135,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2931 121),(R Z7806 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z4104⟩,⟨⟨Z1203,Z6088,Z1203,Z1203⟩,⟨(R (R Z2350 u38 38) u48 48),Z7383,(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,(R u121 Z3149 121),Z4448⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4532,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1330 u10 10),(R (R Z6446 u21 21) u85 85),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2404 u48 48),(R (R Z7501 u88 88) u94 94),(R Z2404 u48 48),(R Z2404 u48 48)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u65 Z443 65),Z5085,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1513,(R Z6947 u88 88),Z1513,Z1513⟩,⟨Z2626,(R (R (R Z7607 u21 21) u85 85) u104 104),Z2626,Z2626⟩,Z3470⟩,⟨⟨(R u16 Z728 16),Z5316,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1811,(R Z7056 u88 88),Z1811,Z1811⟩,⟨(R Z2805 u120 120),Z7737,(R Z2805 u120 120),(R Z2805 u120 120)⟩,Z3783⟩,⟨⟨(R u91 Z982 91),Z5661,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2117,Z7171,Z2117,Z2117⟩,⟨(R u57 Z2954 57),Z7843,(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z4196⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4604,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u91 Z1385 91),Z6554,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2464,(R Z7531 u104 104),Z2464,Z2464⟩,Z3263⟩,⟨⟨(R u74 (R Z510 u66 66) 74),(R Z5105 u36 36),(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u27 Z1572 27),(R (R Z6968 u21 21) u85 85),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u56 Z2658 56),(R (R Z7633 u88 88) u94 94),(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3572⟩,⟨⟨(R Z773 u80 80),(R Z5379 u36 36),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R (R Z7095 u21 21) u85 85) u88 88),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2857 u120 120),Z7763,(R Z2857 u120 120),(R Z2857 u120 120)⟩,Z3860⟩,⟨⟨Z1095,Z5752,Z1095,Z1095⟩,⟨Z2211,(R (R Z7329 u21 21) u85 85),Z2211,Z2211⟩,(R u57 (R u27 Z3014 27) 57),Z4304⟩⟩,⟨⟨⟨(R u72 (R u68 Z186 68) 72),Z4684,(R u72 (R u68 Z186 68) 72),(R u72 (R u68 Z186 68) 72)⟩,⟨(R u27 Z1404 27),(R Z6620 u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2560,(R (R (R Z7569 u21 21) u85 85) u88 88),Z2560,Z2560⟩,Z3300⟩,⟨⟨(R u74 (R u68 Z593 68) 74),Z5137,(R u74 (R u68 Z593 68) 74),(R u74 (R u68 Z593 68) 74)⟩,⟨Z1628,(R Z6990 u94 94),Z1628,Z1628⟩,⟨(R Z2696 u120 120),(R (R Z7661 u88 88) u104 104),(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3635⟩,⟨⟨Z883,(R Z5444 u36 36),Z883,Z883⟩,⟨(R u101 Z1936 101),(R Z7115 u88 88),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u56 Z2874 56),Z7787,(R u56 Z2874 56),(R u56 Z2874 56)⟩,Z3885⟩,⟨⟨(R (R Z1146 u85 85) u94 94),(R Z5851 u48 48),(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R u101 Z2304 101),Z7356,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R Z3103 u108 108),Z4372⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z5005 u48 48),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R (R Z1494 u85 85) u94 94),Z6897,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2583,(R (R (R Z7587 u21 21) u85 85) u94 94),Z2583,Z2583⟩,Z3375⟩,⟨⟨(R u16 Z674 16),(R Z5172 u48 48),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z7011 u104 104),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u56 Z2764 56),(R Z7688 u94 94),(R u56 Z2764 56),(R u56 Z2764 56)⟩,Z3727⟩,⟨⟨Z924,Z5494,Z924,Z924⟩,⟨(R u37 Z1974 37),Z7141,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2935 121),(R Z7810 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z4128⟩,⟨⟨(R u56 Z1210 56),Z6164,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R (R Z2355 u38 38) u48 48),Z7387,(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,Z3173,Z4468⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4552,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1355 u94 94),(R Z6460 u88 88),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2414,(R Z7506 u88 88),Z2414,Z2414⟩,Z3233⟩,⟨⟨(R u74 Z488 74),Z5089,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1517,(R Z6951 u104 104),Z1517,Z1517⟩,⟨Z2633,(R (R (R Z7611 u21 21) u85 85) u104 104),Z2633,Z2633⟩,Z3489⟩,⟨⟨Z737,(R Z5333 u48 48),Z737,Z737⟩,⟨Z1815,Z7064,Z1815,Z1815⟩,⟨(R u56 Z2811 56),(R Z7742 u104 104),(R u56 Z2811 56),(R u56 Z2811 56)⟩,Z3792⟩,⟨⟨Z1011,Z5717,Z1011,Z1011⟩,⟨Z2148,(R Z7312 u104 104),Z2148,Z2148⟩,⟨(R u121 Z2974 121),Z7849,(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4628,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z1390 91),Z6564,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),(R Z7543 u104 104),(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,(R u56 Z3269 56)⟩,⟨⟨(R u27 Z522 27),Z5109,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1586 91),(R Z6973 u88 88),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2675,(R Z7646 u88 88),Z2675,Z2675⟩,Z3589⟩,⟨⟨(R u16 Z780 16),Z5403,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u101 Z1892 101),(R (R (R Z7099 u21 21) u85 85) u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u56 Z2862 56),Z7768,(R u56 Z2862 56),(R u56 Z2862 56)⟩,Z3866⟩,⟨⟨Z1109,(R (R Z5772 u36 36) u48 48),Z1109,Z1109⟩,⟨(R Z2220 u108 108),(R (R Z7335 u88 88) u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 (R u91 Z3040 91) 121),Z4320⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4704,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1423 91),Z6662,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2567,(R (R (R Z7574 u21 21) u85 85) u88 88),Z2567,Z2567⟩,Z3309⟩,⟨⟨Z634,Z5146,Z634,Z634⟩,⟨(R (R (R Z1656 u80 80) u88 88) u94 94),Z6996,(R (R (R Z1656 u80 80) u88 88) u94 94),(R (R (R Z1656 u80 80) u88 88) u94 94)⟩,⟨Z2700,(R (R Z7665 u88 88) u104 104),Z2700,Z2700⟩,Z3642⟩,⟨⟨Z898,Z5462,Z898,Z898⟩,⟨(R u101 Z1940 101),(R Z7124 u94 94),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u56 Z2878 56),Z7792,(R u56 Z2878 56),(R u56 Z2878 56)⟩,Z4064⟩,⟨⟨Z1193,(R (R Z6050 u21 21) u85 85),Z1193,Z1193⟩,⟨(R u101 Z2313 101),Z7360,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 Z3118 57),Z4412⟩⟩,⟨⟨⟨(R Z323 u8 8),(R Z5039 u48 48),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1501,Z6918,Z1501,Z1501⟩,⟨Z2587,(R (R Z7592 u21 21) u85 85),Z2587,Z2587⟩,Z3382⟩,⟨⟨(R u16 Z685 16),Z5180,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1752,(R Z7015 u104 104),Z1752,Z1752⟩,⟨(R Z2778 u38 38),(R Z7695 u94 94),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3746⟩,⟨⟨(R Z933 u66 66),(R Z5532 u36 36),(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u101 Z1998 101),(R Z7149 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2940 121),(R Z7814 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z4142⟩,⟨⟨(R u56 Z1219 56),Z6364,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2368,Z7392,Z2368,Z2368⟩,Z3180,Z4492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4568 u36 36),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z1377 27),(R Z6485 u88 88),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2418,(R Z7510 u88 88),Z2418,Z2418⟩,Z3240⟩,⟨⟨(R u74 Z495 74),Z5093,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1521,(R (R (R Z6959 u21 21) u85 85) u88 88),Z1521,Z1521⟩,⟨Z2644,(R (R Z7621 u21 21) u85 85),Z2644,Z2644⟩,Z3509⟩,⟨⟨Z763,Z5357,Z763,Z763⟩,⟨(R u68 Z1854 68),(R Z7083 u88 88),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2824,(R Z7746 u104 104),Z2824,Z2824⟩,Z3828⟩,⟨⟨(R u68 Z1018 68),Z5729,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u74 Z2161 74),Z7318,(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R u121 Z2978 121),Z4268⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4648,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1394,Z6584,Z1394,Z1394⟩,⟨(R u121 Z2519 121),Z7554,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3277⟩,⟨⟨(R u91 Z548 91),Z5114,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1596 91),(R Z6978 u88 88),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2682,(R Z7650 u88 88),Z2682,Z2682⟩,Z3613⟩,⟨⟨(R (R u16 (R Z799 u8 8) 16) u48 48),Z5415,(R (R u16 (R Z799 u8 8) 16) u48 48),(R (R u16 (R Z799 u8 8) 16) u48 48)⟩,⟨(R u101 Z1896 101),(R (R Z7105 u21 21) u85 85),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u56 Z2866 56),(R Z7773 u104 104),(R u56 Z2866 56),(R u56 Z2866 56)⟩,Z3875⟩,⟨⟨Z1113,(R Z5780 u36 36),Z1113,Z1113⟩,⟨(R u44 Z2227 44),(R Z7340 u88 88),(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3074,(R Z4332 u36 36)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4732,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1427 91),Z6885,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2573,(R (R (R Z7578 u21 21) u85 85) u94 94),Z2573,Z2573⟩,(R Z3315 u120 120)⟩,⟨⟨Z648,(R Z5154 u36 36),Z648,Z648⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7000,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 Z2732 101),(R Z7676 u88 88),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3661⟩,⟨⟨Z910,(R Z5468 u36 36),Z910,Z910⟩,⟨(R u37 Z1960 37),Z7131,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 Z2884 56),Z7796,(R u56 Z2884 56),(R u56 Z2884 56)⟩,Z4088⟩,⟨⟨(R (R Z1197 u85 85) u88 88),Z6068,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u101 Z2322 101),(R Z7371 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3138 121),Z4428⟩⟩,⟨⟨⟨Z352,(R Z5066 u48 48),Z352,Z352⟩,⟨Z1505,Z6923,Z1505,Z1505⟩,⟨Z2591,(R (R (R Z7597 u21 21) u85 85) u104 104),Z2591,Z2591⟩,Z3390⟩,⟨⟨(R Z696 u10 10),Z5190,(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R Z1763 u66 66),Z7027,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2797,(R Z7719 u94 94),Z2797,Z2797⟩,Z3752⟩,⟨⟨(R u27 Z945 27),(R Z5591 u48 48),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u57 Z2067 57),Z7163,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2946,Z7833,Z2946,Z2946⟩,Z4156⟩,⟨⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6410 u21 21) u85 85),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2377,(R (R (R Z7490 u21 21) u85 85) u94 94),Z2377,Z2377⟩,Z3192,Z4508⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26255 ok26255)
