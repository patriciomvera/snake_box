import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s40641 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293455) (lf 1062934181702746124) (lf 57349)) (node (lf 15235063971) (lf 1116988374428614702) (lf 15235063971) (lf 15235063971)) (node (lf 55531042054213) (lf 7379562407478526738462) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500755017) (lf 1044933528968298504) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 40134926082057) (lf 3408201) (lf 108861181181966) (lf 40134926082057)) (node (lf 1044928033423917192) (lf 1026943869671735392) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5839167571) (lf 9372080988917983051816) (lf 5839167571) (lf 5839167571)) (node (lf 132507057823917) (lf 846761396367941658) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 99516339626117) (lf 3391869) (lf 8707755000186771390490) (lf 99516339626117)) (node (lf 1515671) (lf 131952939302936) (lf 1515671) (lf 1515671)) (node (lf 14967070875) (lf 8265042160611307880494) (lf 14967070875) (lf 14967070875)) (node (lf 7852564565) (lf 14898937907) (lf 7852564565) (lf 7852564565))) (node (node (lf 51129237069845) (lf 94568604327966) (lf 8191345268403510935620) (lf 51129237069845)) (node (lf 103916399665325) (lf 1008900885000749084) (lf 103916399665325) (lf 103916399665325)) (node (lf 6778806307) (lf 1080989268317077576) (lf 6778806307) (lf 6778806307)) (node (lf 139104664527069) (lf 8707556831907562078216) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1138823) (lf 3277089) (lf 990899676335603724) (lf 1138823)) (node (lf 125905692565667) (lf 878307492936286266) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768226848834) (lf 1135001675372658728) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 136904835915977) (lf 135802974158860) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 147336437276676) (lf 3178845) (lf 8191048004439824875540) (lf 147336437276676)) (node (lf 385039) (lf 1135032459752079460) (lf 385039) (lf 385039)) (node (lf 12544200348022960848916) (lf 1144013272942362676) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 140203907735787) (lf 98416626499610) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10268893331) (lf 94568201674776) (lf 8191237164420267802660) (lf 10268893331)) (node (lf 8120639541) (lf 8265006119719660945432) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218715) (lf 7822284277342989189172) (lf 139103322218715) (lf 139103322218715)) (node (lf 974935) (lf 1044956071842349148) (lf 974935) (lf 974935))) (node (node (lf 121508719730843) (lf 878304193193394216) (lf 13288603718) (lf 121508719730843)) (node (lf 7084401006900703232156) (lf 9150422815860589019164) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 107598678076773038304280644) (lf 1144046260975550548) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 140204578824415) (lf 8191237149027105013768) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1409392645) (lf 3244337) (lf 1048588) (lf 1409392645)) (node (lf 8412526040113757855876) (lf 1035935129564659776) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1477237857281687560) (lf 9371810772940340330536) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 9150634525732254580904) (lf 891811142040076302) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1204243) (lf 3359079) (lf 8707754996888236507156) (lf 1204243)) (node (lf 20401618990) (lf 1144050657881211000) (lf 20401618990) (lf 20401618990)) (node (lf 1098999269653250196) (lf 1026930677746794568) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16175194345) (lf 990895284127760444) (lf 16175194345) (lf 16175194345))) (node (node (lf 101715094446217) (lf 878288799225069596) (lf 990882086565675044) (lf 101715094446217)) (node (lf 16711622809) (lf 1135039057694261272) (lf 16711622809) (lf 16711622809)) (node (lf 69825498701911) (lf 8486403099391829803072) (lf 69825498701911) (lf 69825498701911)) (node (lf 8523849851) (lf 1112519965682810988) (lf 8523849851) (lf 8523849851))) (node (node (lf 105014032031887) (lf 107214867365946) (lf 130856782774366) (lf 105014032031887)) (node (lf 12953575611) (lf 8265105201110486532124) (lf 12953575611) (lf 12953575611)) (node (lf 128108474179749) (lf 1135039062794535012) (lf 128108474179749) (lf 128108474179749)) (node (lf 70926889590849) (lf 990866693402886152) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 4764803079) (lf 3440955) (lf 8559955861018387841038) (lf 4764803079)) (node (lf 1384489) (lf 1117002671837872200) (lf 1384489) (lf 1384489)) (node (lf 1925315) (lf 9298167911833444024360) (lf 1925315) (lf 1925315)) (node (lf 16846282987) (lf 882803943187972116) (lf 16846282987) (lf 16846282987))) (node (node (lf 46732801155093) (lf 3482023) (lf 90170288537626) (lf 46732801155093)) (node (lf 103916265447589) (lf 8264852997332330070040) (lf 103916265447589) (lf 103916265447589)) (node (lf 1794139) (lf 1117018063457157220) (lf 1794139) (lf 1794139)) (node (lf 2023603) (lf 1112519962998456388) (lf 2023603) (lf 2023603))) (node (node (lf 87421711769747) (lf 954870333855924252) (lf 12617515068) (lf 87421711769747)) (node (lf 68723839311931) (lf 7379454319987958022172) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202699612319) (lf 9298185939426093072448) (lf 140202699612319) (lf 140202699612319)) (node (lf 2072701) (lf 8781289765007005958152) (lf 2072701) (lf 2072701))) (node (node (lf 4362313753) (lf 136352529481848) (lf 4362313753) (lf 4362313753)) (node (lf 532537) (lf 1144046257217454108) (lf 532537) (lf 532537)) (node (lf 128108608643271) (lf 693629112828510216) (lf 128108608643271) (lf 128108608643271)) (node (lf 3178761) (lf 882786895388639244) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 155655) (lf 3227925) (lf 990882084149297164) (lf 155655)) (node (lf 55528894275619) (lf 1144021519413788718) (lf 55528894275619) (lf 55528894275619)) (node (lf 125908377215173) (lf 9371846796239801221150) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500738601) (lf 1062924286836965384) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 79791760605869319544422404) (lf 3260747) (lf 127552879132686) (lf 79791760605869319544422404)) (node (lf 163834346455074) (lf 131956429316192) (lf 163834346455074) (lf 163834346455074)) (node (lf 14295916691) (lf 1008901985586118702) (lf 14295916691) (lf 14295916691)) (node (lf 1080994218402152620) (lf 10335182874) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 6641530511650192507012) (lf 3539325) (lf 129752707727386) (lf 6641530511650192507012)) (node (lf 1466519) (lf 7084333434206809341976) (lf 1466519) (lf 1466519)) (node (lf 1810525) (lf 9150485876150976970798) (lf 1810525) (lf 1810525)) (node (lf 16712114405) (lf 15570722920) (lf 16712114405) (lf 16712114405))) (node (node (lf 1946329101) (lf 837756401438113822) (lf 990899678751719492) (lf 1946329101)) (node (lf 139100906021037) (lf 1135001674567352348) (lf 139100906021037) (lf 139100906021037)) (node (lf 15772475619) (lf 9150620998433449492552) (lf 15772475619) (lf 15772475619)) (node (lf 1139548161054703836) (lf 90169080578056) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1204363) (lf 3309861) (lf 1071964470836232204) (lf 1204363)) (node (lf 125905692598437) (lf 1035935129162006586) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023060679) (lf 8486285992607378423848) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789388489) (lf 2023436) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1171471) (lf 3293533) (lf 738671711339446292) (lf 1171471)) (node (lf 7449468943) (lf 131956831969382) (lf 7449468943) (lf 7449468943)) (node (lf 121510330785989) (lf 131953878990906) (lf 121510330785989) (lf 121510330785989)) (node (lf 140203907735727) (lf 1112496871106445348) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10671546515) (lf 878307490654584856) (lf 108862657576996) (lf 10671546515)) (node (lf 3825541145) (lf 8265042148516679974936) (lf 3825541145) (lf 3825541145)) (node (lf 139103053766813) (lf 1135039059573309492) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023639) (lf 120954869743667) (lf 2023639) (lf 2023639))) (node (node (lf 120958896808090) (lf 1008913530189774888) (lf 990900778263347270) (lf 120958896808090)) (node (lf 9298010295745849426076) (lf 8265006121918684200988) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 107598678076773038304034852) (lf 1080989269927690336) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 1148555360443678942) (lf 108860778528776) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 4630683653) (lf 3391797) (lf 120954869743628) (lf 4630683653)) (node (lf 6912548903) (lf 1116999922857476160) (lf 6912548903) (lf 6912548903)) (node (lf 13490512009) (lf 1080973873006575656) (lf 13490512009) (lf 13490512009)) (node (lf 7449976939) (lf 16577052686) (lf 7449976939) (lf 7449976939))) (node (node (lf 5570256915) (lf 3309929) (lf 127553281785876) (lf 5570256915)) (node (lf 434227) (lf 774704908015468568) (lf 434227) (lf 434227)) (node (lf 52232641372183) (lf 1008922876307046484) (lf 52232641372183) (lf 52232641372183)) (node (lf 958563) (lf 1071960072789655603) (lf 958563) (lf 958563))) (node (node (lf 101165338640520) (lf 94568469520412) (lf 7305793462074738245692) (lf 101165338640520)) (node (lf 8254873627) (lf 9372080980121890029592) (lf 8254873627) (lf 8254873627)) (node (lf 69825364418591) (lf 9371846814931498893376) (lf 69825364418591) (lf 69825364418591)) (node (lf 8255266875) (lf 882780298318807048) (lf 8255266875) (lf 8255266875))) (node (node (lf 122608365592719) (lf 109964250415176) (lf 15570305128) (lf 122608365592719)) (node (lf 12819325103) (lf 9150593952646429409308) (lf 12819325103) (lf 12819325103)) (node (lf 134705543946405) (lf 1135039062928752742) (lf 134705543946405) (lf 134705543946405)) (node (lf 14167680481138641207360) (lf 999873892657643528) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 4764917767) (lf 3350935) (lf 84671925010446) (lf 4764917767)) (node (lf 57727112224777) (lf 963886881576763476) (lf 57727112224777) (lf 57727112224777)) (node (lf 128657491771530) (lf 9150611973642008690728) (lf 128657491771530) (lf 128657491771530)) (node (lf 1639378441399517284) (lf 9933086740) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 83418980840616371454885892) (lf 3506547) (lf 7231970438291049119770) (lf 83418980840616371454885892)) (node (lf 134702859460773) (lf 8264898033328603856920) (lf 134702859460773) (lf 134702859460773)) (node (lf 6241869851) (lf 136355549380728) (lf 6241869851) (lf 6241869851)) (node (lf 1859795) (lf 13289021510) (lf 1859795) (lf 1859795))) (node (node (lf 6862900449933387776138) (lf 1026906486276390940) (lf 8117459212916736180292) (lf 6862900449933387776138)) (node (lf 35738221977629) (lf 8486258964412544385052) (lf 35738221977629) (lf 35738221977629)) (node (lf 1144037465621479582) (lf 1117024661869101120) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 70926889492541) (lf 7231790284410349322248) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1297071879068287000) (lf 139651064365182) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 106115624304824) (lf 774711505487986718) (lf 106115624304824) (lf 106115624304824)) (node (lf 131407143526599) (lf 1112479277041090568) (lf 131407143526599) (lf 131407143526599)) (node (lf 3293449) (lf 999880487445102604) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 548883) (lf 3162395) (lf 1071946878649925644) (lf 548883)) (node (lf 10773348927599102173218) (lf 954870335466537012) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 954873085387358340) (lf 837764099965665320) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13282196222757233557544) (lf 98415820259340) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 11342520455) (lf 3391829) (lf 8560289127390813863950) (lf 11342520455)) (node (lf 130304812884133) (lf 1135030264486920288) (lf 130304812884133) (lf 130304812884133)) (node (lf 8043744303020015894674) (lf 1116988376643207214) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1957999) (lf 990876586591281178) (lf 1957999) (lf 1957999))) (node (node (lf 7822230220957683957892) (lf 3539327) (lf 8707854079378573721626) (lf 7822230220957683957892)) (node (lf 1368215) (lf 7084360455804573614104) (lf 1368215) (lf 1368215)) (node (lf 68725987057693) (lf 1080987067548958766) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980549845) (lf 16577822828) (lf 16980549845) (lf 16980549845))) (node (node (lf 6241361933) (lf 954870333990141982) (lf 8781695121958818873412) (lf 6241361933)) (node (lf 139101174472885) (lf 6862999529118679597084) (lf 139101174472885) (lf 139101174472885)) (node (lf 1876069) (lf 1144046260170244168) (lf 1876069) (lf 1876069)) (node (lf 9335178535360133824700) (lf 8781388844198808289288) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597587) (lf 3457321) (lf 1044943972181000204) (lf 1597587)) (node (lf 99517413499013) (lf 1144021520219095098) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035937878814244998) (lf 9371729708147047514152) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 128108474212521) (lf 135805256138764) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1216014783430770703) (lf 3277151) (lf 8781496937186935144468) (lf 1216014783430770703)) (node (lf 130854635823270) (lf 136355549110392) (lf 130854635823270) (lf 130854635823270)) (node (lf 121510330671253) (lf 963875884916981824) (lf 121510330671253) (lf 121510330671253)) (node (lf 140203773452463) (lf 999889283538378788) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14429642887) (lf 1026904287253135384) (lf 120957285662756) (lf 14429642887)) (node (lf 12416622761) (lf 1080987066072563736) (lf 12416622761) (lf 12416622761)) (node (lf 139103053717661) (lf 9371846811632964010042) (lf 139103053717661) (lf 139103053717661)) (node (lf 13872496543863466164280) (lf 1044957171353976926) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2080595983) (lf 131954482937896) (lf 8781695123058330501190) (lf 2080595983)) (node (lf 4362592287) (lf 9298023790048298139676) (lf 4362592287) (lf 4362592287)) (node (lf 130307497681093) (lf 1135039062526099552) (lf 130307497681093) (lf 130307497681093)) (node (lf 9408965512754617893054) (lf 120955406614536) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221568645) (lf 3522869) (lf 1071984262045827084) (lf 13221568645)) (node (lf 11342766215) (lf 1144021520621748288) (lf 11342766215) (lf 11342766215)) (node (lf 128106595131529) (lf 8265096200508301541416) (lf 128106595131529) (lf 128106595131529)) (node (lf 8255299691) (lf 1044933529370951694) (lf 8255299691) (lf 8255299691))) (node (node (lf 14161191059) (lf 3260781) (lf 8560280123490093989908) (lf 14161191059)) (node (lf 1482931) (lf 7822122132363240767512) (lf 1482931) (lf 1482931)) (node (lf 122609976631495) (lf 1026938374328189014) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023669) (lf 13154803780) (lf 2023669) (lf 2023669))) (node (node (lf 50031738724379) (lf 878300893853155356) (lf 8781532987974186729532) (lf 50031738724379)) (node (lf 855787295844221082) (lf 8264852999531353325596) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123710025195735) (lf 8265105220901695832128) (lf 123710025195735) (lf 123710025195735)) (node (lf 16980599003) (lf 999873890375270408) (lf 16980599003) (lf 16980599003))) (node (node (lf 999903581552459918) (lf 123158389948512) (lf 8707908158857985982556) (lf 999903581552459918)) (node (lf 17114325167) (lf 1080989265364287516) (lf 17114325167) (lf 17114325167)) (node (lf 9003056068993060733092) (lf 1144052859924365436) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3219847) (lf 8781713103371979554824) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355786375) (lf 3227973) (lf 90169483231246) (lf 13355786375)) (node (lf 89464347826474012186542088) (lf 131955624009812) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 7449862223) (lf 9150620980841263448104) (lf 7449862223) (lf 7449862223)) (node (lf 200119438647396) (lf 1044933529773604884) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 117108257235091) (lf 3408249) (lf 8560136011600552755226) (lf 117108257235091)) (node (lf 9002857885867424759972) (lf 9150341748868272947224) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6107586587) (lf 1144050656337707128) (lf 6107586587) (lf 6107586587)) (node (lf 2007157) (lf 1044943972181000243) (lf 2007157) (lf 2007157))) (node (node (lf 8043618172539877081226) (lf 131954482839580) (lf 8781541999571487998020) (lf 8043618172539877081226)) (node (lf 11658630518499585720348) (lf 9371702679952213475356) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 70925010329693) (lf 9372062987713613070400) (lf 70925010329693) (lf 70925010329693)) (node (lf 114852675792889672658419772) (lf 8191020976244990836744) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1297089473536032792) (lf 900827139535339566) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1597507) (lf 810742501530304542) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394278) (lf 1112496869227397128) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244301) (lf 81372450553868) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138821) (lf 3293467) (lf 990895278289027084) (lf 1138821)) (node (lf 95119098552483) (lf 1116999922052169780) (lf 95119098552483) (lf 95119098552483)) (node (lf 1630279) (lf 1008900885806055464) (lf 1630279) (lf 1630279)) (node (lf 128108608659625) (lf 98417296834572) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 13490266249) (lf 3408215) (lf 1062927585975828494) (lf 13490266249)) (node (lf 129754989961380) (lf 131956697292900) (lf 129754989961380) (lf 129754989961380)) (node (lf 64327672045637) (lf 864790096044884020) (lf 64327672045637) (lf 64327672045637)) (node (lf 13503516619794991923246) (lf 1062947928685772826) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1677910023) (lf 702645114081869848) (lf 103365099356196) (lf 1677910023)) (node (lf 1515577) (lf 9150422813661565763608) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441861148) (lf 9150611976940543574062) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16443416757) (lf 1466496) (lf 16443416757) (lf 16443416757))) (node (node (lf 51131384569877) (lf 94569275416616) (lf 122059079008326) (lf 51131384569877)) (node (lf 103915996946589) (lf 9371756723147742019612) (lf 103915996946589) (lf 103915996946589)) (node (lf 59930430971941) (lf 8412724220483030745172) (lf 59930430971941) (lf 59930430971941)) (node (lf 69827243663455) (lf 8560136001704948105224) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 872488965) (lf 3309867) (lf 14898937868) (lf 872488965)) (node (lf 8412526040113757855906) (lf 1008911878976176192) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729259987013) (lf 8412580081105698816040) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835670185) (lf 16576937996) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 11745353871) (lf 3375461) (lf 8560172037099036901396) (lf 11745353871)) (node (lf 4362461225) (lf 139654084452478) (lf 4362461225) (lf 4362461225)) (node (lf 990909030104334484) (lf 1135012670757371968) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1144046262788341934) (lf 98417297588260) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1677893641) (lf 1116999920173121560) (lf 130852890460196) (lf 1677893641)) (node (lf 12953526425) (lf 1080989265095852056) (lf 12953526425) (lf 12953526425)) (node (lf 1135028616763703452) (lf 7822320312737077985344) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1121531563521933496) (lf 1071984266676387944) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6375596047) (lf 95669055479854) (lf 130856648556636) (lf 6375596047)) (node (lf 8523341883) (lf 1080973872201269276) (lf 8523341883) (lf 8523341883)) (node (lf 130307766132933) (lf 9372081019704308629600) (lf 130307766132933) (lf 130307766132933)) (node (lf 70927023808609) (lf 130851011411976) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 882795696851320965) (lf 3473719) (lf 5682263785514463297550) (lf 882795696851320965)) (node (lf 11745419399) (lf 1026930679290298440) (lf 11745419399) (lf 11745419399)) (node (lf 876623) (lf 8412724196293774934056) (lf 876623) (lf 876623)) (node (lf 16040960235) (lf 98415821193230) (lf 16040960235) (lf 16040960235))) (node (node (lf 29138736029715) (lf 3211631) (lf 1044916486001197076) (lf 29138736029715)) (node (lf 1482805) (lf 774706007527112728) (lf 1482805) (lf 1482805)) (node (lf 1108007568553951382) (lf 131956429127776) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2007219) (lf 999906881429028932) (lf 2007219) (lf 2007219))) (node (node (lf 10404368998033204142098) (lf 878307490923020316) (lf 122058407919676) (lf 10404368998033204142098)) (node (lf 1126004372998078618) (lf 6420223628153316507676) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025162911) (lf 9150593972437638709312) (lf 123710025162911) (lf 123710025162911)) (node (lf 17114816699) (lf 6936615357632695353352) (lf 17114816699) (lf 17114816699))) (node (node (lf 6509813789) (lf 126456924831846) (lf 1062970466929311836) (lf 6509813789)) (node (lf 532543) (lf 1080990364875931676) (lf 532543) (lf 532543)) (node (lf 61029942616135) (lf 806222407751811080) (lf 61029942616135) (lf 61029942616135)) (node (lf 3318163) (lf 9529573388) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355901063) (lf 3162439) (lf 8560172033800502018062) (lf 13355901063)) (node (lf 128105521160357) (lf 1026938375871692886) (lf 128105521160357) (lf 128105521160357)) (node (lf 1843401) (lf 1135039058768003112) (lf 1843401) (lf 1843401)) (node (lf 139104127639781) (lf 1112519959777230868) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 99516339658901) (lf 3539321) (lf 8707745992987516633114) (lf 99516339658901)) (node (lf 93696104730989123072213014) (lf 954857689203769368) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846135515) (lf 8265006131814288850990) (lf 16846135515) (lf 16846135515)) (node (lf 8121131061) (lf 108863664685126) (lf 8121131061) (lf 8121131061))) (node (node (lf 4093878299) (lf 1135014318951071772) (lf 127556503011396) (lf 4093878299)) (node (lf 106115557187765) (lf 864785696924631068) (lf 106115557187765) (lf 106115557187765)) (node (lf 15101321437) (lf 9150593976835685220424) (lf 15101321437) (lf 15101321437)) (node (lf 114852675792886373586534460) (lf 666607520231620616) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6644080675) (lf 1026916381881040942) (lf 6644080675) (lf 6644080675)) (node (lf 1630403) (lf 1008900885134966814) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 990890333439754248) (lf 1908841) (lf 1908841)) (node (lf 3162383) (lf 10334978060) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 155653) (lf 3326223) (lf 84670985486348) (lf 155653)) (node (lf 15235080355) (lf 1116999921649516590) (lf 15235080355) (lf 15235080355)) (node (lf 11953868501719538221060) (lf 8265006123018195828766) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 66527500754985) (lf 1044909888327450632) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9740061028098481635332) (lf 3162443) (lf 8560181040999756775438) (lf 9740061028098481635332)) (node (lf 1044936279962468488) (lf 1026943873429831776) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 6107603027) (lf 864786797510000686) (lf 6107603027) (lf 6107603027)) (node (lf 139104396091565) (lf 846775146571595802) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 117108525670533) (lf 3416479) (lf 120956614574106) (lf 117108525670533)) (node (lf 2023609) (lf 1116987275789402136) (lf 2023609) (lf 2023609)) (node (lf 14698569883) (lf 8412616113201252728878) (lf 14698569883) (lf 14698569883)) (node (lf 7852564533) (lf 14899634270) (lf 7852564533) (lf 7852564533))) (node (node (lf 33537051025421) (lf 783713205909569566) (lf 8560280149878373056580) (lf 33537051025421)) (node (lf 103916399665309) (lf 1026915283510263836) (lf 103916399665309) (lf 103916399665309)) (node (lf 15504023779) (lf 9150611991234194735176) (lf 15504023779) (lf 15504023779)) (node (lf 139104664527037) (lf 8781343808202534502408) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1204359) (lf 3178789) (lf 999906875724562444) (lf 1204359)) (node (lf 125906229436579) (lf 900827140340645946) (lf 125906229436579) (lf 125906229436579)) (node (lf 98530627489893313900199942) (lf 1144008874627416104) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835915945) (lf 417804) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 17985282052) (lf 3195229) (lf 693635715065659412) (lf 17985282052)) (node (lf 909359) (lf 1135032463510175844) (lf 909359) (lf 909359)) (node (lf 12544308438262509879316) (lf 864793394579767354) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132507192090799) (lf 135800021843994) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10671562903) (lf 878300893584719896) (lf 8707745998485074772004) (lf 10671562903)) (node (lf 4362543145) (lf 1080969473886257176) (lf 4362543145) (lf 4362543145)) (node (lf 123709890977949) (lf 1080969475765305396) (lf 123709890977949) (lf 123709890977949)) (node (lf 2040055) (lf 1112516666074136668) (lf 2040055) (lf 2040055))) (node (node (lf 121508719730837) (lf 878307491728326696) (lf 8560280150977884684358) (lf 121508719730837)) (node (lf 9298023808194401697964) (lf 9297996768450533867548) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 107598678076773038304280612) (lf 9372081013107238862932) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 140204578824383) (lf 8560172030501967134728) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 2483134469) (lf 3309873) (lf 1044956066809085964) (lf 2483134469)) (node (lf 1368103) (lf 131954281373760) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 8265042157312772997160) (lf 13490512069) (lf 13490512069)) (node (lf 9150666052579047833768) (lf 9529876494) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1543675923) (lf 3408231) (lf 891794098670321684) (lf 1543675923)) (node (lf 167130062766120) (lf 1144052856904466556) (lf 167130062766120) (lf 167130062766120)) (node (lf 1761367) (lf 131954818515016) (lf 1761367) (lf 1761367)) (node (lf 16175177961) (lf 999902477677985843) (lf 16175177961) (lf 16175177961))) (node (node (lf 828746454143238280) (lf 756690508633669660) (lf 999889285820432420) (lf 828746454143238280)) (node (lf 1531963) (lf 1144046256949018648) (lf 1531963) (lf 1531963)) (node (lf 53332690001951) (lf 1080973874617188416) (lf 53332690001951) (lf 53332690001951)) (node (lf 8389615723) (lf 129754385612908) (lf 8389615723) (lf 8389615723))) (node (node (lf 122606218076303) (lf 105564660129856) (lf 14899216478) (lf 122606218076303)) (node (lf 12953575599) (lf 9371909845535072895004) (lf 12953575599) (lf 12953575599)) (node (lf 134706081079493) (lf 1144046262049292388) (lf 134706081079493) (lf 134706081079493)) (node (lf 70926889394241) (lf 8560289124092278980616) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1543626759) (lf 3178813) (lf 8707529813608332689422) (lf 1543626759)) (node (lf 2751782921) (lf 1135017070347386952) (lf 2751782921) (lf 2751782921)) (node (lf 1925339) (lf 9371954888128416448552) (lf 1925339) (lf 1925339)) (node (lf 1126030764565946594) (lf 1112496870032703508) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 46732801187861) (lf 3359091) (lf 8117306067439661121562) (lf 46732801187861)) (node (lf 103916265447573) (lf 774711505085333528) (lf 103916265447573) (lf 103916265447573)) (node (lf 6376104027) (lf 1135032461966671972) (lf 6376104027) (lf 6376104027)) (node (lf 2056419) (lf 107764153057348) (lf 2056419) (lf 2056419))) (node (node (lf 102815008792731) (lf 963877533110681628) (lf 8560280145480326545468) (lf 102815008792731)) (node (lf 33539064504349) (lf 7822176177757792567324) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202699579551) (lf 9371972915721065496640) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926889607277) (lf 5682263782215928414216) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 6509797401) (lf 138550008963196) (lf 6509797401) (lf 6509797401)) (node (lf 1056833) (lf 9298275991627431346204) (lf 1056833) (lf 1056833)) (node (lf 131407277777095) (lf 806229004821676040) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211529) (lf 891794094777597964) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 286727) (lf 3277077) (lf 999889283538255884) (lf 286727)) (node (lf 55528894308389) (lf 878304193998700596) (lf 55528894308389) (lf 55528894308389)) (node (lf 117111478853765) (lf 1080987066475216926) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731139051561) (lf 1071955126732570632) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 9740205152083657170950) (lf 3293515) (lf 129751902421006) (lf 9740205152083657170950)) (node (lf 163834346553390) (lf 1117015862219309152) (lf 163834346553390) (lf 163834346553390)) (node (lf 14698602707) (lf 1026916384095633454) (lf 14698602707) (lf 14698602707)) (node (lf 1135039063399415980) (lf 12013748250) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 7822122132367603810436) (lf 3359103) (lf 130852219371546) (lf 7822122132367603810436)) (node (lf 1564839) (lf 7822203197156533583896) (lf 1564839) (lf 1564839)) (node (lf 68725718605909) (lf 9298059828740921819182) (lf 68725718605909) (lf 68725718605909)) (node (lf 16712114389) (lf 15570231400) (lf 16712114389) (lf 16712114389))) (node (node (lf 4093878293) (lf 864777999202385950) (lf 8560289157077627813956) (lf 4093878293)) (node (lf 139100906021021) (lf 1144008873822109724) (lf 139100906021021) (lf 139100906021021)) (node (lf 15504007331) (lf 9371981927318366765128) (lf 15504007331) (lf 15504007331)) (node (lf 1139548161054703804) (lf 8117306057544056471560) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1335435) (lf 3326245) (lf 107760730013708) (lf 1335435)) (node (lf 99517145063557) (lf 131953878720570) (lf 99517145063557) (lf 99517145063557)) (node (lf 127008023044231) (lf 1080959579355201576) (lf 127008023044231) (lf 127008023044231)) (node (lf 132506789388457) (lf 135804450734092) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1215997190170861574) (lf 3342685) (lf 7231970434992514236436) (lf 1215997190170861574)) (node (lf 131403384938639) (lf 1117019164512288870) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510330785941) (lf 1116994973712973882) (lf 121510330785941) (lf 121510330785941)) (node (lf 140203773485287) (lf 891811143516471332) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14429642899) (lf 900827138058944536) (lf 8117459195324550135844) (lf 14429642899)) (node (lf 8120639529) (lf 1080973871932833816) (lf 8120639529) (lf 8120639529)) (node (lf 139103322218709) (lf 7379562422871689527354) (lf 139103322218709) (lf 139103322218709)) (node (lf 2039929) (lf 120958292590684) (lf 2039929) (lf 2039929))) (node (node (lf 120958896808084) (lf 1026913083346157608) (lf 8560289158177139441734) (lf 120958896808084)) (node (lf 9298023808193998979228) (lf 8412580074508629049372) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 130307766132963) (lf 9298185957018279116896) (lf 130307766132963) (lf 130307766132963)) (node (lf 1148555360443678910) (lf 8191246156226359771144) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 4630814725) (lf 3424565) (lf 1044957166320730124) (lf 4630814725)) (node (lf 6912598055) (lf 1135012668542779456) (lf 6912598055) (lf 6912598055)) (node (lf 128106595147913) (lf 9150485872852442087464) (lf 128106595147913) (lf 128106595147913)) (node (lf 8255283307) (lf 990890333842407438) (lf 8255283307) (lf 8255283307))) (node (node (lf 82814444134824463330082835) (lf 3178861) (lf 129752305074196) (lf 82814444134824463330082835)) (node (lf 483379) (lf 6862891440528599253016) (lf 483379) (lf 483379)) (node (lf 12618104422856248672278) (lf 1026937274816561236) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 958547) (lf 1071960077420576828) (lf 958547) (lf 958547))) (node (node (lf 101165338624136) (lf 107213927710748) (lf 107764756545596) (lf 101165338624136)) (node (lf 94905178124558541550665754) (lf 6862900449926877265948) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105785658228184424664186958) (lf 8265096213702441074752) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8255135803) (lf 891787497707765768) (lf 8255135803) (lf 8255135803))) (node (node (lf 855771350710796430) (lf 116561320181844) (lf 130857722298476) (lf 855771350710796430)) (node (lf 12819325087) (lf 9298167905236374257692) (lf 12819325087) (lf 12819325087)) (node (lf 9003074085041039229124) (lf 1144046262183510118) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162371) (lf 8707908112678497615880) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597689991) (lf 3547567) (lf 8559982882616152113166) (lf 9597689991)) (node (lf 3825541129) (lf 1008922877850550356) (lf 3825541129) (lf 3825541129)) (node (lf 6375989319) (lf 9298185926231953539112) (lf 6375989319) (lf 6375989319)) (node (lf 200118431989860) (lf 16577101844) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 83418980840616371656237060) (lf 3539315) (lf 7305757414586021543962) (lf 83418980840616371656237060)) (node (lf 134702859460757) (lf 8412471985918548705304) (lf 134702859460757) (lf 134702859460757)) (node (lf 6376087635) (lf 138554572636284) (lf 6376087635) (lf 6376087635)) (node (lf 1859763) (lf 13288529990) (lf 1859763) (lf 1859763))) (node (node (lf 8043492070650799079562) (lf 1026927927893983260) (lf 8191246189211708604484) (lf 8043492070650799079562)) (node (lf 68723839311925) (lf 1080956280014962716) (lf 68723839311925) (lf 68723839311925)) (node (lf 1144037465621446814) (lf 1135039060378615872) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 70926889361469) (lf 7305577260705321746440) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1297089471254331416) (lf 878304193596047406) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 12953567420) (lf 7084306415907579953182) (lf 12953567420) (lf 12953567420)) (node (lf 127008828350631) (lf 846751500763291656) (lf 127008828350631) (lf 127008828350631)) (node (lf 3326217) (lf 1044916484389896204) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548899) (lf 3195163) (lf 90168543707148) (lf 548899)) (node (lf 10773348921001831055364) (lf 1026919680415924276) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1026930679425286276) (lf 864785697729937448) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789404901) (lf 135799618306060) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 92919001325703) (lf 3473749) (lf 8781695092272004923406) (lf 92919001325703)) (node (lf 12617883812) (lf 1144037459983581280) (lf 12617883812) (lf 12617883812)) (node (lf 1744981) (lf 1135002775152721966) (lf 1744981) (lf 1744981)) (node (lf 69826438291503) (lf 1044919782925033498) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7822230220957885309060) (lf 3277185) (lf 990876589007536154) (lf 7822230220957885309060)) (node (lf 2023591) (lf 1080962876816392216) (lf 2023591) (lf 2023591)) (node (lf 68725718556701) (lf 9150593962542034059310) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980549813) (lf 15973376110) (lf 16980549813) (lf 16980549813))) (node (node (lf 6241624093) (lf 1008893187278503966) (lf 1044942874280263748) (lf 6241624093)) (node (lf 106115557073053) (lf 7084360458003596869660) (lf 106115557073053) (lf 106115557073053)) (node (lf 59930162520133) (lf 9298276015816687157320) (lf 59930162520133) (lf 59930162520133)) (node (lf 1139544861982818492) (lf 7305757404690416893960) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 1597603) (lf 3162411) (lf 1071965570347876364) (lf 1597603)) (node (lf 125906229502117) (lf 900827140743299136) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466154191170060422) (lf 8264979106917989695528) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803273) (lf 129754385448972) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9961593105864873598982) (lf 3318163) (lf 7305793440084505690132) (lf 9961593105864873598982)) (node (lf 130853629116558) (lf 136355549569144) (lf 130853629116558) (lf 130853629116558)) (node (lf 134705007206549) (lf 1008911881190768704) (lf 134705007206549) (lf 134705007206549)) (node (lf 1144046262788374758) (lf 1062947929356861476) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1253401) (lf 1026927927625547800) (lf 122056797306916) (lf 1253401)) (node (lf 12416622745) (lf 9150593950447406153752) (lf 12416622745) (lf 12416622745)) (node (lf 1135030266232520916) (lf 8486511182484352008250) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 13872528070710259417144) (lf 1062971569863491678) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 4228112411) (lf 1116999921246863400) (lf 122060555403356) (lf 4228112411)) (node (lf 8523358271) (lf 9371810766343270563868) (lf 8523358271) (lf 8523358271)) (node (lf 130307497681061) (lf 1144046261780856928) (lf 130307497681061) (lf 130307497681061)) (node (lf 70927023841401) (lf 122054918258696) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 11074183301) (lf 3359031) (lf 127551939608588) (lf 11074183301)) (node (lf 15503532199) (lf 954873085252239432) (lf 15503532199) (lf 15503532199)) (node (lf 15638012041) (lf 1080980470076440616) (lf 15638012041) (lf 15638012041)) (node (lf 909419) (lf 1112516660839645198) (lf 909419) (lf 909419))) (node (node (lf 14161240211) (lf 3309933) (lf 8707854076080038838292) (lf 14161240211)) (node (lf 1532083) (lf 8264843990133075312664) (lf 1532083) (lf 1532083)) (node (lf 118211661586583) (lf 1144031964640034902) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056437) (lf 13154312260) (lf 2056437) (lf 2056437))) (node (node (lf 32437673615379) (lf 837755301926486044) (lf 882808889648119868) (lf 32437673615379)) (node (lf 1126004373065261234) (lf 1080950782456741916) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 140202833862875) (lf 9298122889031309770816) (lf 140202833862875) (lf 140202833862875)) (node (lf 16980598971) (lf 1044909887320064008) (lf 16980598971) (lf 16980598971))) (node (node (lf 999903581552427150) (lf 125355869429860) (lf 8781695135152958406748) (lf 999903581552427150)) (node (lf 17114325151) (lf 9150611967044938924060) (lf 17114325151) (lf 17114325151)) (node (lf 9003074083391570215076) (lf 9372081032898448162936) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227907) (lf 1062924287440945160) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10134610055) (lf 3260741) (lf 7231970431693979353102) (lf 10134610055)) (node (lf 92919941079177) (lf 1117009268907638868) (lf 92919941079177) (lf 92919941079177)) (node (lf 6375989263) (lf 9298194933431208296488) (lf 6375989263) (lf 6375989263)) (node (lf 132507057873125) (lf 1062930883168067604) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 117108525670547) (lf 3424633) (lf 107762474844186) (lf 117108525670547)) (node (lf 9002857885867424759956) (lf 810742501127651352) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8255135771) (lf 1144052855360962684) (lf 8255135771) (lf 8255135771)) (node (lf 8389599349) (lf 1044943977214443590) (lf 8389599349) (lf 8389599349))) (node (node (lf 1286173) (lf 1116978478823964700) (lf 891820486949388356) (lf 1286173)) (node (lf 11658900736126696767540) (lf 783720903631814684) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 6510338141) (lf 9372081002112122585152) (lf 6510338141) (lf 6510338141)) (node (lf 114852675792889672658288700) (lf 8559955857719852957704) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1335331) (lf 954870335063883822) (lf 1335331) (lf 1335331)) (node (lf 565315) (lf 837764099294576670) (lf 565315) (lf 565315)) (node (lf 9076843046387410583718) (lf 12013600776) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260685) (lf 846761396367736844) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1204357) (lf 3326235) (lf 1044938474622779404) (lf 1204357)) (node (lf 99517145063587) (lf 1135014320561684532) (lf 99517145063587) (lf 99517145063587)) (node (lf 56630151028807) (lf 1026915284315570216) (lf 56630151028807) (lf 56630151028807)) (node (lf 136905372803303) (lf 107764152565772) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7379454317793297612932) (lf 3424599) (lf 7231817312605183361044) (lf 7379454317793297612932)) (node (lf 1433647) (lf 131956697751652) (lf 1433647) (lf 1433647)) (node (lf 51132995510293) (lf 900818893063913524) (lf 51132995510293) (lf 51132995510293)) (node (lf 13503584176538449985582) (lf 1062934182441615386) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 5838675991) (lf 878287699444989976) (lf 7305793448880598712356) (lf 5838675991)) (node (lf 4362543157) (lf 7379562404179991855128) (lf 4362543157) (lf 4362543157)) (node (lf 12839492372788973043740) (lf 9150620984139798331438) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 991351) (lf 1048695) (lf 991351) (lf 991351))) (node (node (lf 51131384569869) (lf 107213927809064) (lf 127556637229126) (lf 51131384569869)) (node (lf 139100905971885) (lf 7084387479601361141788) (lf 139100905971885) (lf 139100905971885)) (node (lf 57731139018789) (lf 9298167936022699835476) (lf 57731139018789) (lf 57731139018789)) (node (lf 115457138711704186634747966) (lf 8781496930589865377800) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1409359877) (lf 3326251) (lf 15570108428) (lf 1409359877)) (node (lf 8412490009117514285188) (lf 1008913531800387648) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 40136939708425) (lf 1080969474959999016) (lf 40136939708425) (lf 40136939708425)) (node (lf 9150666052579048063176) (lf 806225706689396750) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 783713206178758790) (lf 3391845) (lf 8707745989688981749780) (lf 783713206178758790)) (node (lf 167130062766120) (lf 1135043454868357240) (lf 167130062766120) (lf 167130062766120)) (node (lf 1098999269653364884) (lf 1144019870012129344) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1144045712696983726) (lf 891816085010481203) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3825410069) (lf 1135014318682636312) (lf 11006902308) (lf 3825410069)) (node (lf 16711688377) (lf 9150611964845915668504) (lf 16711688377) (lf 16711688377)) (node (lf 1135030266232471708) (lf 7896107289032050409536) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 136905708437688) (lf 127555362357352) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 6375858207) (lf 107214062059566) (lf 14764998748) (lf 6375858207)) (node (lf 4228243487) (lf 9150485866255372320796) (lf 4228243487) (lf 4228243487)) (node (lf 130307766132901) (lf 1080990369707769956) (lf 130307766132901) (lf 130307766132901)) (node (lf 70927023808577) (lf 9127854088) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1105927) (lf 3522871) (lf 6051198666989325418510) (lf 1105927)) (node (lf 15503581351) (lf 1035937878545055816) (lf 15503581351) (lf 15503581351)) (node (lf 876635) (lf 8486511172588747358248) (lf 876635) (lf 876635)) (node (lf 15906726115) (lf 738671706172063764) (lf 15906726115) (lf 15906726115))) (node (node (lf 46730922074131) (lf 3285391) (lf 1062930884510711828) (lf 46730922074131)) (node (lf 93091568025198314593337380) (lf 6862900447727854010392) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108003719927611542) (lf 1135030262943416416) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056439) (lf 1044942877702815812) (lf 2056439) (lf 2056439))) (node (node (lf 10404369013426501156891) (lf 900805696709787676) (lf 127555966140476) (lf 10404369013426501156891)) (node (lf 1548349) (lf 6641584557038233780252) (lf 1548349) (lf 1548349)) (node (lf 140202833862815) (lf 9298167925027583557696) (lf 140202833862815) (lf 140202833862815)) (node (lf 16846250171) (lf 78074452492296) (lf 16846250171) (lf 16846250171))) (node (node (lf 4362330137) (lf 16107536523) (lf 1071977666184069212) (lf 4362330137)) (node (lf 532541) (lf 9150620974244193681436) (lf 532541) (lf 532541)) (node (lf 108203214782563847118798886) (lf 666607515064238088) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326211) (lf 78073915621388) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13356032135) (lf 3211591) (lf 8707745986390446866446) (lf 13356032135)) (node (lf 128104447385737) (lf 131955758227542) (lf 128104447385737) (lf 128104447385737)) (node (lf 1974473) (lf 1144046258022760488) (lf 1974473) (lf 1974473)) (node (lf 130307900350637) (lf 98416223846420) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 99516071190661) (lf 3187075) (lf 882790197950447642) (lf 99516071190661)) (node (lf 1515699) (lf 963864888458526744) (lf 1515699) (lf 1515699)) (node (lf 14832853147) (lf 1080969475362652206) (lf 14832853147) (lf 14832853147)) (node (lf 8389566565) (lf 14764703795) (lf 8389566565) (lf 8389566565))) (node (node (lf 6241361947) (lf 1144000076588236828) (lf 129755526299716) (lf 6241361947)) (node (lf 106115557187757) (lf 900814493943660572) (lf 106115557187757) (lf 106115557187757)) (node (lf 15101313244) (lf 9298167929425630068808) (lf 15101313244) (lf 15101313244)) (node (lf 139105067180253) (lf 84671522357256) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 319523) (lf 1026927929101942830) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 1026915283644481566) (lf 1728707) (lf 1728707)) (node (lf 66527500755045) (lf 999873890375589896) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211535) (lf 990876586591076364) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 286725) (lf 3391763) (lf 882795691481792524) (lf 286725)) (node (lf 1017911383462019235) (lf 1135014320159031342) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 11953940559313576148996) (lf 1080969474288910366) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 57731273269289) (lf 1112516660436992008) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 9740205143286557491204) (lf 3195211) (lf 120955809267726) (lf 9740205143286557491204)) (node (lf 1044936279962452104) (lf 1035951072684589152) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14430150867) (lf 900815594529030190) (lf 14430150867) (lf 14430150867)) (node (lf 139104127590573) (lf 882803943590625306) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117110136348821) (lf 3441021) (lf 122056126218266) (lf 117110136348821)) (node (lf 1564851) (lf 1135001674298916888) (lf 1564851) (lf 1564851)) (node (lf 16846119067) (lf 8486403089496225153070) (lf 16846119067) (lf 16846119067)) (node (lf 7852433461) (lf 16577708126) (lf 7852433461) (lf 7852433461))) (node (node (lf 51129237069837) (lf 878297595452440606) (lf 8707854102468317904964) (lf 51129237069837)) (node (lf 139100906021045) (lf 131952939335708) (lf 139100906021045) (lf 139100906021045)) (node (lf 15772459235) (lf 9371972920119112007752) (lf 15772459235) (lf 15772459235)) (node (lf 139104664395965) (lf 693629117995892744) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1335431) (lf 3195173) (lf 1044942872669356044) (lf 1335431)) (node (lf 99517413531813) (lf 954870335869190202) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217785703672605851654) (lf 7084333443002902364200) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608430249) (lf 1466380) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 17985404941) (lf 3244381) (lf 7231862348601457147924) (lf 17985404941)) (node (lf 7449468943) (lf 1144039659006836836) (lf 7449468943) (lf 7449468943)) (node (lf 12544308434414017740820) (lf 954865387127341114) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 140203907735783) (lf 846766893926080548) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10268893319) (lf 878304192119652376) (lf 8781532974780047196196) (lf 10268893319)) (node (lf 4362543129) (lf 9298023787849274884120) (lf 4362543129) (lf 4362543129)) (node (lf 139103053766869) (lf 9371846808334429126708) (lf 139103053766869) (lf 139103053766869)) (node (lf 2089207) (lf 1071977664975962163) (lf 2089207) (lf 2089207))) (node (node (lf 103364630364308) (lf 900827139132686376) (lf 8707854103567829532742) (lf 103364630364308)) (node (lf 9298023808194401697948) (lf 7379562406379015110684) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 107598382910851810972958756) (lf 1080987070233313366) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 140204578693311) (lf 8781532959386884407304) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 4630618117) (lf 3326257) (lf 1062970465587003404) (lf 4630618117)) (node (lf 3154452519) (lf 131954483134528) (lf 3154452519) (lf 3154452519)) (node (lf 110514274869385) (lf 8412616109902717845544) (lf 110514274869385) (lf 110514274869385)) (node (lf 9150666052578913616040) (lf 12013649934) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1812111379) (lf 3457383) (lf 120956211920916) (lf 1812111379)) (node (lf 20401618984) (lf 5829873772398985314328) (lf 20401618984) (lf 20401618984)) (node (lf 52232641470535) (lf 1135017068803883080) (lf 52232641470535) (lf 52232641470535)) (node (lf 132507124990184) (lf 1044938474622779443) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 84122707067016) (lf 878294296783290396) (lf 8781713118765142343716) (lf 84122707067016)) (node (lf 4094124059) (lf 9298275989428408090648) (lf 4094124059) (lf 4094124059)) (node (lf 69825498701855) (lf 9150485886046581620800) (lf 69825498701855) (lf 69825498701855)) (node (lf 8389615675) (lf 130853897240686) (lf 8389615675) (lf 8389615675))) (node (node (lf 122608365592731) (lf 107215270019136) (lf 129757942218856) (lf 122608365592731)) (node (lf 12953575583) (lf 8412724189696705167388) (lf 12953575583) (lf 12953575583)) (node (lf 134706081079461) (lf 9372081021903331885156) (lf 134706081079461) (lf 134706081079461)) (node (lf 70926620958785) (lf 8707863076682223829000) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 2617368583) (lf 3277117) (lf 666610818766503950) (lf 2617368583)) (node (lf 2751766537) (lf 1144024265844047944) (lf 2751766537) (lf 2751766537)) (node (lf 1794187) (lf 8486529186987256873000) (lf 1794187) (lf 1794187)) (node (lf 1941613) (lf 1112497969544347668) (lf 1941613) (lf 1941613))) (node (node (lf 83417800140907063963435012) (lf 3391859) (lf 8707601877799440515098) (lf 83417800140907063963435012)) (node (lf 101716973625493) (lf 7084306412609045069848) (lf 101716973625493) (lf 101716973625493)) (node (lf 6241869907) (lf 1144039661221429348) (lf 6241869907) (lf 6241869907)) (node (lf 2056403) (lf 135802840416324) (lf 2056403) (lf 2056403))) (node (node (lf 120407194837147) (lf 1008892087766876188) (lf 8781641074365243818044) (lf 120407194837147)) (node (lf 68723570860085) (lf 8264898035527627112476) (lf 68723570860085) (lf 68723570860085)) (node (lf 1144037465621479638) (lf 1080990367291850816) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 70926889558125) (lf 6051198663690790535176) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6510092317) (lf 138551552737404) (lf 6510092317) (lf 6510092317)) (node (lf 106115624304824) (lf 9372062967922403770396) (lf 106115624304824) (lf 106115624304824)) (node (lf 131407277777063) (lf 738665109102297096) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227913) (lf 9932275724) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548871) (lf 3227927) (lf 1044925280483049484) (lf 548871)) (node (lf 55528894275589) (lf 878307492533633076) (lf 55528894275589) (lf 55528894275589)) (node (lf 125907571875973) (lf 783720904437121064) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500509225) (lf 98415418540040) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9740205152083657170948) (lf 3342667) (lf 130851414065166) (lf 9740205152083657170948)) (node (lf 163834346553378) (lf 1117015865977405536) (lf 163834346553378) (lf 163834346553378)) (node (lf 14430134419) (lf 1035923583350390830) (lf 14430134419) (lf 14430134419)) (node (lf 1135037413930598572) (lf 10335739930) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7822230220957885309074) (lf 3383707) (lf 10335813658) (lf 7822230220957885309074)) (node (lf 1564823) (lf 8264925054926368129048) (lf 1564823) (lf 1564823)) (node (lf 68725987057749) (lf 9371846805035894243374) (lf 68725987057749) (lf 68725987057749)) (node (lf 16712114357) (lf 16577790056) (lf 16712114357) (lf 16712114357))) (node (node (lf 6241361941) (lf 878307491057238046) (lf 8707863109667572662340) (lf 6241361941)) (node (lf 106115557138605) (lf 8264925057125391384604) (lf 106115557138605) (lf 106115557138605)) (node (lf 15772442787) (lf 1117024662405972040) (lf 15772442787) (lf 15772442787)) (node (lf 1139548161054572732) (lf 8191093033839028895752) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1597579) (lf 3375401) (lf 13288128524) (lf 1597579)) (node (lf 125906229469349) (lf 131954483085370) (lf 125906229469349) (lf 125906229469349)) (node (lf 1035945575462789314) (lf 9150368779262130241576) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 136904835899593) (lf 122057803939852) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1216014782356905990) (lf 3162463) (lf 103364025614356) (lf 1216014782356905990)) (node (lf 131404458745999) (lf 1135033563021803622) (lf 131404458745999) (lf 131404458745999)) (node (lf 117112149942421) (lf 1135009372222488634) (lf 117112149942421) (lf 117112149942421)) (node (lf 131407411994799) (lf 12013830180) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10671546503) (lf 954870333587488792) (lf 8781541981979301953572) (lf 10671546503)) (node (lf 8120639513) (lf 9371846792941266337816) (lf 8120639513) (lf 8120639513)) (node (lf 123709890928797) (lf 1080969476167958586) (lf 123709890928797) (lf 123709890928797)) (node (lf 113643749955258445950943288) (lf 120954869964892) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1302559) (lf 1026927928699289640) (lf 8707863110767084290118) (lf 1302559)) (node (lf 4362592315) (lf 1080969474154692636) (lf 4362592315) (lf 4362592315)) (node (lf 128108474425541) (lf 1080990369439334496) (lf 128108474425541) (lf 128108474425541)) (node (lf 1148555360443547838) (lf 8781541966586139164680) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 10000343173) (lf 3473717) (lf 1071978764487606284) (lf 10000343173)) (node (lf 11342766243) (lf 1135014321366990912) (lf 11342766243) (lf 11342766243)) (node (lf 15638012101) (lf 9298059825442386935848) (lf 15638012101) (lf 15638012101)) (node (lf 893035) (lf 999897533097164814) (lf 893035) (lf 893035))) (node (node (lf 10134659219) (lf 3195245) (lf 130851816718356) (lf 10134659219)) (node (lf 417827) (lf 7084252369413516525592) (lf 417827) (lf 417827)) (node (lf 12618104422856248573974) (lf 1135023665873649748) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 811091) (lf 891820490371940420) (lf 811091) (lf 811091))) (node (node (lf 1269787) (lf 783712106397941788) (lf 8117450201319434911804) (lf 1269787)) (node (lf 138001528627387) (lf 7084261378811794538524) (lf 138001528627387) (lf 138001528627387)) (node (lf 105784551419033653416149022) (lf 9298113881832055013440) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 17114833147) (lf 9126903816) (lf 17114833147) (lf 17114833147))) (node (node (lf 999886538786652302) (lf 117659288035414) (lf 15838740588) (lf 999886538786652302)) (node (lf 17114325179) (lf 9371954881531346681884) (lf 17114325179) (lf 17114325179)) (node (lf 9003074085041039229092) (lf 1135043461646352504) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3187075) (lf 8781695088973470040072) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134560903) (lf 3178821) (lf 693632416530776078) (lf 10134560903)) (node (lf 7046897705) (lf 1026937276360065108) (lf 7046897705) (lf 7046897705)) (node (lf 7449731143) (lf 9371972902526925963304) (lf 7449731143) (lf 7449731143)) (node (lf 200119438647402) (lf 990873288056397844) (lf 200119438647402) (lf 200119438647402))) (node (node (lf 86321931657363) (lf 3252619) (lf 103364428267546) (lf 86321931657363)) (node (lf 134702322458773) (lf 8486258962213521129496) (lf 134702322458773) (lf 134702322458773)) (node (lf 8255168603) (lf 139654084264062) (lf 8255168603) (lf 8255168603)) (node (lf 1728691) (lf 16577511494) (lf 1728691) (lf 1728691))) (node (node (lf 8043618172539944263818) (lf 1035935127148740636) (lf 8560181070686570725444) (lf 8043618172539944263818)) (node (lf 68723839311901) (lf 9150341751067296202780) (lf 68723839311901) (lf 68723839311901)) (node (lf 1144036915530088606) (lf 1144046259633373248) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 68726792364093) (lf 81372987424776) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1297089473536049180) (lf 878307492130979886) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 12953567416) (lf 7379454321087469649950) (lf 12953567416) (lf 12953567416)) (node (lf 131407143297191) (lf 846775145363636232) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178765) (lf 1062930883167813644) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 9518817198302440767492) (lf 3244315) (lf 882808885621522444) (lf 9518817198302440767492)) (node (lf 10773348927598900822020) (lf 1026927929504596020) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412670170696942895236) (lf 900814494748966952) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835916005) (lf 98416625664012) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11342651529) (lf 3490133) (lf 1044913187466313742) (lf 11342651529)) (node (lf 15839109284) (lf 1144037463741677664) (lf 15839109284) (lf 15839109284)) (node (lf 51132995625029) (lf 1144009974407479342) (lf 51132995625029) (lf 51132995625029)) (node (lf 13503584176538450182222) (lf 1044933530176258074) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1237015) (lf 3309953) (lf 8707908122574102265882) (lf 1237015)) (node (lf 2023575) (lf 8264979098121896673304) (lf 2023575) (lf 2023575)) (node (lf 12839492374438441861204) (lf 8486529190285791756334) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16443547861) (lf 16577839214) (lf 16443547861) (lf 16443547861))) (node (node (lf 33537050976269) (lf 131951999672350) (lf 1071964472044535876) (lf 33537050976269)) (node (lf 139101174472877) (lf 1080962877084827676) (lf 139101174472877) (lf 139101174472877)) (node (lf 55531981545509) (lf 9372062992111659581512) (lf 55531981545509) (lf 55531981545509)) (node (lf 2089087) (lf 103363220307976) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7158066364012550996100) (lf 3195179) (lf 108860241657868) (lf 7158066364012550996100)) (node (lf 125906229436549) (lf 954870336271843392) (lf 125906229436549) (lf 125906229436549)) (node (lf 1035945575395639430) (lf 7379562412976084877352) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136905372803241) (lf 130853897093132) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10671480967) (lf 3342687) (lf 107762072190996) (lf 10671480967)) (node (lf 130854635823246) (lf 138554572365948) (lf 130854635823246) (lf 130854635823246)) (node (lf 134704470204565) (lf 131954281644096) (lf 134704470204565) (lf 134704470204565)) (node (lf 1080995317913796782) (lf 1071946878650048548) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1677910037) (lf 131951597019160) (lf 127554355527716) (lf 1677910037)) (node (lf 16711622837) (lf 9298167903037351002136) (lf 16711622837) (lf 16711622837)) (node (lf 1008927827197329564) (lf 1080987068354265146) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 136905641238713) (lf 1071978769118249054) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6375596059) (lf 1135014319756378152) (lf 127558113624156) (lf 6375596059)) (node (lf 4228341807) (lf 8412616103305648078876) (lf 4228341807) (lf 4228341807)) (node (lf 125909316706469) (lf 9298276029010826690656) (lf 125909316706469) (lf 125909316706469)) (node (lf 70927023841377) (lf 127552476479496) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 13221666949) (lf 3408183) (lf 1071986461069115404) (lf 13221666949)) (node (lf 11745419427) (lf 963880284506996808) (lf 11745419427) (lf 11745419427)) (node (lf 1044945627757707400) (lf 9298113868637915480104) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 876643) (lf 1062947927880466446) (lf 876643) (lf 876643))) (node (node (lf 7748434236364146507923) (lf 3342701) (lf 990873290472652820) (lf 7748434236364146507923)) (node (lf 1466531) (lf 8412417942723020161048) (lf 1466531) (lf 1466531)) (node (lf 122609976533143) (lf 1026943871886327904) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007267) (lf 16577495108) (lf 2007267) (lf 2007267))) (node (node (lf 50031738740763) (lf 878304192388087836) (lf 108864268189756) (lf 50031738740763)) (node (lf 9224227824150620029082) (lf 9371657643955939688476) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123710025195679) (lf 8412724209487914467392) (lf 123710025195679) (lf 123710025195679)) (node (lf 17114816747) (lf 74775380721672) (lf 17114816747) (lf 17114816747))) (node (node (lf 2080612377) (lf 125357413204068) (lf 1044956068419797084) (lf 2080612377)) (node (lf 9371810785588751483038) (lf 9298185919634883772444) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9003074085041038983332) (lf 135802302988339) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3252619) (lf 1071931486695702536) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208351879) (lf 3293509) (lf 103363622961166) (lf 11208351879)) (node (lf 128104447402149) (lf 1135023667417153620) (lf 128104447402149) (lf 128104447402149)) (node (lf 7449731087) (lf 9371981909726180720680) (lf 7449731087) (lf 7449731087)) (node (lf 139104396091627) (lf 1062930883906732052) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 117110136283283) (lf 3449251) (lf 8117450182627737239578) (lf 117110136283283)) (node (lf 9002839869819446395028) (lf 837764098891923480) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967087323) (lf 7379508373079091216430) (lf 14967087323) (lf 14967087323)) (node (lf 8121131109) (lf 1062958375723958342) (lf 8121131109) (lf 8121131109))) (node (node (lf 1946378261) (lf 1116999920441557020) (lf 120959433146436) (lf 1946378261)) (node (lf 11658900736126696767516) (lf 810742501396086812) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 8657838175) (lf 9371900862525073948744) (lf 8657838175) (lf 8657838175)) (node (lf 114852675792889672121417788) (lf 8707529810309797806088) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 2617548835) (lf 963877534318641198) (lf 2617548835) (lf 2617548835)) (node (lf 581699) (lf 954857689606422558) (lf 581699) (lf 581699)) (node (lf 9076870068535266164902) (lf 16577003528) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293453) (lf 882790193923571724) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335429) (lf 3178785) (lf 891820483057057804) (lf 1335429)) (node (lf 125905424130211) (lf 1144021519816441908) (lf 125905424130211) (lf 125905424130211)) (node (lf 56630687899719) (lf 131952939434024) (lf 56630687899719) (lf 56630687899719)) (node (lf 132506789404873) (lf 135802839924748) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1171595) (lf 3473751) (lf 84672327663636) (lf 1171595)) (node (lf 385063) (lf 1117018061242564708) (lf 385063) (lf 385063)) (node (lf 64327135043605) (lf 1116991675178090548) (lf 64327135043605) (lf 64327135043605)) (node (lf 13503584176538181550126) (lf 1071941381091909658) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5838725143) (lf 711652313336627224) (lf 107763145932836) (lf 5838725143)) (node (lf 3825639465) (lf 7822284261949826400280) (lf 3825639465) (lf 3825639465)) (node (lf 12839492374438441811996) (lf 1135039059170656302) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1040503) (lf 2023552) (lf 1040503) (lf 1040503))) (node (node (lf 103914386186389) (lf 878297596123529256) (lf 129755660517446) (lf 103914386186389)) (node (lf 139100905971869) (lf 8264979100320919928860) (lf 139100905971869) (lf 139100905971869)) (node (lf 64328745918533) (lf 9371954912317672259668) (lf 64328745918533) (lf 64328745918533)) (node (lf 115457138711704186634616894) (lf 107761266884616) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 2483101701) (lf 3178801) (lf 15838576652) (lf 2483101701)) (node (lf 8412526037914533249156) (lf 1026926277485690944) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729259986953) (lf 9150449844055423057960) (lf 57729259986953) (lf 57729259986953)) (node (lf 9150666052579048063144) (lf 806234502782550030) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1171593) (lf 3457381) (lf 882786899415564308) (lf 1171593)) (node (lf 167130062766120) (lf 1135043458626453624) (lf 167130062766120) (lf 167130062766120)) (node (lf 1098995421161226388) (lf 963880282963492936) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 132507192107241) (lf 12616958003) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3825410057) (lf 1144021517937393688) (lf 8707854084876131860516) (lf 3825410057)) (node (lf 12416524441) (lf 1080990364607496216) (lf 12416524441) (lf 12416524441)) (node (lf 1826911) (lf 8265042170506912530496) (lf 1826911) (lf 1826911)) (node (lf 1121531563521933496) (lf 135805256335464) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 52228882915343) (lf 107214464712756) (lf 127558247841886) (lf 52228882915343)) (node (lf 8523341871) (lf 9371846795140289593372) (lf 8523341871) (lf 8523341871)) (node (lf 134705812644037) (lf 9150621013826612281444) (lf 134705812644037) (lf 134705812644037)) (node (lf 70927023611969) (lf 8560280116893024223240) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1006706695) (lf 3359035) (lf 6936642382528994508814) (lf 1006706695)) (node (lf 15503515783) (lf 131954818244680) (lf 15503515783) (lf 15503515783)) (node (lf 1486246157188972610) (lf 1080987067146305576) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 16846266603) (lf 846758097833058324) (lf 16846266603) (lf 16846266603))) (node (node (lf 29139004497941) (lf 3309935) (lf 1071938083765469204) (lf 29139004497941)) (node (lf 93091568025198314593337364) (lf 7084261376612771282968) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553853078) (lf 1144037462198173792) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023651) (lf 1112516664463523908) (lf 2023651) (lf 2023651))) (node (node (lf 10404369013426366930962) (lf 900827138327379996) (lf 129754989428796) (lf 10404369013426366930962)) (node (lf 35738222026805) (lf 6862945485923151052828) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202699612375) (lf 9371954901322555981888) (lf 140202699612375) (lf 140202699612375)) (node (lf 16846119099) (lf 8190993954647226564616) (lf 16846119099) (lf 16846119099))) (node (node (lf 6509813785) (lf 16107724972) (lf 8707908159957497610334) (lf 6509813785)) (node (lf 8657575997) (lf 1117024659453181980) (lf 8657575997) (lf 8657575997)) (node (lf 108203214755541699262988326) (lf 806225706286743560) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3547567) (lf 693635708220506124) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7305658333200028598407) (lf 3227975) (lf 8781532962685419290638) (lf 7305658333200028598407)) (node (lf 828755251310133384) (lf 1117010368419266646) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1974497) (lf 9298275998224501112872) (lf 1974497) (lf 1974497)) (node (lf 139104127639725) (lf 81372451364884) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 117108257235077) (lf 3219847) (lf 108861986488346) (lf 117108257235077)) (node (lf 1564857) (lf 1008900884732313624) (lf 1564857) (lf 1564857)) (node (lf 14967070931) (lf 9298023799943902789678) (lf 14967070931) (lf 14967070931)) (node (lf 8389566549) (lf 14765416540) (lf 8389566549) (lf 8389566549))) (node (node (lf 15944730714125) (lf 1144021518205829148) (lf 130855037943876) (lf 15944730714125)) (node (lf 106115557187741) (lf 954857689472204828) (lf 106115557187741) (lf 106115557187741)) (node (lf 6913040483) (lf 9371954905720602493000) (lf 6913040483) (lf 6913040483)) (node (lf 139105067180221) (lf 8191047997842755108872) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 811043) (lf 1035935128356700206) (lf 811043) (lf 811043)) (node (lf 1859779) (lf 1144008873956327454) (lf 1859779) (lf 1859779)) (node (lf 57731273498697) (lf 999873892053663752) (lf 57731273498697) (lf 57731273498697)) (node (lf 3244303) (lf 999883785980035084) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 548869) (lf 3195157) (lf 11006148620) (lf 548869)) (node (lf 1351717) (lf 1144009972192886830) (lf 1351717) (lf 1351717)) (node (lf 11953940565910645915652) (lf 8265042151815214858270) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66527500738633) (lf 1062947927477813256) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9740205152082650513412) (lf 3244363) (lf 122055320911886) (lf 9740205152082650513412)) (node (lf 163831125229602) (lf 131956428857440) (lf 163831125229602) (lf 163831125229602)) (node (lf 14698586323) (lf 963865989312331822) (lf 14698586323) (lf 14698586323)) (node (lf 1135039063399416036) (lf 891811142845382682) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 117110136283269) (lf 3473789) (lf 127553684439066) (lf 117110136283269)) (node (lf 1466535) (lf 1144008873553674264) (lf 1466535) (lf 1466535)) (node (lf 9224371956933029675162) (lf 1080973873409228846) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980582645) (lf 15570108467) (lf 16980582645) (lf 16980582645))) (node (node (lf 51131384569883) (lf 878300893987373086) (lf 8781641078763290329156) (lf 51131384569883)) (node (lf 103916399599773) (lf 1116987276057837596) (lf 103916399599773) (lf 103916399599773)) (node (lf 15369789603) (lf 1080990367828721736) (lf 15369789603) (lf 15369789603)) (node (lf 139104127525053) (lf 6936714436824497684488) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1597575) (lf 3227941) (lf 1062957271447273484) (lf 1597575)) (node (lf 95119098552453) (lf 1026922978950807610) (lf 95119098552453) (lf 95119098552453)) (node (lf 98531217821732469624815622) (lf 8264925063722461151272) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803301) (lf 974860) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 147336437276676) (lf 3277149) (lf 90169885884436) (lf 147336437276676)) (node (lf 3154436111) (lf 1144039662764933220) (lf 3154436111) (lf 3154436111)) (node (lf 12544308438262509764628) (lf 1026922981165400122) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 132507192058031) (lf 882803944261713956) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14429659287) (lf 864774700667502616) (lf 882795695508586532) (lf 14429659287)) (node (lf 8120705081) (lf 9371810764144247308312) (lf 8120705081) (lf 8120705081)) (node (lf 121510733455517) (lf 1080987067951611956) (lf 121510733455517) (lf 121510733455517)) (node (lf 2023655) (lf 1071977669606621276) (lf 2023655) (lf 2023655))) (node (node (lf 120956816408724) (lf 954870334661230632) (lf 8781641079862801956934) (lf 120956816408724)) (node (lf 9298023808194401632412) (lf 7822284264148849655836) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 107598678058756990325784612) (lf 9150621006130030886998) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 140203773386943) (lf 882780302345797640) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 2483200005) (lf 3375413) (lf 1071977664975962124) (lf 2483200005)) (node (lf 2751782919) (lf 1116998270033264704) (lf 2751782919) (lf 2751782919)) (node (lf 15638012103) (lf 8486403086197690269736) (lf 15638012103) (lf 15638012103)) (node (lf 1925227) (lf 9530433550) (lf 1925227) (lf 1925227))) (node (node (lf 1812127763) (lf 3539303) (lf 122055723565076) (lf 1812127763)) (node (lf 1466419) (lf 6198808653873847435288) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 1144024268058640456) (lf 47834326425623) (lf 47834326425623)) (node (lf 1007733) (lf 1044938479656304700) (lf 1007733) (lf 1007733))) (node (node (lf 101165338640532) (lf 94568470110236) (lf 1071946879858491428) (lf 101165338640532)) (node (lf 4228341787) (lf 9372062965723380514840) (lf 4228341787) (lf 4228341787)) (node (lf 69825364451415) (lf 9298059838636526469184) (lf 69825364451415) (lf 69825364451415)) (node (lf 8523833403) (lf 738665108095467528) (lf 8523833403) (lf 8523833403))) (node (node (lf 122606218043535) (lf 109962706640968) (lf 130857453863016) (lf 122606218043535)) (node (lf 17114341567) (lf 1080987066340999196) (lf 17114341567) (lf 17114341567)) (node (lf 130307497435301) (lf 1117024664419237990) (lf 130307497435301) (lf 130307497435301)) (node (lf 14167680482238421270592) (lf 8781650052977196253192) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 4764852231) (lf 3309885) (lf 6936669404126758780942) (lf 4764852231)) (node (lf 7046766629) (lf 1144024269602144328) (lf 7046766629) (lf 7046766629)) (node (lf 1925259) (lf 1080989266169593896) (lf 1925259) (lf 1925259)) (node (lf 68726792478821) (lf 12013699092) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 83418980732527781374738436) (lf 3473779) (lf 738675009874329626) (lf 83418980732527781374738436)) (node (lf 103915996881045) (lf 7379454317788934766616) (lf 103915996881045) (lf 103915996881045)) (node (lf 8255152219) (lf 1135033561478299750) (lf 8255152219) (lf 8255152219)) (node (lf 2056371) (lf 13288128563) (lf 2056371) (lf 2056371))) (node (node (lf 120409073901723) (lf 1008913529384468508) (lf 108864805060676) (lf 120409073901723)) (node (lf 68723570860061) (lf 8412471988117571960860) (lf 68723570860061) (lf 68723570860061)) (node (lf 1008928926708973726) (lf 9298194946625347829824) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 70926889492573) (lf 6936642379230459625480) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 6510092313) (lf 139649520590974) (lf 6510092313) (lf 6510092313)) (node (lf 106115624304824) (lf 9372080982320913285148) (lf 106115624304824) (lf 106115624304824)) (node (lf 128108608413863) (lf 806234502379896840) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260681) (lf 990873288056143884) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 286739) (lf 3277079) (lf 1062939679260966924) (lf 286739)) (node (lf 10773132748219717271556) (lf 900827139937992756) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1026937276696404162) (lf 810742502201393192) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 13282128667113555558440) (lf 135798813884424) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10268778631) (lf 3375445) (lf 9530507278) (lf 10268778631)) (node (lf 1342130966965370914) (lf 1135030260728823904) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 14698569875) (lf 131953073684526) (lf 14698569875) (lf 14698569875)) (node (lf 1135039063399366828) (lf 16577151002) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 7822230218758660702340) (lf 3441023) (lf 8560280126788628873242) (lf 7822230218758660702340)) (node (lf 2023615) (lf 9371729699350954491928) (lf 2023615) (lf 2023615)) (node (lf 53332555767837) (lf 1080981569990737966) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980549861) (lf 15839158380) (lf 16980549861) (lf 16980549861))) (node (node (lf 4093878285) (lf 900827138461597726) (lf 8707908145663846449220) (lf 4093878285)) (node (lf 106115557138589) (lf 1080959578549895196) (lf 106115557138589) (lf 106115557138589)) (node (lf 8634112179769926238370) (lf 1135039060915486792) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 1139548160517701820) (lf 8707601867903835865096) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1335443) (lf 3408169) (lf 990900775847247884) (lf 1335443)) (node (lf 125905424130181) (lf 1116999922454822970) (lf 125905424130181) (lf 125905424130181)) (node (lf 963880284776317062) (lf 9297942731852075089960) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 136904835899561) (lf 127555362160652) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1216014783430647814) (lf 3211615) (lf 8117414150532183326740) (lf 1216014783430647814)) (node (lf 104465350049934) (lf 1144040762276560998) (lf 104465350049934) (lf 104465350049934)) (node (lf 134705007206597) (lf 900825490133680192) (lf 134705007206597) (lf 134705007206597)) (node (lf 140203773485231) (lf 990882084149420068) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14429708439) (lf 1008889888743620632) (lf 891802894763343908) (lf 14429708439)) (node (lf 12953526453) (lf 1080980469002698776) (lf 12953526453) (lf 12953526453)) (node (lf 139103322218653) (lf 9371810782835944980538) (lf 139103322218653) (lf 139103322218653)) (node (lf 13872528070710259515448) (lf 135804451029084) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 2080595991) (lf 1035935127954047016) (lf 8707908146763358076998) (lf 2080595991)) (node (lf 4362592303) (lf 9150449837458353291292) (lf 4362592303) (lf 4362592303)) (node (lf 128108474425509) (lf 1117024664016584800) (lf 128108474425509) (lf 128108474425509)) (node (lf 1148553160883421374) (lf 891787501600555016) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 11074084997) (lf 3506485) (lf 1062977062656868364) (lf 11074084997)) (node (lf 11745435815) (lf 1144019867797536832) (lf 11745435815) (lf 11745435815)) (node (lf 13490495625) (lf 9371846801737359360040) (lf 13490495625) (lf 13490495625)) (node (lf 7449960547) (lf 1112511163281424398) (lf 7449960547) (lf 7449960547))) (node (node (lf 10403094675) (lf 3244397) (lf 9933160468) (lf 10403094675)) (node (lf 417811) (lf 7379400274593406222360) (lf 417811) (lf 417811)) (node (lf 103367511432038389123694614) (lf 1008923975818674262) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 111830139851395718072385586) (lf 13153894451) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 32437673631771) (lf 878297595318222876) (lf 8560172059089269456956) (lf 32437673631771)) (node (lf 138001394393243) (lf 7895918118056491204636) (lf 138001394393243) (lf 138001394393243)) (node (lf 105785658228184424664121374) (lf 9371900858127027437632) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16980599019) (lf 990866690986311688) (lf 16980599019) (lf 16980599019))) (node (node (lf 999903581552459926) (lf 123156846174304) (lf 15972958318) (lf 999903581552459926)) (node (lf 12819226783) (lf 8486529180390187106332) (lf 12819226783) (lf 12819226783)) (node (lf 8707908163813707907236) (lf 1144050660901109880) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3195139) (lf 1044909888931430408) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208302727) (lf 3195205) (lf 7231862345302922264590) (lf 11208302727)) (node (lf 7046766601) (lf 1035944475614822484) (lf 7046766601) (lf 7046766601)) (node (lf 5302181903) (lf 1080990365681238056) (lf 5302181903) (lf 5302181903)) (node (lf 1639378441399517284) (lf 1044916484390150164) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 99516071190675) (lf 3375481) (lf 8117414153830718210074) (lf 99516071190675)) (node (lf 6936804533563976614036) (lf 1080956279746527256) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6376087579) (lf 1135043457082949752) (lf 6376087579) (lf 6376087579)) (node (lf 9224480056518695862450) (lf 999907980940656710) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8043618171440365453450) (lf 131951865454620) (lf 8707755023276515573828) (lf 8043618171440365453450)) (node (lf 68723570810909) (lf 9297915703657241051164) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843297) (lf 9298276011418640646208) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672658419804) (lf 8117233999950018412552) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1297089473536049176) (lf 900815592314437678) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 12953551032) (lf 783720903766032414) (lf 12953551032) (lf 12953551032)) (node (lf 9076870068535266394310) (lf 882803942382665736) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195149) (lf 1071938082556772364) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1106053) (lf 3277083) (lf 12616957964) (lf 1106053)) (node (lf 10773348927599102173188) (lf 131954483036212) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1026937276495052932) (lf 954857690277511208) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 128108608659657) (lf 135800021008396) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 13490135177) (lf 3359063) (lf 8781713106670514438158) (lf 13490135177)) (node (lf 15839232173) (lf 1035953271707844708) (lf 15839232173) (lf 15839232173)) (node (lf 46734814781461) (lf 837768498280611892) (lf 46734814781461) (lf 46734814781461)) (node (lf 13503584176538450182190) (lf 1062934181702950938) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 2080579607) (lf 11543863363) (lf 7305757420083579682852) (lf 2080579607)) (node (lf 9076653869361316282518) (lf 1080966175351324696) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12839366271999406669852) (lf 1080989266572247086) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16443547829) (lf 1048627) (lf 16443547829) (lf 16443547829))) (node (node (lf 51129237020685) (lf 131954482855966) (lf 120959567364166) (lf 51129237020685)) (node (lf 139101174472861) (lf 9297969746852769595420) (lf 139101174472861) (lf 139101174472861)) (node (lf 59930430971973) (lf 9372081006510169096264) (lf 59930430971973) (lf 59930430971973)) (node (lf 70927023726687) (lf 8117414143935113560072) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1089541) (lf 3244331) (lf 14764703756) (lf 1089541)) (node (lf 6641602578041397330052) (lf 963877535526600768) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646665) (lf 8265006128515753967656) (lf 1646665) (lf 1646665)) (node (lf 132506789159081) (lf 12013535244) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 11745222791) (lf 3514795) (lf 8117450179329202356244) (lf 11745222791)) (node (lf 1071961176664227982) (lf 138554572824700) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1098999269653364932) (lf 1116998272247857216) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1144046262788374702) (lf 1071955128611618852) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1677910025) (lf 131954482806808) (lf 129753378816036) (lf 1677910025)) (node (lf 12953526441) (lf 9371954879332323426328) (lf 12953526441) (lf 12953526441)) (node (lf 1135030266232520860) (lf 9150593969139103825978) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 136905708437736) (lf 1062977067421630568) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 6375596055) (lf 1144021519011135528) (lf 129757136912476) (lf 6375596055)) (node (lf 4228341791) (lf 8486403079600620503068) (lf 4228341791) (lf 4228341791)) (node (lf 134706081112293) (lf 9372063005305799114848) (lf 134706081112293) (lf 134706081112293)) (node (lf 70927023841345) (lf 129751499767816) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 13221798021) (lf 3424567) (lf 130850474541068) (lf 13221798021)) (node (lf 15503515811) (lf 1008916280780783688) (lf 15503515811) (lf 15503515811)) (node (lf 745551) (lf 9371900844932887904296) (lf 745551) (lf 745551)) (node (lf 1007723) (lf 1071955127135223822) (lf 1007723) (lf 1007723))) (node (node (lf 1220629) (lf 3162479) (lf 999880489727410196) (lf 1220629)) (node (lf 1466515) (lf 1080949682676662296) (lf 1466515) (lf 1466515)) (node (lf 1108007568553951430) (lf 1035951071141085280) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007251) (lf 990899682174271556) (lf 2007251) (lf 2007251))) (node (node (lf 10404224882845128286226) (lf 864776899690758172) (lf 120958896275516) (lf 10404224882845128286226)) (node (lf 1126003273486450842) (lf 774711505353768988) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140202833862871) (lf 1080987068756918336) (lf 140202833862871) (lf 140202833862871)) (node (lf 17114816731) (lf 5460875831733246869512) (lf 17114816731) (lf 17114816731))) (node (node (lf 4362330141) (lf 126455381057638) (lf 8781713149551467921500) (lf 4362330141)) (node (lf 1581121) (lf 9371972895929856196636) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 98415417589768) (lf 1892455) (lf 1892455)) (node (lf 3285391) (lf 693632409685573644) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355835527) (lf 3342661) (lf 107761669537806) (lf 13355835527)) (node (lf 101716168319113) (lf 1144030866671910996) (lf 101716168319113) (lf 101716168319113)) (node (lf 16175079625) (lf 1117024660258488360) (lf 16175079625) (lf 16175079625)) (node (lf 132507057873069) (lf 1071955127537877012) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 86321931657349) (lf 3473785) (lf 8560172040397571784730) (lf 86321931657349)) (node (lf 9002857884217955877012) (lf 864785696656195608) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832853203) (lf 7379562416274619760686) (lf 14832853203) (lf 14832853203)) (node (lf 8121131093) (lf 1071965574978715718) (lf 8121131093) (lf 8121131093))) (node (node (lf 1946378253) (lf 1134992877333479452) (lf 122058944790596) (lf 1946378253)) (node (lf 11658900736126696718364) (lf 837764099160358940) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 8657838173) (lf 9371909869724328706120) (lf 8657838173) (lf 8657838173)) (node (lf 114852565098911132447113276) (lf 8781316786604770230280) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 303139) (lf 1008913530592428078) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 963864888861179934) (lf 1614019) (lf 1614019)) (node (lf 9076870067985174806694) (lf 990866690986631176) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326221) (lf 891797393312530444) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1597573) (lf 3211553) (lf 13153894412) (lf 1597573)) (node (lf 99517413499043) (lf 864793392365174842) (lf 99517413499043) (lf 99517413499043)) (node (lf 56629748359175) (lf 1116987276863143976) (lf 56629748359175) (lf 56629748359175)) (node (lf 132506789404841) (lf 108863664209932) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1269899) (lf 3539287) (lf 8117261028144852451348) (lf 1269899)) (node (lf 516143) (lf 1117018065000661092) (lf 516143) (lf 516143)) (node (lf 12544308438262509879364) (lf 1135006073687605300) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132507192090855) (lf 1071955127940530202) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 84023517438318590189256710) (lf 878294296514854936) (lf 8117450188125295378468) (lf 84023517438318590189256710)) (node (lf 3825639449) (lf 7896071238244798824472) (lf 3825639449) (lf 3825639449)) (node (lf 123709890978005) (lf 8264979113515059462196) (lf 123709890978005) (lf 123709890978005)) (node (lf 974951) (lf 1044956066809086003) (lf 974951) (lf 974951))) (node (node (lf 121506572230805) (lf 878300894658461736) (lf 130855172161606) (lf 121506572230805)) (node (lf 139100905906333) (lf 1080966175619760156) (lf 139100905906333) (lf 139100905906333)) (node (lf 59930162274341) (lf 9298185950421209350228) (lf 59930162274341) (lf 59930162274341)) (node (lf 115457101795695841518534718) (lf 8117450172732132589576) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630585349) (lf 3211569) (lf 15972810764) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 1026927930309902400) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259970569) (lf 9298023796645367906344) (lf 57729259970569) (lf 57729259970569)) (node (lf 8855486620552901755048) (lf 882803942785318926) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1163400) (lf 3539301) (lf 108861583835156) (lf 1163400)) (node (lf 20401471528) (lf 1144050654123114616) (lf 20401471528) (lf 20401471528)) (node (lf 9003002017000365523092) (lf 1008916279237279816) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175194349) (lf 990895278289027123) (lf 16175194349) (lf 16175194349))) (node (node (lf 84122774184073) (lf 711654512359882780) (lf 8781641061171104284708) (lf 84122774184073)) (node (lf 16711622825) (lf 1117024659184746520) (lf 16711622825) (lf 16711622825)) (node (lf 53332690034719) (lf 8412616123096857378880) (lf 53332690034719) (lf 53332690034719)) (node (lf 136905708339384) (lf 1071986465699643500) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 87421577519247) (lf 102266125246522) (lf 129757271130206) (lf 87421577519247)) (node (lf 8523341855) (lf 8412670146501176623132) (lf 8523341855) (lf 8523341855)) (node (lf 134705812644005) (lf 1117024664285020260) (lf 134705812644005) (lf 134705812644005)) (node (lf 70926889590881) (lf 8707854069482969071624) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1543577607) (lf 3391803) (lf 81373390077966) (lf 1543577607)) (node (lf 8486285992611741450374) (lf 131954818703432) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1794243) (lf 9150593959243499175976) (lf 1794243) (lf 1794243)) (node (lf 16040943843) (lf 846775146168942612) (lf 16040943843) (lf 16040943843))) (node (node (lf 46731190542357) (lf 3342703) (lf 7231862351899992031258) (lf 46731190542357)) (node (lf 93091568007182266614972436) (lf 7379409281792660979736) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9076798001593970114710) (lf 1035953270164340836) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023635) (lf 1071964475467087940) (lf 2023635) (lf 2023635))) (node (node (lf 10404369013426501148690) (lf 954848892238331932) (lf 130854501072956) (lf 10404369013426501148690)) (node (lf 35738222026781) (lf 7084306414808068325404) (lf 35738222026781) (lf 35738222026781)) (node (lf 122610245099679) (lf 1080989267780206656) (lf 122610245099679) (lf 122610245099679)) (node (lf 9372081034554964132026) (lf 8559928836122088685576) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 6510092319) (lf 136350985707640) (lf 1071984263253835880) (lf 6510092319)) (node (lf 8657575997) (lf 1135039057962696732) (lf 8657575997) (lf 8657575997)) (node (lf 131407277777123) (lf 1112470480947937288) (lf 131407277777123) (lf 131407277777123)) (node (lf 3383707) (lf 846758097832804364) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122313) (lf 3293511) (lf 882783600880680974) (lf 1122313)) (node (lf 1044936279962468516) (lf 1135024766928781398) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 16107962568) (lf 9372062974519473537064) (lf 16107962568) (lf 16107962568)) (node (lf 139104396091621) (lf 738675004706947098) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 117110136316053) (lf 3375485) (lf 8117459189826991996954) (lf 117110136316053)) (node (lf 1515687) (lf 1026915283241828376) (lf 1515687) (lf 1515687)) (node (lf 16846151899) (lf 9371810776238875213870) (lf 16846151899) (lf 16846151899)) (node (lf 8389566517) (lf 14764925020) (lf 8389566517) (lf 8389566517))) (node (node (lf 33537051025429) (lf 878294296917508126) (lf 13154385988) (lf 33537051025429)) (node (lf 139101174472891) (lf 963864888726962204) (lf 139101174472891) (lf 139101174472891)) (node (lf 7181475939) (lf 8486529204579442917448) (lf 7181475939) (lf 7181475939)) (node (lf 139105067049149) (lf 8559982879317617229832) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 11208532131) (lf 131954482987054) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 8264979101420431556638) (lf 1613893) (lf 1613893)) (node (lf 57731273498665) (lf 1044909887320383496) (lf 57731273498665) (lf 57731273498665)) (node (lf 3260687) (lf 1044919782924828684) (lf 3260687) (lf 3260687)))))))
set_option maxRecDepth 524288 in
private def p40641 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9bc04347d78fae22948e7917f2082492489d804b03e600cc01584690c8e4874051908f0fea483c41cc7d910712296019802b104f196423447d7a08222943eb8463249200bc00e8f19104e164434387810f0e14a4292924f05ee0bc4199810a904f45fc924913b090610dc0f98826914b492489d917f090610dc0f986c32392166c8208827a49e0b6492547d7a08245fc8dd8463249244ec02583f3090610dc017801d24aa1d8441388a5114e1f543eb88710fe6101420185910b36124c24d91c9219e1b0c34480a702e6066c088839b22c149568bf8463249244ec241843703e6493c16c924b0b22166c34386c32391209e413924fa2fe492489d804b07e6120c21b924f2392166c928c405245b48b4438524fa2fe492489d804b07e6120c21b81f3005e0074223845323423eec03080a30fda1fbc3f887cd0fa21f543e587e310e20054926c085080604cc06d8493021e433a925c04b07e6101410a922190ea20a64598828904f118c92791bb05b245fc92584e108c6492489d804b03e600bc00e92210a36124c24d90cf249a042c92882e3014e1fc43ea8827042a16442cd91c90d861a1c3a8878ca4a30b6492484831e323c7439d925105e1493616c8f191e3a0ccc39d924d0ae6470c27f925389fa1bba928d24d07320e74346868b0c521742927c4830e2e1c4c23d8686a49b45fc924913b009607cc2c3858b014e1fc43ea8827042a083c2cd826123921b0c31e524b89c2064428c5249a2fe4104022820107e6120c21b81f3006600ac78c8f1d24920884148821f01461fb43f887f30f9a1f543eb883310e2229c91e8403239e1afc32c84690d0e1d443b0924b09ee1e04377524b89c2124c8b09041005e00748dd849b0336433c28c8111035215cc28091c2a493410402280a3208201141f98483086e07cc3f687f10f9a1f544198871247a10148e78591248f1afc32c8688a46f02bc914c74b0511489647e8834a447019c901c2a5015d1d2e9018834890700cc0128f190906081c3a5917f2446161c9129237086148968d0874b22fe488c2c88033090607cc01592251f76410402180a323fa48a43f682670f9a47243fc80bd0b72423c8e6806708de02b433581b90362191c8e1910d2483140423451fd808647f40515225a34249043e887e300c2120c01e8265010e10f48e4874b22fe488c2dc91cd0b0e164400e803308221c5424182071e323c74102922505fe1cea920c483007a1d2c8bf92230b2207cc412826504251d2e3a59040a4671b0c344474b8906012c05187f10faa209c3f787d10fc61fb43e687f9246647340f98033005648e48e486c32482473c32c847f0e9611a48d092451f7602f4847806708de4854056829b03721adc2a991c2a48b012c132843b24870184043524183e6120c02580a3247f1fb43e68833247b194c1518288a4771c1c39d52398096099c2cd8212a46f095c1025235867e09f2919c4830096167c9149200a4630ce41f6522f92062392916c7d50fe2028a915c8fb10f148a646987d90fea487a912c483040e07cc78c864d040a095c12686430d8219ac8e788cb05461f3441982888907120c82052018c9a19aa241d13b0906088c017801d2402028c0528041008a05cc867917f022212c4910c1912375480689d9201239a19342418591242f1fd43ec88d30cd5484e17c8847121a214a904c43b2341480624182210b2207fc10081f3006600ac0128f1d0b76171c8e4917f07e6011405187ed0fe21f343ea883310e2101421f84391f76468405e8431211e17c490786bf08d21a2c904852108fd120e911917f2442484c8e6864d03fe07cc0158025244a423c05e90411f76011405187ed0fde1fc43e687d10faa20cc44187e3103e21c4144828d24020a6c8e480bb0d821d2c8d0843b00c201141f98f191e3a1014201859d0b26120c22e846b010e470c13082b9038e07243228d4306760c5a3a5c033004a178c2184483835a3c5c78d92170e96120c36788e308fe1f7c2b7888f09460624913c13903d54896911917f2426473432681f32082011405187ed0f9a20cc1508288a4030fcc900843f0809488e019801d0825488690991cd0c9a07cc8e7921d211e11d41548289106620d43e687d10fda1fec0578001243f028c820521d817a41047dd82a300720a2490dc0a3243320cc47d87eca42f138c27491c30386443290ac067015d484e820801d0066104c8bf81f30056009402280a30fda1fcc3e687d71066229c909908f242a0a2414d82a30176473c35f86590d6e1a1c23f80f787a61d3407b5215806600ac22d86470ca611a48e786bf0d121a1c23f82910ec215bc29091612376063c28c5213906607cc019802b241e0a8414492130ca6019c8e791a10d7e1a1c23f84690a424822909c8330ff2484605784590511483e323865905120aa48e7520d8fda482e47d87f8a41300cc015802508fe11a421785510af5481e47d8810a40b204c901c8fd0ff54806019801d0b22165c209917ea3ff234c45987f4a3fb084c3f891fb91da209a8fcc481099503de392855b0f5903b607680f7006947de3938253062d47d61e6835886ab0f343ac8354a3e708741178034a3e30ce40a351ef867205228f6c25b0bed47ae6e385ff18ed47a62fe8d8ca3cf094c2f851e5824e13626d3c71f0e42369a8f1c57d0bb5478610c82270069) (ReplayFast.packedGroup 6 0x4acc5274fdd92ca1efc4bb4a93a5823f72428c3cd15251f763ee885085bb0b2416e52c98e4a1d343d450a1813e4b247f4817721414b2604f809d037206d482c52c7813a02fa962c8f11123240c44852c1813e4b02961c52d034d4b060c492bf82ea06347fd52bd85a20e44197871305e54aee48688ee956b2ad43e08a429063238441852b9813e02742ad81cc9527027c169875906b1293e52787c5152523ce47a88f2a56f1c3c3c652b583ba262a17bc2d105ed4ace3dc87bb14714ac604f929b85a64a6a957c2930d0a08f2956c683052d4aae1c8839b13864a2e3e289ce951f1cc416d8a4b909223c20e8c1d1151e1f0451c41d18f7e1f1452541cd839a0c340e84fdd813e3f7494552a983d64a9e3f792a591fa207a951c6e30f114a86389878ca517027c9504fdda5163f72950d28b213d4a7e1e383eca53b443c0bb9042a5370f041a848c591c2231294cc7230e124a5c17f873891c71c8c38683350e711f7e3ef88e30d9d4a5e2c185f29093240c42452958eb21eb2429c7df10a60be2460c90d11814a4e3838738a5231d34377528f8e2e0bd2946c2370ba53f760c88fdca51705dc0bd8fe6a3eb0b4c8fa528985a61c943ac86eea50f0b4417842f585a20bd2942c02b003208f411d839b052d47d63ac91f495771f0c55d52838c9a19b2940c90d112d0ad63a687aa85670acc18582b4a4ff49ec073527d83fe097a93dc8731017236c4055279890a12f23c9c4fb02d50bbe16882ee8f1f1e4c369878ea4ef0b4c3a98356a4eb1ca4093848509b149ce39187090e791e4616983508bab1c443c845cf8e4e095c2c585f087df1b4c37284ba8297173c36a85d4828b052c180814487d70fbc17e83eaa4e3310461b87b9187949be6b48dcd0f6e373a936c7150b9549ae1e387aca4d30cf414148c990ea183c3ecc7d91191499e467887191da21c2932c30b07cd133639084cca4c70cec39f443187f210c292ac7231a5f0cfc39f4abf957e2a2c3de8a4689830ebc1da83bd1a5d12e625c86d70981490e36986e5096d487e0938148850b094c2fa428185020bfc142473d867e1cf290ec1230242159c2328034a41f03fc25e4d1786821cfa452c25b0b0617c243cc7090e6d1f5e02187d581461f4615f87cd8fde23f441f4483887a490a06dc4830fae473406d91cf0c92345c7dd87cd22fe1f448d0844724aa472443887d5119e30aa41ac8fb10651f460f987d7239a036c8e7864910f20a2441a87d10ff611b490e9215211d21e63eb91cd01b6473c32481f30552487484747cd914a345c7dd80db239e120c21b8443089a46848e483f500c211b42ec842510f21f343f0920e914b345c4528fba9a2f1f5c8e680db239e1924241843708a6112422791c9234245fc2ec83f508da165c61588cb119e1f343ea887910e21094000840481b71f5c8e6848303e6193406d829b051220cc3e687ed107a232c68b8fbb24c64724226917f007e487a931cfbb04de0afa92ac7d7239a120c21b8443088e45fc8e4924d87e6165c01f84049a2f1f5c8e6848308a6113c8e48c2b22fd036e3eb91cd0c9a120c0f980db1f76114c22791c922fe30ac46587cd10660a241508823817a423a06dc483086e036c4528823010a0234030826f2342111c8e440db81b6229601c904081b71f5c8e68483086e036c00680612342110c223917f2392165c928904081b7208c241843701b6021a411c7e30fa21fbc90f40db914a208c3eb91cd0c9a120c21b81f304de4724223844d0d8246848bf83f52082028c3f687f10f9a1f543e58833249a21c400a82890806036c15c90cf196a0b9c17283ee914b208c2418437005e007410f88a5088e113422991a122fe3eec1fa8061249a1f3468b524d807e120c21b81f3005e00743e580152082028c3f787f10fa21f543f188712499345e01f87e110da100c24980850266043c93048a5a4aa2292615c5970cd5229668b8483114a025c7dd48a59a2e1f5c8e691c9104608840158033005e00948f0801d00fe09bc6158c670542165c847917f0176105c09188a50289345e3eb91cd2392208c110802b006600bc01291e1003a345c7dd826f24aa2bbc633859722fe105c45292618272433a452c7d7239a47244118221005600cc017802523c207fc45284831e323c74633859722fe110c25a84ad0be61bbc33086b49a2f1f5c8e68483089e45fc23d80bd0b2e423c1508d16a4bf0cbc1f4525d814a146492dc7f324b3236c4534823914a3c6410282ff06160c441268822a4af0fcc2cf8404904707cc3eb91cd0c9a44ec41187cd10660a2424182a1211e02f423c8fbb052a0fb40a482651832304c0f38ae2a4ab11ec24148a58fae4734326848303e6080432f858b2276208c3e6883305120a6c23d86b490471f5c8e68483086e208c43688a522fe49261f9859f00961012452c7d7239a120c0f9844f089a3eec8e4803d0b3209a410947d7890600cc00e8f191e3a1f5c221844f089a3eec8e49249239e1afc32c88a524aa495c36a86e30b0e08042c584170d121a1c89d86b30d6a149413483d10f5a46ec3c68501073e44348208281030a2daa92bc65924aa00cc00e82050be6171c35984170d0e1d5c38884870ddd495612b82550d69493e38786eea493120c3eb8443234211b42278fbb00c210dc1fa844d2392176421288790f9a1f848208039241f)) (q (ReplayFast.packedGroup 6 0x1eaa0b5c09f02d512461fd84908e731c8c39c47378e461cda3d7c7250f5d035616b80d485e70b4417945f38e4e17ca8f6c72723d917de39385f68bdf1c9c2f751e78e4e479a2f8c7270be117d639385f488670fe4219442f87f210ba2c7c3fd0b1d103e1fb840e882f0fdc20b441587ee1052209c3f70825081616a8204a3cb1ca48f244d78e52135a26fc72909bd136639484d889bb1ca426e53fd87ee4ff299bc6e1266d4c561fb9314a4e718bc9394da78e36369aa00c4930a6922c646d88b0a7ff21bc3f153fd80ae12bc2e48416a7cb13e49f248dd916623729fdc5ad0b7a1bba9fcc64d242d4fde3cb869aa7eb014c11d406f808a167c928406d80da01bc18b53f38c921a6a9f8c40527df499c33547eb90d21faa9f6c76d0a314fae030932ca45f0be4367922f10a9090613c83168473090400e8238a7d3121c28353e7837e0c5a9f2c4f70ddd4f8e00f8468a7c320e440c486b85360aea42dc2f910d6216a409c8fd10254e560f8808b10434e5441053df805e043a952c33707c9228e95288a2a7bb191432185830bed4f6e05c86b6a1df0a5c120441187ee10427f9d0ef1fe605ec80c50ef82ee064487753d984de022a9ebc7e30fdf23f43f753d584520a029e9c3fb08d14f461fb805708254f3e01c939ea2a70f8c8b0514da29a1d9c8a9533f813e4cfa1aac2d306a94f3651d8a510f722922453c8a711b621ca9e5c4f50a694f263ab87aca78f1db433653c5a52a1ada9e1c03904de4f0605193bf8f9a0b12998c03926614ef663e8c610f7232029ddc2fd05614ee63e682c0a76f1e3c14b8ceaa76b164411e53b388fa35aa7fdc18f02f2064c7fd53b19336271415c89baa75f15dc28c4ca9868a32a29d6c6ef26e20ff423453ab85fe0ac29d4c13921994e9e1ed82c0a74b01fc05f484590d221129ccc01727314e8e0ae800f05194e8624286eea73f09bc24148e591ca1b3a9cec0cf02214e6e012823aa733009411b535782f24d5a9cbc5910cd54e5646d87e6a72701142cb9250a72311f423c8d42a71f009c234538d85360b02403c0e70fc6023647e880681170234000808aa71747bc19c9389861a0f92977cc2b0b2e4bba9bfc3f726fe14ca9c3c4af09524dc29c2c3d30f594e0e3f9935303e14e068ff80a6a6ff12bc2549372a6fb1b0423f44db8aca1ca409784daa6f703a4404c8ed10114de6062815c9023204447d886c913723d444d5377849e0ac21a9c2d306a54dd640888fb10394dce9b88468a5d31ca497453718cc2197c377536f87b607b29b6c29716f14dae09c803b018a03929b4c03108d14d9e3d38568a6cb1d4c1a9536387fa1bba466c8fd11994d8615082c0919b2334336535f86720f929aec5710a314d2e22c934aa6b720d446552f188ae4bc29acc3f7089e4c529abc34506e9219646d88648fef21a43fb535583da4d4e46d8820a6a320fc1604833906623ec41e534f91fa228a9a6c72909b54d2e1a2828aa6931c443c55347813e033c3c9534585364d0e1f182c0a6830a5c11b533f819e14040b5533d8072028a99dc7290e4a15b299cc7290e4a159299bc3070dd617c299ac27701354cce01f859b04d223264648404a66302843f687ef11f623f440887e302b20024043532f8e6a1bba996c039010d4bb60bb9313018a4bb240bc8db102d4cae2cc911ca653096c1585327a63e028a992c76d033619b48ff80a4a64719b498788a8a6430b5c16a8034a63f47fc336531d84ca083a469c8b311a619b298dc00902b14c5e01c9316a63300e414d931784de1f52421c8b310854b9e02292e6a62b01542588410a62701040c480a0a62309248f152178082485c053530f9166234a986c33d02914c2e2318566a6131a8423453078256136294ac725079a4a523d6c7250f590d461c487530f150bc6169838105e60bc41a88053043e033c01a4abb85a203e419982f2956b027c169930695172ad45584a4783ee47f23fcc7f911f61f820e8ca4703a22aec545488d911a1172983c3cb06a11cee391873a9a5f1c8c69753058fe24c0e04387e591da1f927eecfdd12e51cfe391833b0c661cfa980c7230e7d4bfe157825b0d654bf62498532924f11942b489270ac94b8e3fd92b591fa233291dc723247528e604f809d25c5264e1a0923a925f069c49f4927813e02741e2812f0395247648e8a39132624ba48ed2b5123a249a95ac1e725694bee31a873ca43b00b401580190042049c90e52f98032008404e80bf08f2026a1a5c2cb06954bde04f809d121b0c0417e81ca921724344854a4783a2291a39ec7230e794bd627781bd02b14bce18683eca5e303140ac486f91fa21ba977d26708094bb60ac92eba40e1fb2973d2e7014134be31c8d2ea5d3121426d52e788064b963fb886910ed4b8e1e782af0622072a3fec87d11da1ff2425c8f510954b8607082dc90bb243442e491d83be24724c9c1db03ce264a96bd2d713cd4b7e0c2909aa5bb187c96a52db813e0e1493b52d98e4a187c3528284a5af270c3dd89dea5ab094c2f952d38b561bba968ca4b05b94a4e391833f25254b3e39285570f5a0c3426f52cd8e464a4a965c70f0cfe1e22960c3c507d92a3e38d8321151d4aee391833f0e0e18d439c4a8787a21ad2521ca8715621f145214abf866e0f1c1f34a4f949e2afa44bc71b0dee47e439892bb112d4ace38982f4949f) (q (ReplayFast.packedGroup 6 0x54ce12b858b040954c62cf952caa5f04bc26e552d8c9219aaa95c7ef262554a638785ccaa4f1934615552588e2203aa91c3c906a554862008a3eaa3f025411e551d895652baa8dc7ed24561fd441c940b001648f2a8cc1c703920c5aa8bc48d269951662b99458aa2b0ae460c5513833e033c0b7551188d205bc3ad8352aa1f13d4299550d853607a4a85c1ad0175542606884d10921541e060800f02220b6410a5505844600d2a81c84705b554060da9332a9ff0bf40e754fd836a13bc0ac548183125204a6654fb8ca60a22a7cc07300ea0c5aa05c46d28154f9e0e093e6910b225444254f7a95e11a2449c8bd112553d624084cb0946224444c54f3951e15b2a20c4e9036251040ac54f1804a08f2920d371248153be326828d2432029244fc85b113d53b63a580b0a9d70fe441351e9833e47a2a73c47329cd4bc60d892f1015953a606280e6a9cf06e405654e587960d4aa71c3fd29095386033846f036205dca6fc0ad241a0282a6ec781096614e2a6dc6592483027c92054d9836202aa434c3cb10d1535e2e39364a9ab09a424154d386660522a68c0450b2e533ea5980a0a99b04e404254cb868e0d2491754c98bc618faa63d2e52821531605094c390161fcaa60c6430cfe1902a5fc70d292d52f62dc9402a97711cc0de80b08437086c01a54b982121c64085442188da176421054b7808a166ca5ac0a329674b9420254b18ff61fbc05154af8cba52b632d86eea9571c5c17b54a9884a0a6c2eb86b4a84b194c0fb9424a94f194c99e94a58fee2232a51d3e50dde197423454a1861a0ad2a47c09d0d7a19642dd948ea93f181c5b6549d87ee11a2a4dc6e909b152661308086a8f311cca3c5497866a1ceaa4ac0d10921524e017823aa923171c9e853f5a7ea0bca089c4250ffa4852086c11300360432a47d25129095236132933d27ae4cb2a45c67908d1522628186eea90f230c45985a2a90b1a1c9e9c7810ef64f949e986eea9070f24434547da8fa4f3aa40d3d7014151fe922947da7ae4cf2a3dc19709364b9aa3cc1bd015951de3f6920b118951d624d80e691f71fd43f68839241623eaa39c00b015d51c602181f7247e029aa37c49b080551b646287fb0fde0292a35c48b0aba1362a34c7610d0d519e3f680a6a8cb015c2e384168f630f343ac87b0a5a716dc96954638b0617c2441c5a3117a220a462c2a124290be646282f8a8c34864144545f890a1362a13c475284d517632c86bd0d114ffe137843f010e4ffc201545b89d20572a2cc4e30a2d515e43b94558fee0282a29c59b087e1012a28c7110f19513e91587e090232044a23544d801602aaa25c59f03ee19bc9ad8288a893122406a5447818a06040ac5445825204b401a5443a41602b2a20c8170ffe02b2914c7fb015902ce91480b2a87f1d9c338481190225042a1ec1f7051150ee37485d2a873178c21654378e2a1732a1ac071006950ce3b3866ca863489432682a110ae004c14447db8fb62232a17d3ff080950b621d8402a85350a4144542b9142145aa14c83b1119509e02e9202a4a30804928542585520a22a11c7ed01495086271888ca83f01dca0ec29b0175506e0ff8034a83312b43775417832e0104053541580aa105aa09c5b50b921bbaa08c49b080d503e38486150b061732a06c4e926f1502e2ec8424a8131094a03c69911ba21fa9c9c0cf02d54d9602a84b1082d4cce27792eca623017405652518b5e177c2c7520f80ba02ba8fcc077017547a6067810aa3c715a4547c759079a0d4a48ac2a52429244e0de92f51207002405649018c920a9434d48fd8bc610c247dc0af00160a22464c3f3119123d621f933291db011492848eb87e64e4a474c6f9151d01be1f9806e91cf1c7c98848e58e32483a470c71f23c5177638f85dc8bb71c7c2ed440387e6100a203c3f3080d10161f98404899f1c8426744cb8e42132a46dc72123f11cbe38d872e8e671c6c399472d8e361cb2398c71b0e611e7638e879c8f3f1c743cf479b8e3a1e6a210c3f50841109e1fa8426884b0fd421248b78bf647a216dc2c905b50b7e16482de88470fd4211486985a64d92406c8f510191f6e43487da907721a441d482b90d220aa40dc8691035200e434880290af23f442b401591fa0052412c8fd1049225645b8894917b238445e48d792062392065c903019522ee48189009167240c45d485f9206217a456c8b31229219e4598866823f236c08f488b91b6244a3e7c8ed0f9d1f4e47687d290fb23b443e480f91f6203a3e5c8fb0f95222647d88d6910f23ec45646cf91d61b3a442c8e90d9d220e47386ce88bb222422e4859910e117242bc88508b92156445845c901f220c22e42f990b20be2406c85705f1201642a82f8823f203c08f47cf901a047a065c805019500563e780148fb71f6c00a47d38fa600523e5c7cb0029501604f809d03994fc61f9843f0b2e00fc9f8521588de4852a01c0510825264e3918992a5ab1c9c96a52dd8e4e4b72983c48d260d0ad639282b4a533185494c52978e4e4a5a935c72524d51e4e04f87929a2f1c8c68b48798e4621e2931c72324c5229639388a4850b1c9c142416d813e05b20b4c09f02d105be04f816e82e3027c0b8524d887e493221ac3f9086910b61fc842c8177027405d47a98e4a1ea21acc2d306b10d5e16983568f631c943d847ab8e4a) (ReplayFast.packedGroup 6 0x2ba92bc23b0472080417486eea497012c92b887510724c3c2cf81f70c9a492caf4866f05b20d0c3b083a8ad3313a40bd8158ad2f064c2b984e327d95a560c780a6ad27011420156918886103aab2c4e3110e482c2b994e70372016cab2568f88c619d429c442580c21092b46c2a1262d50060b99400ad171d546c45689880614564538514ad0f21d49878668ad0b1214b41c12f09b15a062dd868eacff184c452567d88861042b3dc19128ab1464a2a88aaacf31404268967781a61242b3ad5ff014d1b2e38884ba894f57fc05244a1894e1b2c25056738a1a1bf4253567186421cbab37c095067a050ab36c1c302e159ae1a28ca2acd3025c0a2566780c210ec0425665805e007408753df80a64f7c11f5663886e533a251c48109455986ad782deac9b0d4c0b74d2187c62c46b268b1101be03746904b1196222b3258ec3f908d12c4658880e31639597e0bb95e0acbb01dc217565b85be212447895cc975711f43224ba5974a2e9c2008baaacb3049c9a65657861a0bf40a45369a6d205baa78c01729e15956029810f2ca700bc11e565180a2105ab27c2a5057d59365668b9301c22e9a988c1bd2621592e8ae859f229559263c387850b95591e0d1810cac8b1bdc39756438a5659063888788ac7f156cb1ec3d30f5d58ee218934c81e303f40788034ac73504cb1bc057082d321e643963716ea0d745bc5637990e0d7c1b18c98a8870174a218086995b0314020962702b9321e5bb8c9706d2328a5f7cbef190e150c6444c9fac6e32e464f835d195958deb1b8ca306ca3262b1bc36106d6325ab1ad17b233a10ec7db562581fe5892092c41d233504860928121006958ce02280a2ac63167c2cc90249227481c9058473122558be04c8280ac5b16ac9f254cf808a533ab15c12b006958a62f4843491eb0fcc47a5627902e1fcc05356258e320bd2806d00d0b3e413ab11c05d0155583e17d8738ac17583cb0555558df25552b10c7dd12112f663018bd8ac3f01149168402ac3b118cb0dc7270e4a1acab0cc05d010d01e603c8430ac2f014c084561590de20fa9ffc03f27fd23b61f988ecac27165c2cc8ea6a5eb0b04ac39214a40b481497a56118c2e4a5aabac053021a042c1689574ac1f583c63b860b1b7d583e306860718cd5836036809aac1731246c086091b1958263f680a2ac0f240c0ac5605830a580e2748158ac03065ca0b95ffa4b6145aafec649054a1a62a26c2a1058220fc41e922524165134aaf55fb858220fc41e87ef2416028c00080aaaa730a94a9c55f982ee0292afbc0452b4957d692c851ca63f4c7c053544789d2511aaf9c8a70a3557c640d88aaabdf0d14446883b051557b620188a70a2d57ae0a082e3021157a6326828cabcf0e1408655e580c2108aaf1c1852bc3011405055df849217fc13855dd846e08ec31388e2abb71ebc3d482fd0da61ceaaecc6390e79575e12d85f08f3714040b64255806a4c8412a83168e9f1d3c3a88468877b0ef43cd55d5802e009411f55d385460a2aae8c44b00e223f2ae7c0430b325632ae6c6f90e61572e3a3834aab931d043cd55c78dfa0c941b592e0ab8b0f4435482b4ab871b4c36b855709b20c343d64d89a6121eaa6c1c6d10dbe12f26bfc39d157531166bf8c4b188e17ec6224d7f9b0618243018d7e9b0736242ff8d82ab83196434555bf8e9a1eb2adec6c308fd4d76271935cab7713d423455b98086028a43fc0010141217e2cc91fc90b30fd442c460f8bb2183c3ec887e905f217c41755b7892252b2adac7610a654c2e985856507a61eaaad9c13729e956c632c8686a9c71964a718468ab5f20c44265549aa924e4aad6c4f50acd56ae2318688ab53118c29a54cd80765332a0cc4b52831569e01c95a583220282ad1c4fb02dd510ea2187e0ab4306142748516ab3f48943f7864d10ae02940518151000a0a32acec7230c7952b634786890e9e52b2acdc6e90cc5566632e865b095e12a43775597836202b2acac64d0b3219acac8882b9056235242cd40b0c922162ac9c26923f952060308039290156460fb8212ab1f00e4ac6c66b2b1747fc051558989d2215aac3d20b107956162c18430a66b050499a558388e606e405855818542482c41a92030016557aabfc3f926e555f61998146a5df0fcc977557ba41621f2abcc50103a555de32c86b6a67f070c99f5575819a0c5aab9c40510ea21dc41487eb042655c60058086a85f10ec01f942eaa170a6ca85556f8266043a910d221042555b63f58086a85f49142cf942eaad70024041555b90264894aad8158aad313fc27e954090ab19ac987885491f3216c47c55678096167c20355078c9a203a43ec06708de02b242cc87d10b152f620384932a0d114622894bcaacb1534261842eaac70a9405855618542557e3268288aabb05bc434816aaab35564201555b801e0a22901c475240555664539458aaaf1d9c2bb851caaab0c84396555386220ac2aa8c87310ee202c3f5954daa9a039aaa7c5370a6a1c443a786eeaa9b0024042554b818a53f21e6c759079a1eaaaa4c3cb02dd51be024946eaa8f121425d4821904207aaaa2c3ef0cc5550e28285032a8316c42e186eeaa7f018401d843d2816513ca66553da56a54b2a9dd45929ce200c4555539836211d405895378d3254d646e8800a453170411e401587ea019c0d880152451)))) (q (q (ReplayFast.packedGroup 6 0x5be2a4bc4670d7e1a1a194c0a70fea20e4123942505b2029c3fa8829041e08548af89472dfa278c4ad8921071e270cb8283ad0e8a091ca4b832913bd525e30494a886530b6405387f51052083c10a915f128e5bf44f1895b12420ca4b259496a9531bec19487ed0e561cc4a5488ef0362079c489890b1302273c3cf92b913cd592e1c789c32e0a1d1437d835b013e1c3417589df0c121cc43e088f11176069c2848772a2bf029c3fa882905b208542c8820f040e091c4ad8467013e0064b318921128e0ca4b7d89df0c1252a4b81915f0da61c643898357082e1a344df83452c95457e2c88207013e006494382f705fa04143c88417137e0d14b25915b28ba457ab81c247014e1fd441c9424a9531fd441c87ed284a52a2b7dc3350e1a4a1aa54c09f22161644130801913be1bd43048731220e23bca2e88c12212239c2cf89d721e652a430e8412acc7081c14954a988ce027c32285e3086e43f4a06c46f29511656295810a848f0b6404f809d20d2598c83881f70086091c83a8183068a029c3fa88291072219c107828705720dc2123c09d2cc641c402181f7013e41a44ad82d900320084014824702e605f40c2905f210a042c258849320ee587c05184370fea20a41078261013609947ad4247813a598c838804303ee027c834895b05b2029cb7e87f50fda1fc43f98829240e496410782150b22091c82f85950926041448c8947071a255ca06961f20ee4d9484284e903ce145aa06c2610032008404e84370102026c7ad45958b22256c2338019005202740858417073241dc346859f2115091e2c88809013a07dc723809f20d2390c16c8019018a03a407284930e020ca4a068417068e0d2483b83f3092e16543e988d70232091c4025663813a027c83484672e0641d4173905f02fa5bf4b7d908b2cc60a4434656fb813a027c834970320ea0b9c82f817d05b20314b7d80a70fe2202407484930fda481c00c9707210a126c83b84170b224fe2b83d6fd013a027c83484650a66552c2bc9086adfb0e74b7e540d813a027c8348465281a4214b828947073614e2b82c399070626fab31d2c712b60064010809d0b2208b42e3809b2cc641dab81c09d013e41a41a2818305b202943fa886706e20f74847570190ca1fcab7dc0410086417c1739070a563045c06380ad88ae02b290ec225052525ee0bb8191220525de0c7817721d925ce1bc92b092cb05dc0c4909c92b7487407c80ff013e02744ad812312e641a47fc81cd039625941e7910303225be24b9c95b013e027409181cb078a487407c83cf07a603fc0e6896512e605dc4ab897b129a0a84b8089770f6e423a4b9c09d1fb240dc0bd96f892cb11942bc853492b7487407c80ff08ca02744ad89651fb206c449f817902f6405c81b8539073626024b2c95b12ca487407c8333013a05dcb7f893f2dee15e4842908f2e0225dc3b5907505d61cec4b987c12df55c0690e80f9013a4b6c4a9834520ea5bf61cd8946adf7251c1c6895692cb487407c80ff08ca14d404e89651fb240dc0d8817b127d25962328535013a05dcb7f8965210a15dc847495ba43a03e407f8465013e3fe44ad8535220606444b285772219256e04f8ff9243a03e44ad90ed031e44341f583df12ad256e04f8ff9243a03e407f82d900320b9c87081f700865bec881819112be028423c87f512b6104441490f308020852b7dc09f243a027483480f901fe11942bc8539220a0e6cb7e56f58fca020aa62c3c90f21487690e96f5066604cc16c8147061a0c4409196fb013a5bfca62905eadff05dc0d8893eadf7027c04e9069213a062415796f98542253290ec333013e0274b7d83992df241a40a381a70246487488296fd83722602b7dc09f03495be61cc8333013e02740a381a702465be490ec57924395be64c096f7836206d484356f58666027c04e8fe51fb23fe4b7a8147024605d40d8893f07322602b7ac09f1ff23f9419982f3202e1b4c1a2817f06ae06944a956f38f0e1a2a955c09f08ca14dc389839b221a1cec95589deade35aac058800b029e0a1aa62c041018a05f4a6280e4addf0fe41fd9658916b0b143e680a48ffb1ff4a05454d916a1532b76c39307d55bae0589587ab0e0b02b74c19101495b9e15f832305815b960fb923cadc71e1437756d989ea5b62b70c26505895b7e1ee93c2818f031c08b815880bf017c04156dd80ee00d2b6dc2e104f208dab6cc5790ad14c462399310adaf5aacac382beadab0a8415f56d388c21aeab68c13907b607c2913c18d244d5ae61ee96b8aba7194cae956cf867a09f2b66c31104f94cd60279334ad97081401a56c98ca607dc34c96bf05115b0eb6180aead8f118401a56c5a97212dc0854d458f7a35129cdc01727355b0e40088dd0d355b0601285cf0861535601e94d4a80f11b4a038424ad7f20ec46f56bd88925aee0388430a89f160c2f748b5916a200c056448380c210f4241944f28155ae63b58374a63706c40f6881f103a204c90580b10156115c98d56b785ce08dab5ac07711f95ace0ce933ead6309cc0ff8236ad5f06140ac56ada4b60292b55c2a1015d5aa62e285b30ddd5a9e19082de876f0b2c1db885aad4b0924b51c57d0bb95a861ca878ea88706e4a21569f80ee17a42185369813e14141a79368ad3b111c23f855728715a6e32693f0a953019c905922b2952) (q (ReplayFast.packedGroup 6 0x25a6232801900520e4c4b481110a722a4a425d663142624241f5839506f60e4c5508a270e8a212c23e8a98909725a455086f90642119404f8a810a6e1efc288904922261dcc0be884b120924261ad890907d628f2484c35b1212284c90e89cd135524261ae8908939b0d6c14b8a990d062a841b08a27139a27e615c89f8a5170f2415751578e165762876ca99052e0a54498c02b0032027423e80bf150207940f3896912620e64a8f506d8dfe0b727eec63524a92ad637c82da94571c4c94349e7867648ea484c36b144e242455049e38df259c24edc7070e6d273e04f809d20da3f6c0be90649097212c16e49cd813e53121a5c745069526fe1e887ae93031edc3a0879c92e70f241ac495b87921ada4a1c02b003252fc92a823c924300ac00c8297047d246604f903f221605dc48c903f0002029c3fa8843013a42348e783e326c1246681f94232416027c885809d211a0a84a6c4909813e0e2493b489f82f64c6a2cac7410766211c3ee890b12121e742b9877286e7212416d4065813e027416c80651fb23fe41b981730b2a0d14150828b10c60dc61ed8370851720d4903828b050e116c007815c8b2b256c1b98065202e0e64490838f1386027c7fc809d1fb206c40f38981139e4ae44b9904086e701944ad8373128e4be48204373813e01947fc809d1fb20b6448c87610b2a0f5c1c89017068a0dcc431920b106a0a849a596f08b2b165448c92db013e01947fc894306b60d144df89cd255a227a4e6c0652081250e03290170736273c0f289c28b2b2464032895b1286165480b839b124207844e145959232027c0328ff912b60064014817f030e3f942ca903692e752fc96b49439232027c0328ff912b600640148391257a405c08581870a5640da48cc94308fa24624a1c065128641024a9c8bb11e1250e04f80651ff252fc545897313b60e3480b83451455246604f80651ff2119429b889b82f640da1c1c47529da5092192c4752d85091e173901680cb00a403281730032256c04f89650216124c4bb82e712f612c412382d9064a14ac1c1817708ce027c87990e1008a587c0fb80a30fea20a441c820f042a509430585912216441c35e8686870700a403281730032256c04f89650216124c4bb82e712f612c40bb910921e6438402280a325ca559a192c065013e25944bb82e312f605cc0bb92aa8233060c0ca909c81570f44adf4065813e3f7488680ab064a04641c181ad156a254c032889b068a455a44dc4e92d5e4bac0524065801e000c032438381565bfc12341198156091cb7f80ab035a251c1928119000601041c190c5075b5a6497596e88707256c0558919071a255c08c8043064a006401482e7021644c424981e709d2129a192c0ab128e02ac7ee8465064a0e6c29c8119008a01048bf84b1219d0c960558247243a0e0c192804502310e0e00c802112b64b1c227809a864b452cb7f8345156a254a055c38301560e6414940ab813e0e0c1cc81a9034a02ac0228fdd04664d948bf40ab87060c9404f8fdd048e250c053800f0fda482c903928b013e02ac88643839fba091c1c1835b013e44344e681b1137e2ad44c043839fba091c4f1838322c20e3c1d6889a8707027c1c190ed156a06c44c049e39fba0e748b049cd813e0d14886489b92b624844e781e7138513363a3879c875b3f74123895b013e027449089e3138626fc1d68745295226040e68559257214f44e689e702361e74487889b28da1332a54c9c312b6076c490528b83624432882c1b922093f7604f94bf1fba4a2c44f8a8b12de0e74a54528b92b64be47ee94bf08fa270c94589de9fbb52fc1f5838f07223f7423e896ea5f34be4b31c38d07d54be6a5f966308fa4be40e896f987364872b31d4bf013e227c545839b12de52a629781a8a5f30064010809d017e4be404d847b113d3a3638c9278922f0cc438b822d05e9227ea5f8a42899f1afc14b43298b22533a192c00b00020192153c44711f904661238065014e1fb4056d20b240e002c00781b1015702b40ac4065814e1fc43f6920724161fd441c824712b6027c04e83291286248448b894729525bf41c7970513c6270c16583ad0e8a0c941538913023202ac004806700ca06c44c081cd064a06b40ac84f1099e079c4e744cfa57215644f389cd0e3a227c26740abae0a245c12387d302a60a8405542a785960d6c123809f1d1a0d2c870886105ce4274b3187d3018620341539210acc7018c032880ca953250c4a3895b1242029c123809f034a06a408294a921da598c1ef910cacc7027c3f993530fea219c12382d908ca0ddc3b085330ade07b40dc85792209592e13d80be8233481c9058118a953027c4a381a9013a06c44c081cd25ee15e44e781e71386457e1e283e89287250c19480a70fda482c3fa8839048e027ca54829122be4382a54d21d12b6091c053964b0fda482c3fa883900320084150946d050e0a241a2845922aa483ca548f94ac971fb490587f51072027c00c8021054251b414490fd08b2483c7bd94a98892026a4a1c943052d2476a02891ca92f031407452b1866a0bca08cc1192561250e0538247071a0e6414a82251286255c3fa88390fda525c15c87f51072557aa4bd20b013e44248afc2a1051211640d880b08653029c3fa882905b2081c10a859122be5bf419482950732091c04e94970566) (ReplayFast.packedGroup 6 0x3ac45bac6bf0ae62dd435b420f832237946fd820f0ae60ae40f64ddb808a028c3fa88291d5e4c746fb4b758f2a153a0aed21b02ba390a0b1ceaf25d639fa0aec09d008a058c6ed815d0b22085472d80a1299e1fd44338b750b8a16cc1b88591042a0b1c6ea8ec52e564f9421c846907f23aea72dc591042a01140c78e5b296905766ed8163013a011472e80a10fea219c1b8804501421fb490382cf058e0b2c6ea972b0d1a1dec3c0936308d2138427d815d1d0139760b1817702e6376cb8083eb0d7e02740c781891d023974b9591611d9213ec99f868d07c611a476192c90f2e29426edc1632e2e376a72dcec5087e02f46f54ddb808a02843fa886706e23af25bac3711d49058e0228b750b22058c3c38ddb01421fb43f8920710e2101c2498e5b0f0e3a2272dc493059e0b2ca7e815d09c214cc2bc8f009bb75cc4b8386470ca65bcc35f81771d39058e5ba8591042a058c7488e93299e10fc6fb92eb017a37820b1cb750b22085404e82cb008a58cc3f887f310e249642028407092639b478f937b1cb616ec6ed941d2e0e05940b18647138211a26edd7351cde10fc05e8dda9cb74dec5ba8591042a396c0ce933f1d62138c2b985190ec25c1c5c0864708fa1a2a78fceaf0b763c7c21f8df69cdb2dd42c88045042a58cc3f888711cda101a5bad72f2c661fd441c8f2503225cb416582c916ea0e2c1ce8c969e4b0b34b83923d0c8e4d847925733819e0674b994e6d892605cc0c88e6d1d5e5cd6067973380a60b9c0884b7585960b245ba838516ed37de05e8df6ae271414a444e939d264bacb894ec59d4a16ec7624e939cfe16ec74957318b221e1c022964b092648b69168406a83b0b3c16582cd008a0fcc05187f50fda20e43e5828700b65072b97c7872e5b1a34b95c6472e0f0b2c16680452e0d5ca6231868cae030b2c16680450d12191cb834ebf808a3afc1b8970101455c9e91d863cae4b007c0198236ae470b8411c5721819e05c2943c717250d5c7e36986e30ba15c7621a84549cdb06440c48e6cae371ca40978316ae330e8c0b183aaab3b1c9cace5717831e064475f4e91832205dc748417d82fa055a9fbc47127ed5c5638785d0ae273abc2dd8f1eae23048c0a356b185ce08e2a2dc12b28b53fce0258ff28b2b1ed42ca52f182ea4bc2a20c17b288120460248810802b11bc00a438385520e0aa21c473288532b60be8cacad5f00ecb57531d807a4c7251ec3211479250e43c8942ad2b00e4b4a55eb809a57aaa29c03d28a551ee1f9947a81970b3c065541180925042474c2c911d12ad61908ab49303013cb5843b387662602266c3b909995a962ff96a4ad4f1be4b5355cd86425732ae5c3b92b95239e2ff88e6a7df4fbc202570f83920f4405d5625866658926bfc7131afd494632f9250a60f1ca4983570d85960b34b85c653051908560228214a7eb4fd411c48319062241a778ce931de2027c27d8b1cae1310e4a0557078146486690c828cae0b0aa40dc8382ad87048c0e94e89ac963a2290dc04524365b0ab81c04f04f616ec36195bd013619142bc91e506821b5c39d56fd8f0e592a10ac0a30fea20a410a466f919619bab62c1ad02e1516e09384d32d894bae0c295e325d60b3c165945a950f2a1c35956f18b065bc2b7dc2cf059201040cb80e8ade318648f3537b808a0b3c164941709364deab5bc0532d6d531e02294c7282d085616682c900860852b61c2cb059a0a84143537b832e4dec3f85401ad265004af052e787e64b9ab57c2cf0592039609c80e4a68f067c9a35671888a500ab31c44f28054c7616682c92639083e16682c90086083a1b8c2cb0592063c1b8564b89f6068429c52238ae6138cb0047fd80ce11bc3fe9222abb31b5438495938bee18faab6c3410e7523ce2ec88c890c323cc430554ba3f620daa8fd3d7011553b60778034a9d3148423454d9819e070c280856d02e202ec1e887590d621eaaa62d4bf0c8952a62718518a84707dc2cd9592a83713ac3b9c7df11fe1dca9b9c46926c70fec9b153618d7e1a229a5c1752a954c6e3ef88fea5ff04e497cc17529d14b6e3858736a5af50343f052c38106002c10952bd8546564415f91fb10814aae1fb84a90a3e4dca2e0c44d0b824f42942d3d7014548861fa84e308d6203a90ec44d2b79484622685b9082543b623995649ff7014422284109fe74884202454d837211cc2b984e30a992a961509210954355b443b4a9d890a135a54cc4e32a492a4e21e940a95030e24a414a3d956a292caaa4a27819e05a2509c3f900f6506a4fcc127028d274e3578468939b1d143b949ab8e060b724b4c09f12633fec7f94921813e4b0a396c32b0e592426233809d25fe0aca482c85d108d212e1e083ec8057274c4258a3d21da00ac54e884b147a248455087c10de60c9c484866512622a944288a270e8a2412498c6f30e8224163b8890511e61cba490c92112620a52490c92112631a0c54c49219532212c51e8969044a24c4490496995321a0c94282948057212c51e809d005648ec17f82fd067e0abc4fc89aa8057212c51e94bf0056006404e89691fba26ac11e8295139a4c0417f82fd055e27e24e6c9ab013a1af415989f892d352fc233802b003202743438295047a592c4a1484b88ce00ac00c966310962a744f3833b24c61cec3858969052e0a4c34386350479))) (q (ReplayFast.packedGroup 6 0x5fac21c8fa8afd73ed4bf4c43f0876466abe8d7d10ce15f9ebe8866aa5674acc1d057e588e6203abf1c7672ebd5f86471823cafbf47247dd95d1234110ce0388432afbb1b943c44e059c0a380418b57db8b3e165c89a57d9805e007408854c9888e5322bebd4bf04795f563b48195263d5f4e2c894b4afa30114ac557cf88ea5f3615488fb91f6028abe5d71302e151ce05187f50fda20e490594732abd5f26be3870f0c895f1e32286430b06174abe2c34503060a2ca3354018fde21bca0045af8b7e16bc37757c383224ebabe0c177036a5a5a9d7c767275d55bea7e81b52add39fe02285330a6e124c0b98e7eaf7f2cac23e8b28af7b13ec0d08536a8b30b9ca2c55e5833e5792a87c5792a1d5eee2cd94ceaec71644bb1551f84ca547cadc57b9ad4a0ecc34b57b7832252a62b994a8af6b028c2cf97b3ae561fd2bd8c34505153a962808ea4af5f068c29d57ad833e4cfabd5d1c50b3644dabd4c64918555e9e21d93ea9bc311ac6f057a584de120abd1d1ff2a4d5cdeb9b87f4ac4f05dcb1394fcaf430f8c0f8579f87fa080401a41ef8aea0f8c0f7579d865a1cc2bcdc2d1021d194632884ed101d5e663048bd0af2f13ec0b854fd82ee53f2bcac5d70d315e4e1978316902313a4408579188e23782997c6ef0b7e4cbabc7c3452ba55e361a1876107495e2e35486b10c7957c6bc395f1288d5e263248698af0f13a424d81810a2d0b96172810caf0b1ca4392856aaf071db43384e5d8b36397242bc85711b14cbe18b8241265e18f2bc0c3c307cd5dfe1e182b0aefb192454c5771890a4794084573b82f25dc49ba973aa72b04cc9ca55718c9211b440755518c9211b442b5249807e49242cf826510ee3fcc3f59570a8eb00fc09c946f09360634aa8527ba8de49eca3a47af878e1ebabbdc13304c259523e4c5770f9157d6afa8872aef31d6c1ab5777836a13bc2a757758bda10d2bb9c1792ee30d141b847c987c61d9c3e4576f835a076cbb4521fa60e04440858333243d5db60f382c4aed708042c7576990d647e2bb3c3db2ead524e1519492aecb098411e576389265952bb0c34502f22e6a3e3c3e30f2e1f1a442c481110a128abafc6490cd95d764218f9507b65d5c7dc575b8f421d7abacc23d005e0442babc2a305815d563588434a90f0444017823e8bb715f4a4385daaadf07ac060956eaea75cac43a573d8b3e5caa0a0c1412e795d461cc823caaa70c34aa9574f906a557aa25c64d28955d361b58a3cae970b4416a823cae93000cb4c42ef844a0cc41cc82eeae8f191c33657458bb2486a3e7c2d105aa1b6437585cb04791326026813f019a042a139c30b039d04d613b8273062d01a60618069026a13243e7428f86860a3aba1c4b30ddd5d060ce816eae7f048c18b573d85ca585aa05d22b28155cee0da972eae73068c29a53ef8c9a50f29adc5970c9a4d6c00293eeae6f237490d535baa4e4d6caaf573587920ac290dc6532435507e16081ad283d5cc61739646ae5f05e49b7572d855a47e2b95d30f240151d60bd803f02720314a3a5721a60e00d2a1fc3e329f650fa451c1f111461472b8bc2a30d355c36454930f287d205609c934b10322054b83c82925871f949615701a9f619c2a82c64d2a095a5e1f1857503d95a3e91088a12d2d50ae2718573031a126ca15424184ea0902a82d5052639579627d85388427012c2cf95311056084aa92c18b03e1544e2f2927c9bf70a8c6fd5505a6b650f29f0c179068a574c9f08370a9f7538c1625323ad2e1db499154e3a56a20faa49c3db02f20d14160828b107950760c6941ca8b3033c0ce9616a83b126ca2c4dfb9bf64d6ca98537b8a025c829b0c2e7028d4c762cf866aa5d7553c234521b85461a6284fc3e305893df602782949e4b22244654f1f8f0a4f92780c4fb2a253bc62bb8ec987be07b2762c06b00ee1152761c18902ee064484f4ebf846a541275ec01b29253aee02d949927353ad6107816f01a652ba758c1ab2e4206a2757c4e9030a1462752c1c31d3b02ec01181709d27118c3454e918e4e1ca403b84349d131a3cb47868c9d03121425b4e7f814e4b942014e6f89d2138c7be4e6d9dfa126c7334e5d83ee3fca72dc727086937ee0fb94fa9bef0644a2c4deb8d0e118c2994de588da57926f0c4ef101d376e27186532a4937563f887e50fda48ac23593eb0bfe10921b8c4ef036a056a163c2d105a60ea2107c2d705a605ba0aed21b02ba390a0b1c64728d105760b1815d059e0b2c166804507e6028c3fa87ed0fe220e443392070f9621c402d9707050e5c3422d8647053602f405d81ad02be376c149820f00c20b1c2c885bb080a10fc77842c7813a0dc41638dd51d023b2427d86bf29c5376e165970708b6057402280a30fda481c16783f3059a1f2c02d87f510720a1c14d80bb035a057c05e882902c60a446f081a11bb537866f0931d1cfd376e0b187872e0e191c27d97310a6e11f43434b758b221a1a0b1c04507e60b3416780a30fda1f2c02d88870fea219c41c82cb02c63afc9759707247a0a1c22c845b0c8e0a6c05d81ad06e23a040e18ec916ea3b0a107c3711bd5058e02283f3059a0b3c0ae80a30fda1f2c02d87f326a6221c3fa883910520b2c1488ddb25d65c1c91e828708b2116c323829b017a02ec0d6820f0386058c98e8de0841f0a6c107931d1d6a) (q (ReplayFast.packedGroup 6 0x4c52ab1c4752ac54f6621f93d8acff1a9cb3f58ff885a01e4a2f58598ece6162c7ec30d055d63ee2ec864908da1a62c7cd08108724222ba8d751047563de35498f587a21eaac79c70f2546174ac71c20b22871ed48a14cdf8b3e531a668c6ed2699049666898e319be049466057abafb65eaac78d26f31e263be3dd98eeb1e31ecc6b558ef8f823742c76c7b30f72356ac75d1bb22fe126c86758e986121bb426c58e58802460a806d8e52019515e0229457080d639ec72917b0b324012c72c5970b36403ac71ccdf19821804670552baa561feac70c4fb033e14d2c6fc6ad04b661dac6ecdf7032254ec455800131b71fdcad256278a0a589ac0ed81d2c9551ce1509472b1b33ac43cd58d78a02027c58e58d585fe61dac69d59929394ee615196e907c64ee2050c04507e613a405057398af25ce2050c80f0fda0282c68c01700f6518c20958cf8c924f1ac66c70b0e7162de0e18568a70f4e1cc5b57c3add21fd43f9930f24b250cc22d97c2b1970a84a1994e326856326b3894371ff5631e2bc84f50f0e068c29b57558aba5d52c62c5610d6d220e2bf86670e86220ac61c039014d630612b858b0be562fe0d8887cb03b068c067981d1e0162f63859546b177189c39c574d86761c2439d564d8f825d32ad7c2db2b5e09c20a0c31f01c20b7a09ac4b9019e050404f98193172490c027806d2c9a03fc09f8317026a07fc11e80350e2a4d8ab26c4b9019e490ca5c9459096e121cb2658198da26062c5cc6ed0db212da82cc5c72cc506560c1819520b1512602982e7047d058632d858e825304a40b080f3289162de1fb95bab16b62d4821818921a162d60c681911fd562ce2a984688143061405058b18aee5e82c57c48d025603529d1c70b0e75206e40d883b274562b61e383c10ebd567e3f780a3000e567ac55c077086162a64098158a71f02749c780bab14f001491e58a585aa0b44029823c9cbb099c72e4b5b81c22d6ac51c305055d628613287d6adbb027416a82d707f25b72c4fc6592b75627616a82d10b8e08f2c4dc1f704ca626691e82a310660afac4bc6ed06123ba426c965cb0a70274c294e159c2206c470a45958dfe165416d579b85465e6ac4ac2910745624e1518f269d830994ac84e838b721a1a72fc2d3032206240bb8ec11cbe3c04741579b8542395aa82c1a30f0e13d429c53ef84f6172a799c2a12a091d2e3a593ee959b2b340ee81d517512b3659081d915993a6695a920097630b4c16b8e9917623cca716c05509625e6a163c1a3058d38560d682d305ae384470a81b902e214047165579860a0c2416982d702d255e4107557baaf61fb2914c2d505a248a2c48c1391ccd0b1e3c382c6a86b0b5416b83f92869614e0359852976314040b84b9b97620d945cd588b8342622ac47c2fb06120522c46c1490211622e27d820eb113042c1998110b10f0e7411c5885a95a1e0434756cb80ee0fe404e965d08624c1c2f396cab10716dca51588182ee43fac3fd1ff2a595c8603b83f9013a5974b609720a1c705dc871587d82ee3deaba0c7ed2bed2086410808aac4f033c1a79740a94b05dc277962708e2028400894a4b0f71d84993559b8dca566ac3cd45f0a7161de2c485f0b0eb1c5c37757fb831a4082a05d7fb2f520004a0588caac5b16dcb16587382ee43d2c38c1c3017556d628081c30acd19a69fe8057082e16442da866927ca56d2c37c7610a392a4e0308a92915f06d49a584ef115d61b63b0964ab0d70d0c0b858698b72103ac33c43b290161962618de4b0c714040e1816ab0c3070c9bd585b807a616ac2fc0cf2e815c2e1a2970ab0bb13a40bd93aeb0b709a424158598eda4582c2bcddb114252a217bc71305ed6156a57981ab0a70fdc0289320b0a3232c335584f937a082c4ea584d824e1372b85c1f72e152e7e1a28b9eb097166c8e85849a05a10e481d58478ca65e42b8ac3fd08c21a2cb8a8688915f204c457854e91e7166c479501b82f2406ac0fc191303d3d0679f8f41062d4ed6144840503e64ed2c22c123039d05f6062817cb087082c89a58418f0e5ef2c1fc55909b15b8e32492168eff1dfcb71583d841623a2c1dc6d50cc560e625580d10215521e1739486b06f36346c386031891521e029948682b71ba42e8415782ae056c007845b051960d602e94ccb06755e40b758318732043ac17c49b236d240e0d889032d31521e20284030b22124ca43582d86fa05c2c15c071089210bac14c31105fe051a64dcc150416326a12cd4e50f25095612a8259062d195e32b8882b04f2c7422a58258e0e1e32c11c45708b24e8a9aec76b26b960862318538af9f194cbe753cb8af24f2ac0fc177222156dead595b6b03b0e14088581b8f0e1a32c0cc6df096d152e3cb854a9d131e1c74458178682051ab62d6c503d16056a5f873b0e1208f2c09c3c70d6d5e6e16b979ab02306749c9580f8e4e1c8c32157cf808a5f3ac06c2d105aa08dac05c189031e3d9ac04c1891edd3e5e0c781911f2d601e39d8644b00b09a4ac8580387fa16242345801a4761cec385853890d34d1c78088692bc953d608d94f4af270b44bc94ebb9d7602eabffd2a701415ff60d08792aa2701d4a8957fb8c924bbabfcc4e102e15fde21d91a2afeb1da4baf57f39f6610ec8cc57f19f625fbe21d9196afdb472421f8fbaafd748247dd57e9afd2) (ReplayFast.packedGroup 6 0xde4199813305a236ac1fe809305ea03ec780873b24ae01b41e1846909ea023c1fe80350b1610d435d86c5178644d49258125086e45e403791dc824b45e489a812523bb4454c9a91dc824b167c092524ba09e4094c24924a80db0ff4168979300da080c01a525784a209fa049c6e307fa1ba4027925701263a2623285389b574f94c194bd3b28e0fb210dc3eb071e0e4407f853a8127013c049821a840b0fac1c6838f040a03fc7444205840a0fac1c88379071e0e34b94816d078a2f12102d4c307d60e441c692bf2f2e527c16883332e52534ccc28097011e02541c8838d0d1e2f4c6d58bd5071e0ccc35f86c3017a1a34471865b30ee2d9cb5e820513f2150c825909128da46aaa61c3eb07220e3495f94d30d1e530c471929d012a025c62286bf30ee1a32102c2e7040a53b2cc2c3c52e3615940e754c38d861a3aa4fc3eb07220e3423e868e81ff0ccc07f8146a57f0c2c5e2529da53a05ec8834dbf8936440a6d5c4670d19367e95f8fe497ab11843464bd3ae5215a2075c197282e530c0754bcf85461f5a5e2c33307d92efe5ea8bbf0a1a2f125dbc6030c122f3a5b9c8ff13991cb604a8148877b2e245be8b8b16ee2dcc5c38b570dfa1ecc1de88ef0e592ed63df87b517c92d9e5b38bb496db2edc5b64b6796ce182ca4f4b6797a618345b34c658bf217cc6224bb598ca2ed245bc8b71b7d36666cc850f0a22367a6cccd990a2636aacc1cc510a263182cc0c14f220565fe3df91bab2fb0f140e74be78f722f9a5e5cbc917961ecc5e6577580f65dd2cbdcbdf0f662f82cbcc7bf17bd60de22f8534af9b03bc0a3495388ea1924be6476f92a61dba878d00d2049406e200918e9fff43c480d8ffea1e305dc0c790f0a29b16ec3224c6f98de45348ae4c6f8ed61da48c24bdb97b660dc300860d18dd2f665ee8bd916d565361e28bba976f2edc300860d16d12ede5b08603176d60ce248875f0ddd5e5e39283c72f2537163dc87bf1b89371e1e1872704b65e4a5edd8371b8e181463b4bbbb066072a5b6cbbb16da18145ed48b7916e65346c351eb812e47ba6ded1eb156531c60d59797034931a63d98c6298cb2d843048bba988b311463285fd0c16181c6384c6598ca18043028c6898cb31943068dbc9b7f36046dd86011b7d65363038dc6b06760cc0b451eb8c1226c25e1d94d23d636fa5e0c5130a2229aa5aacb5518de17f46244b558bfe182c6c34b4f87820d4a2a1cb4f0a862f042a48bcc8a8715142a18bc2969f2d445a7854116a965ae214934cad9b2e045c4850d16f953b607d94ec84a30944cb54747867a59bc04a96cc877b1d1c48582a3077965de231856d0d5e63d2cbac66108d1636ec6d88aaaa770634a9d4ff38b3609a47f9520da41a539aa58c0452962539a6eacdd5299d65ce54395bea96700fca59933c8227019c2378112b2e31cdc43c87070d0d4e0ead38191270565be67b8d010f7a3432cb6c1b92ac565ae1268034b2d30d8c06e89aab2cf1d543d4596583463a22cb1c3f31bb5658635f847eb2bf110c7d45381808a4e04bd44827813a209ab7bd87f01494416b7b910520d1657619d9800842f00f40414211842e0014108595b8b3e16648c1532ba65645e2cacc5870409655e2ac952eb2ab1ba43718506b00b00f4c0259538aee15d48d959518da61b8c2e9594f8dd21b5425b594db29a319c2fd8c6eb29b18243018dbab2975fa48bc442ba60e00d4215813109b9652603f8148b087182cc21594786160bf413e54078ca6501aca2c81b11a920aeac8882b240153de1fb956929ed4deeab4867b29394dce3bd86750f024dca8f1c50126f660448f159438cb25272ca0c05507ee113cb3184110e2a55a425694f6b27f1adc359825b0be564f627a936509620fdcb9c950f293a1c3c3a786790f1564ee261854d88e606442a6593980aa5504209593782ee64dac22d657308964de48987ed2cbd64d60da81772552597ac99c75531ed64c62bc847eb25f1c4493c592d8936488ac95c2ad017564a6244848702dd63c62b3856b09fe63dab26c609041659323bcc33114551dd621485f506224ba2363c7750d8e1de2c77c2d106620c5a669c3c503a5333e3dd8c7697ef2fdc6678bf90a9233725fbccd317ee15045fe4cd38a861514669526fb1e249bcc778d6cb24f0bfc1888148b24b0fdc2d894a2b2470144222807101356466132826f226942be0c88189215d63c63ca98f0b1db1eecc76540b8872502ab8ac3f72e29544e13a9512a9931b04a644de187ea3782034c1b700d1240623a8900b17716ccc8c589d867662eaaa4c0cf2a91397e0c78e5ea453015c914551780ae62720a0c7050281542627e9508825704aca8b570388a65c0aa88c09f2a21532e16594caaa9b00ecaa65257ae96495a42cc46d10b1553e231954eadeb1d5423455878932176a3ecc7d90fd15596132803923fb56e48fe87f100165bd243fd587122904d6067954902691536ab2854d0fda21fac90c49331b9647e38a84ba82271adc359829b0bae044aab8c3f52ae12a960008005154964760d88b50b10716acc41591b880a229c28c5919840217a40b059178dd21732a03c5d90546501ac8aca87055d644e3598a8727916446922843b25ad643e9219450b21b1ba436a84bab21721e496d9414b21311349be59078962641602a967cb207111c9be5901889a))))) (q (q (q (ReplayFast.packedGroup 6 0x1f437387ab2f36098415f883f0fde4ad43368c8b044e3a546898a0714124c82689c7b30f6a344a74ace37267a3832645c2d505a208fc6488c95006e1ecc0518e3699070c1437387ab04c20c1c15b82fb04fa598cb5e83ed052a3a24bcd8e151916320c6488c950f763ae2645d79b1c76167c6454e89860e0c1417d83091e823adc72b874b1ded38ee71f8bc51d99385672a8bc51de9376e30f93369b8f4f5cbd34ccd809e5d2a632c57d118622cc2d34c0d852a3032419c83305792f16033846f054a5b5a5d8c3e318252a9690092e32d551f3e33585912cc517365e286bf18ca2ec42e682611b8e1f3c15082bf107e20f43f7922524162a923e7ce592f860f8c72593c10082011471d93591c7d17363608c650d7e2f145d882d505a2173402787cf047a113c2c88411199a371e71b8e111c2a367e1f1944c999b48046e288d51cb21fdcbe193131c9612c471d45cd8d82319435f8bc517621b6437585cd2cc6333489a8e3d1c32584c6e24ccd8d82319435f8bc517621b6437585cd2cc60bec18283ed1b3e33347288edb0b3e3712666c2671999367e36c86eb0b9a38dc71798e704ce0f8c61c4cd5814656e40228ea6976338cc72a8f4305420f8cafd81ad036206e45d84bc58d7e31943608cd51c663cdc5e2968d1ca9335617d8307050633546cf8dd71bb2371690088cb11aa482c41a87f7154b2a940514d9f9b3e37147084d9f9b3e38bc6e2d7b32679367e1378d9985424804a7182be99ab366466a8ce18b220c1c18282fb061238142cc85971bce33246f74cd580ba3354717933d0fea1fb4987864d19c136662c88e510b32165c71e8cc91c7d3386903920b0cda1d8466a8f3b28661da47908ec731163a549888f310af213d429b81a325e239c266ac5910b32165c66a8cc92d1a386a66ad68d1c31332602b974a98cb1afc6324ca7907e4894a1e4c659e1e1b0437586d9060e0c1417d8739194e172c63280bd05061f3c5df82951836307c23e961318320fb479d87c51825319605e801f002e1b6436086eb194e172c17d8739013a0c1c1418cc908f63194622965d0d3e1a9c23480bb0abe63a2666d613052a306a664c6c11e11329e36082fb0db21ce43758307060a614c1418ca700ae17345df82951836307c23e847b18320fb460a8c130c0e1f1479d4ca79e1e33243268ca6999311ec2094ca78d82614c2c88ca71c02563c7174ca7adba614c6f98e2528fa3ba25fdc601153d2f1635f8e06977f6464183830505f60c2470282671bcd231671f92291c791d2e150874b11892ee62b183d3025e1eb437284de97570eec08b88529713170ca7b406d80da47ba5c3c6b50f5521860bb91128e2f2184398458b97ba2dac3068bb880db0fac199936100d9086e022922c81f70fec1fb8537097d03be5e3997917b9023e47b929f0d761b12036c33300da023c1f6830b32b1023e19983eb06f201b494780ef01f60e441f6830f253e1c5c1688065011e086c2c5803517071d7c9b14b7d8c560fb4185827e96df6084b7948f787860fb2195c32b0c1a1cc2448c17b1ff11e76c40902e8dbf61cc81042eb85d65fec7f046cd9d86367a07fc75724a501b607f806c882b1b7c25d43bd82f66472102c64d319501be0bd818d213501b603791eb07d601b4102838d071e0e44199872d082a2eaca5f83bd0f3a1b34827479d97561cb436690530ece338a20ac3332afa03ec1f582e70e5a01bc8f5841500da08141c6838f0722224480290270f3a58c2448c20507d655f4173806d201a47ac199872d00de0e341c783910f3b2dbc1dec47d298901be1f58379071e0e3403783bd2afa1e7407780bd329a289c6538b8333022fea3cec3bd07d655f4173806d00de0e34199872d20123d3c1328c1a877b47acabe80fb082a0fac173806f040a45d48db859f22610ee682290210b3e4022036c33300da051a175c191031242da036cbbf23d601bc10283eb071a0e3c1bc8391066603ec07782e70e5a01b417584150772607c513985f329a02d410d9533188a06448e843b996f62e0c5be8b6720350bae2fc86410c8a371c94f847d16de0fb41e283bd02ee289c888406da3d603ec20a83eb05ce035c5df806f071a0e3c1bc839106660ee40c8879d00da191494f847d07da0f14513987305d6167c87142eb994e338466a8dc517f6053c889406d87d60bac17380ef01f60e3c1bc833302660b447919135253a656cab2809f144e33347de83c500d91e7619983eb07220de41c7838d23d62efc07d841501ae0ee40c8806f07da0f14513987311d6165c670860d18351b3623e960a877302945c38b7b17062e245be8b7712922d5c5b387ed0dea10043a2832b0e624a7c47788f11716242c44887b307721e74ae48ddb094103ae02080ea893f23dc47888bd1122169c366849e977f1c34199873a975736645df4b6fad9a2dbc5d58cda96df144c2888cc88a1f143c5e285110a1a2d8a287cc5518c2143c5b74dab8f7e1ed46784ccdb0be589ca444bc5b3062d925d5c50f1999162e23396c68437119422f8034824b19148fb863a80df0ccc10d94d32afa0fac175873b00de02542298baa80df0cccbe6821b07d60e3c1c8806f0af24794245987880df0ccc0378093861e0fb2037c06f078e2f12037c3eb066601bc175814680df0fac1c8838f043603fc74494d32ca260842b78205071a) (q (ReplayFast.packedGroup 6 0xac415188ec919b0bec36c87391e7623161f19270815f02bcba546eb80725e9216ac2d51e1d1656717830705f602f423d8dd7050662ac1378e1f0bb210f462342d58b9a1b9c183830505f60ac4326847d05aa38d415187ab07da38dc1f1934319fe33e441f87b511990b5604883050b9a0c1c15880bd0b2a0b5470582a31c1a2f149a1988b107e378c3f795f885ab1654048847b060a173418382b1017a193437386eb0cc60bec18482d305a200e499e93270fea1fb43f887f30ec24c3c421880926a619ac2c882d507da23147a2876907c63b2cb70988b074a068c75b8e9f028639dc2e081391dbe2c6c20092f8918b0bec18283ed013a0c245858261118a11a427084f509f655c40e791f91dde3be4be08e8696170a8c15f48c5803e4ec4ba5829485ab193499e87f5261e19ac2c888390fda027418382fb05aa0b4499b828331562c3c5858ef32dca55c489a84e127c608f22cac09108f611f42e680bd0c9a23149928b0d2f861652587cef728fa3ce2585c2a3262d16567a28e0d140e164437386d90f120bec18283ed0f560c1c15886ed06120b4c1688ea122c23d1470683a507460a8c0c8819d052a51c40a18e7b27a2165409c8ee3097e10045854b0d8b9a193404888c5264a02f40a68185014a1fd498788430cd619b4a1985910ec23d141518e0d057e0b04130826507ae0b4c16891611d720e94c5281a6918b02442e680bd1bf2624c99e87f510864d0c79547d1888662aa15bc0391b8e028a057c6813019024618383050b9a0adc36c82fb061202bc3e885f92f3623140488b0f1e81024646285cd012202bc3e88b0d2d7a3034bcd85f9060e0c1415b86d905f6309477a8e1f0e7223b4be7844f1d9930962fc86d905f617646148c8d1e1e1a0439c8d150c12346a606c0af161a5af43e88091060e0c142e682b71c825e6c2e68e570bb230a464682671c7a33342c886811caa63eca9e88d8961b02bc3e885f901220c1c18285cd056e1b9c36c82fb118a2c3472a8dd904de1eac39c8e592f3630c44768c2d08ee1ee46134b0d918a02bc3e885f9060e0c142e682b70db20bec1848c0d04de01746458f410e725e6c5864c0d918a02bc3e885f9060e0c142e682b70db20bec7058e07054a2c3e39c8b0d88f623b2584c6490cd6232c46a920b0fee480c00080a2940f61fc99e48c5815e1f442fc85cd0cca1b12057ce450b9a4cdc36186130bae02440578ccd2cc6231479f82a11d6611d4b6448c58b9a231471a8eb71dbe167c50348c5854a11d4324869911b21fbc95a8cd51c3254c470d40af8b9a4cdc36180af1c16383470382a5161e375a057c3050dce173499b87ab0d860c1c17d8309015e3d047a28e35267a1fb490587f5261e5e6c326920f2c4650cc23981ad16191f4623d87d0815f0a940578b0905811f4646287d1311d2c3e3248c0d0b825f3c6f74b09a84e1fec40087ef256a237499e8e33120238dc3db975e918b0c1437385cd0f561f440488307056e0bec18488c51e7239447028f3b054a509c4008843058211f41eb8b08918b2c3c4624c0d9bce010c99395b90fea210c46e82c10f6e24025e2ce071c1a1b9c36c830505f637b41f3878b19f92c3e36183050b9a024418382b72f362c3c7058e0d1c0e560441e9342961f1b0c18286e70b9a1eac05782c107ae2c3ca1387fb0fde11f45848e94961f173478940af80ba0c1437387ab060e0bec184883f107a4ad490594272c4602bc7a08f45035a11642399433161b3cd4b6c8f26918b0c1417d83ed1bb239642e686c3060a1b9c3d58091060e0adc37588c5085a10c4010979b0cc62c2458e855131d12c26cb78bc501022c3c58487bd16192f166188c250f7a309a462cdd91cb2173436183050dce1eac0488307056e3904bcd847d32de10ec71f88c52452099460647d1ad7a1f445e286c32d7a173474485cd2f361b0cb5e8307060a0adc6418e551cb238f4720864908da37ecb728e3f106a4894b3188cb11b2164431397e327e64fdc3388e4b1c9a15e46894c838b9a5e6c36196bd08ea320c7558ef51df237ecb7295811d9a4894465883d2cc62364160859127e61edc3384c838b9a5e6c18286e70f561b0c18382b7242a200442182c108fa0a5464a8c890f7a3d0c3a58eb8978b173479c8e511de644d4b728839100224523e8c091199a013cc0686810b22081c3e885c10b9a2f1472b8e55118a384432997e6978b17345038e351c66194cac09850940f17346e28f3f2f9e45ea3e8ce511e6e3714717459599ea33dc6868d0b1a020c6c2ca40918b9a376c17d83070fa20a0cb5e8261060a0adc36c80910e7a11ec503979b11db23b45e28c851a121a042fd8d02978b17f43008c910d023462476cd05191a346c34086071a2902463e885cd05f60c1c141827f060a0adc37586d911da172c1fb82290b9a0b5cbcd89b9012247ca476c5cd04c21f4417d83070506376cb5e8a072cc623b471d8e152f52502c46a8e41108a593a476d663060e0c1417d83091e823b7c77b8597087223b471a4a079e7239445e28ef28fa317346ed82610c5618d43618c8304f6281c70587d11c6933f61ee876919f9281e2e68ddb0c5618d431b86c31906281c218805b04f609846458dd91c221f46bcd87d12679322e15284752dad281e13086c30b9a376c3158635190609ec70a847d0c920c1c18282b70612) (ReplayFast.packedGroup 6 0xef400b8f7d017602fa1dec3c722be0fac1c9923101f60fb41808337067611ec47c850f0aba1d5c3d586a5085a1afc360847d31ee13f427a846306f61e6c3928091077a02fc4b180bb0dde008c01282950b1e16d408486cd12490ef605e809b004604243668b6d220e42248e491b50aee0ef24b1c33b066e02fc05d8023004a0a540848a290d9a1724492cb6d220e3ed48da9179329649ec864450f8a1e1184b45450f88fa159c23483fb0a1d23e6010801901364b1a287cb1d269903ee1f5839306f60f1c1f6830125ee03ec2878bbb19a600c42b093088a1f03ec35486a5078e0fb497b833b066e0c64180892524620fac1ca839306f6457c28787ad0ac2156c2b18ea51b4e2b2c35486a505964c2429b8031003e0424366896d128a258c48d894f243e2544301811b076a23e2565c3c707d60e4c91883ed060203ec28787ad0ab6158497b833b261224e44ba81e3151929f6381820b2b5d28be4b2901e94533acc14a450f8d421e8451440fb878e0fb497b833b066e0bfc91883eb072a0e4c1bd915f0f5e1eacb1f8bff0a7a15842b186d30dc61d54018801f23e605bc084853701f6143c50c893912ea2af453e8a7301ba1bfc5e094f48a1f0d6c2878a2f0d021b344a8896b176e60f2517c3f70d8a47dc2fc85d30d9a081c4748950924b28bc56583c707da4bdc19b831924620fac1c9837b06b6457c4928b1894534da40e74925878e2b2c1f692f705fe1b8c3ab875523e628bc19b831924620fac1c9837b06b6457c5ff89a1145224945058adb12a92c663d687ab0ac2156c58c892526112c6658c8b9103c6347a58cc6a50df22c6406e81e305ba30cc69988490c0623c4ae64b1992aa4c22517c3c715960fb419d923107d60e4c1bd8b19174228bc3d6855b03c634da517c3eb078e2b2c1f6833b06f628bc5ffc7550eae0f1c1f692f708d12c5638f8b1497570cec39d4b9d81ba41b25a5c33b253d2b2e1e3923115952c561258baa959711f45654adb8df2037430191d095970fac1c9837b162a2b6c56581dd16952b6e0f181d915b52c561f5837b07262e745ff81d51629487e124824b16b1143e4da89a90a1e65fa8fbc6c508f619028f9c6a5163a17da2dfd3630b7e3aca8eec6f901ba474696895cc91f323e4ae6515f865e0e341f3490d921a457a888c6b304b61ada871c5c70d113f7e0c681931fbd413e32c86bd0d65409e25584b32759406e8c2995b223d22d61ed818f11691b2615094730b5319340028001246d16962d286c90b513b7e028841099df33bc76f44df8ad2137a804c2910d1d2dbe3c38b6ea00b07ccbb24f458522615247ec8fd2872005c90f4f43a6ca381ca094dfb89f21d3c29c4b6fade637ec5b74f4185ce0a441d54f3f9b5e36c43e08d569e773fec25484af2ce201c4222805108ca13e479594352b0a1bba79cc6bd2b8123ce13388f29e6f124c9ff47d785421f5a79ac4a91e634f949754f2b8e521c9c2164f278f0e1b1277cd5410d0d3bde361844708fd36e61408ae69b6f36dc6dc87c11ab93bd69f284a926e25272779c30105fa074a777c40924f13b8e07182dc99df33bc65c87b3196d33be3dd87b719dd3b7e6798cbb0f8233c2766d83102153b2e02a84b130393b1e27b846531053ae6ab499429d6f140cb544eb3865e0cdc11e415182a2203a755d55d24ed3a9e14894489caf10e472b4ea18e2212da74fc77d0f064d8a74ac6bf0d15329e65382be9d1300fcab942f38e260bca743c74f269139ee18582fd050539de34586890ec21644c8d4e7189e24de272cc0450f0e5f4c3434e578c9a4bba72ac55f2d05390630f91e69c7b092c34988e09c77196435f99709c6f138cbf24e358a0205aa719c6492b9d387e0cf84fb268e55240e94e198a9e0a6c3ca86b6889701c4225809a9c2b04e48564e11b1521fea705c1a12b45381e068805303460b9c25581109c0b13f42344cd58d8616dc66a868a97cb122cb544bcd89a215ea5e4cbc9175e2ecc3dc8ba897932f345f287bd17912f363dd87c5179937ee23194dd2a39220e37d88829bcf110ca484d13808a344a6edc473054a1e5c34e4dd985424d6a6e5c4a9324901ee03d85ed0861371e35f86b69a370a8cb644d19ae6e028a68ad6bf2479344ea0696088ff30174b0c87f92405342e2f198fe9a1304840a34d058c9a4f1a681c52d0a4e14c49bf4d01895e4aaa67fd6630b06632267ec44d082533d6c5380a299ab1df437743b185920ec49098c82999b0f443a695bf056a1e34c4f878a992b0cec39c4c91878e4f22646c2e700a65d62642c3cf2e7d320e37f836b05b5311e385956c8e8f0cf43a380952cde081c1888a3d0bf20a0a618c70d256130b63a3966f0432089c0904c298e1a0cd417a4131826258aa612c70b24f13036381820b2cc209c25e2c4852c752efe085810f05ce06a2587c5f90d221e5c9648d911b9618043028dcf0e7a31ea586c44908fd2c2e3b0945491db1b64376852b096d2236329846d1119233613098a48b9b192423a888c8b2b0b4c16b85012cd90b5636c960e815f01dcb2e861d0869024604885cd015e3c4a048c5cd05aa1b0c99b809108f662aa057c3050dce173416a87ab0d864cdc048830705f60c241f6847d017a165414188ed1de638144668bbf2a2e02bc76d805330ce39c2476c2fb060e0b54361847b060a1b6439c85cd266e))) (q (ReplayFast.packedGroup 6 0x3eac3878c090bde3ebc5878fac99a726ac28a8235009e16cc2e385bb0cf21c3c33f8cd3181217bc68f843d1f4e3e845878fa49a3f347c8b54cd397ca15bc48b80370032171c33c876117fe2c7476b84e119a5347e3878c090bde45cc58791709357245c2e385bb0d0a19fc2c889ab194e34365968e1a93572f942b7891700a600dc2e387611356329c76c8e611a1a3b5a653c67f045e145411a85b30b7619e45ff8c090bde329a4d5c515122e08d411785c70b7619e4342867f0b222cb46538d1f1356302268fc5b30b762ffc2f74ca7b2e22f6a604d111252e1aca28acbe5122e014c00f8037003216ec33c87610a2a329c68f8e2f1c623022692c49b2bea504268fc56f08d262d42709454994f245c2dd91b48a2b2f9448b8053006e171c2dd87610b2214548da4bff8032005c33c8bff163914562b78515194e462c85c8d0d89c6334e0cb9454994f531c8644515a0863fac812904b09c6126c28a94109357006433c867f163a58744d54c8b846a19e433f8c2d0d65321623584249357006433c89ab163a1d44b544c4fabe65042619c57128a930b63938c0d803e006433c8c0988d21d3c27e96a897ff22542174bab89fe5aa248bcbab122e2f9633f847e978317cc888944e977b0a8483e4bbb90f22f6a5dbc5210a5e55725d5c01f003219e4a7449178b2219fc38786850cf216ec2e38019009e245c00b85b3304e22549f287272e392e866748ced0f72336251ec26f2885245e21b878705a60bec1828a3d122e0f9c6f68e0d1bc60f74b354a3d89f6609a11ac5c70b761a1433f8591147a2e8411a4b6d809e2db25d0c305086e1d34027801f00321eb415a989f16db2cb45aac9171bdd2cb6029804f122e375c6ee8ab1a98e37e211aca3d0e9a1c9411a801f003216cc33c86850e1e5aa4702846909c232449f292950f1a2ac41d04adb809e171c2dd902511763d2255dc04f0b763d3c45d9042956305cc21b80370cf21a1433f85911502533c81b9039208215c473b4a81809e171c2dd8f9d117645e251eca810e9a1c942d985bb0cf219fc3d68305147a5aa2540c01f003219e4c5999610cf2007c00c874d0e4a0ad41828e052d51299696682fd056928f696489ab003e006423493c913c70c2c2f98a869357006400b842f091653aa45dc6850cfe08bc45d491780fe0bec1838283122e22ec7174917860e01fc17d828329663b6c45dc26f18392256394875117c9213e75c84128f4f17cc2fa85890f4e1ada363c39f0d8d1f565aa8d8118ce18146dd4747805629743038ab08e5f322c15280010fa91cb690693128e1b025498646f788da502237ac74d0e0e1e2a363c53128a1175619b929e8a231c242e544cb940a1f0450144a3a15e3f7c80c43bb8a0262da1b6c487096d0c9e37b873085bb1c5477742438de61efc397411d86b60faa07cc0f91755046e363962105b503e6378870d0e1234946c282c902360d0407c8d49023a313c18e820b1a2e17e46c8861b1b161c7c12488f71a1a090c06b8147028a0eec03f882d2bbd090e105831d05920b7c606884700fe0eec0a4411d9fba364207cc11b0e1236143868d250e0e365c18d836b01f226ac64180d70416313c121814481f3046c68b80f9189e18d46c840f9908e230407c8c090236345c3838d970e1a349418d87091b0a1b5c1058d910c36362c38f96a5049210641d89659023a35da121c095023503e608d8d170bf21c34692831b06821c246c286d90e46048cb88814901ae01fc12180f9189d090e1218c0c82371c34692870b1aea2cb407087071b2e1bc436b82dd1a92571c423884f250222540f381db1afa30241778d770902046c26584a30a7a14242bd42ef825e60fa16ec33b198e0b749608c0885bb5bb459681d517790a663268ca681f30cf439640f59a920a646928327198e03d41ad82dd1b2e0db41b08bbd1a6203e455d82ef0da6313c15c95231a190b766bf96f9177a313c1af8ada81eb0a6469283271a9235f416e8cc71b2a0a6469280f511e222ec6a48d7d0f8a365c379916107020e646988bbd0a22273216ecd7f05b90c9e6be8d4903ce2cb207acd491afa1f141938a6714ca59146ba872f0e661bd42fc8d850baa313c48b8331045a03d408392568bab0c9c39786f51b0a1ccc3018d911b1659fc5b642999b2a35f46a487c513c6352414c8d7c85bb07945de42999b2a0c9c37c829911e2212416e80d705b6081c0f38b2d05b21f143a38c4f147a36446c28cc70d020a5214cc7c514ce29941ad836906d60d746638bbd1b2e34c454087531a1a278c47888490572313c6c886830532081cb5380d7185a2cb40a08d750a6217521ddc11502460eec4294a3d9a4a082c6ca8609174228f43e28d7d08fa36425d0d64d1b2e0d746988cc715022db615c8d0c963304e4b2d4243848609146428d0c95b70ae46988a811a191cb6091872c87770eec6044acb8e1262722eec3230afa0924105870305b6211c42688c1117a239c2ee85a30572192423693f31e4a19b2514c4f50a6d25b608d885292d71c2c64a4963adea3622492d4f90175248e0408a7c91f30c7c83640df81c6037c491450f8aa632421dec94512a2082c4b540fb878e0fb419b80fb246211ec47c83bd192249ac3d787550d524c249c78027003e026c05f43bd878e48c41f6833708f623e418080fb0a1e1d5cc7b87ab0d7e) (q (ReplayFast.packedGroup 6 0x1a0c55f872b1bf211dc5fd4c838636320a55fcddf05221a0c3028df103d61afc6f783dd157e3f745fd4abf957e3f7455e4abf88ee07ac7ee8a8d14921ed455f8ac09bf317ec54187bf1545377e2fc8605050237c46fc809917f7377c5fd8a589bbf17f46ef4df99fba18166f885f90066007c6fc86831c2617fc3018a9f11c64b6c11e85ff14da181452c8aa308be0fdc23b8a830a66099c286911e9c2726b42fe847b134937e66f889d50bfe266a6f8c6811be217e46f6867f1bf207aa707c0e1214937e623d847d1bf226d44d987bf135137e6301860514c1369e6d389c89be349cc33f86810bae37c40f549ed85462ef2265c4cb13d937c66d389e513c227243df847713a137be1fb83f9229217648a84ded87fa0fdc019801f2bba378e38485d09bbf17ec5304dd795662aa46e3c603136136ee23092cd0e721c243434d859b0a2ab26d3c9e10c0227626c5c9a30f8226ca6c2caab0f8229026c0ca3314c21f045314d7f95722acc3dd8a449aef118422f833b315a0fa26bacab715661f045224d3795122adc3df8ab29a672ae43db8ab69a3f09bc15b48238372537a0f5c3f722fe208c1fc97eb03d6272423d89dc90470fe48d0904107ee45fc66988229a1b11bc3644ba388c23a7c74a4b6d868a055a4aec47d14bd133e19b88f683d741046bf8b6d07f25fac2678d0d12ba347c5d18fc91c1a383c55d81ad16da58cc3f993530fe221c400f80312c3e124c6998fc1032251bc2b98f791a6e07aa699c3fd07f61dfcb254ba3899e2e8c5b696330fe21f94022801f006210ecc3396672c3e04cc2498ecd219d25765d18d0d16da2574699961f017a124c7c2895d17462db4b1987f10fca0114267801f0062619cb3390a31a6f04cc7664d33887602f47c2495d9a1a2db4b1987f110e20fe44ae84931a6d25760bb8d331aea35dc6bf8b6d08be0fe46c0853508f25fac4ae4d8196da133c22f83f9073e14cc23e84792fd6297a6bfc0bd1a1935de5d18d0d16da4354c3380bd1f8135d61fb8509034e63ac4b04d37ad2602f4bf54d33803e00c42678ecd16da0114b1987f10fca2e8c09996671a1a02f47dd4d31af0e4be40ee94469a3f070c55d4d0d87f246848478b6d19a751dcb194abb88be2aea653d2d30d0d322ebf5917e97b3019ca58487fad2a4f5c9f544cf974645841fb83eb099e40ac1ed8bd9194e10ec21c8f5520a602f43608fdb20ae0a9443f44cf97b20fac5d1916107ee133c1ed818f194e334c83f8c8b107e20f43f7920b2dd2029cc5f887d2312010487d81ad268e42f2645cca707ee0fe416282c1054a465436091930c16322a669c3f7031e0f6c01380bd1f4e5a543fa87f310864d4c16282c101025432267c3eb22c2133c1ed8ca788f628ca267c4cf2c661fd44218ba30872329c8ef86c3052d329ebb39160991718143068a3f14824a645244c3384a617da616c6c314893036519847b14890dbe22f803112b20dbc7558a4c97a70cdc5e94bffaa4228d25f2c9c506ba26f25ecd16107d60f6c5224ba387f246823fcc26f0ff12e6e38785ca96db0fdc8bf436792b228841b38a4c8463027427f9974843f087c118803496ab0c049794b2d80a213f4a01991f08212c3e5cd835d06d62e8a56dc09f09f653aa55dc03102d60e1c0b84ab189a265dc8fc4a81897a543a4d5c6591b8d245e3da8324917714cc0828536912b16ec81d423589b2635c9a6422f846a10dc48b8053006e171c2dd8761045e225471790431c623fac812905309362f94606904a912b08bc48b80530b7662d4540451580ce5c22117c5910cfe1a1433c85bb0b8e08d421b8917045e2cb428a8053009e007c00c94cf08d222ec44a8197030a377c5588f62912b245c029804f301108be02785c7045e22ec6f8422f846a10dc48b801f0032171c2dd86790d0a19fc2c88469045e2db4558422f803219e400f846909c22c3c28a822f122e014c02780370b8e1d844d588bb1f3e30cc7d0422f846a10dc48b8053009e08bc00f80190b8e16ec33c86850cfe16442348501112a26ac55d8b5518192aee3938723034e2f6244ac0190cf2007c2348235086e245c029804f006e005c2e385bb0d0a19fc2c88b2d080a533c6168c8b181a22544368189086a48ac6ef8e65152639e228ac515046a10dc48b8053003e00642e385bb0cf21a1433f85911a1a2aec60684692f0a38ac7098e1d0a0206b44088e1695772b6c48b8abb00a63f945878235086e013c01b876109362f9445d8f5097cb138c2b89688961f410411a8437006e171c2c894b522fd2ac63a88eb69357062458745158b2219fc34286790b76171c48b8235135614543938053003e0064234874f2d52140c3668ab0961f4b7c85b4ab1922e007c00c82350d0a19fc33c846909c215bc21b803715022aec73b8ada950308d42c88437299e2a024d5c43716d9145611a804f003e006400b85c70b7619e423488952e3908d6117801f0032005c2dd86790cfe2f9428a8235194e0bec18392cd17b64a5c2348551085d128e251818f0326062c7f342358a2a014c02789ab046a2ac421f84391bba2ffc7b54ab18a2a014c02785c71ed2398421e8bff216508d64d58515009e171c11a8ab11e92386c21e8bff20392ac628a804f087e10e46eb8bff1e9508d64d58515122e08d402785b30b7619e433f859119a610fc21c8ab117fe) (ReplayFast.packedGroup 6 0x1816119873113b200b40f586c508f611f430289d08e63238c19d92cd10960ea2302c9c907fa0fe44f08da70f72183496a86a5136d08ce0f583950c0a25c423e82328c0b0fdc018845f06f605bc1ca838d003e181423e8ab70e620424517473183d6345c9188ab3078e1ecc55c46058062117c1bd816f072a0e340f5801f04be04240888c4724620f1c16f425f87ee28ba119c97112ce25e407d87b512f9054608484bc805b08cc39883c32462097c302802d02a207ac1f586bf07ee3b6c76e8261003e009c74f8ba312fe34dc14884793232026c7d14731805a08cc12f846107fa0fe435f89e30d6a0fb417f85f284bf00b439881eb0c0a0fdc8c8825f20f20a944ff83f922da019c76d8edd04660fac74f8a0508fa194c48b89f684bf054413083f9005a0ff42f7802700661cc412f81eb0c0a0fdc8c88edb1dba08cc05d83eb16aa0f1474f831706760a8c4ff8a0514061efc23e89f68e630e0411945a585fe0fb21c0c3c3275623da16fc2df07022a543d98a9087031ee43df8ac285bf2af456087b5151900b63618461005a1a1c2db823307f60b7c39883810b4a4b4a1c0c38107d51cc6119872b860a0fb22d2c46107ee0c3c189961b1dc20ac415189fe87031184345837b08be4a7c3af42df88c21a2c11983f7003e00c418182fb06720cbc9b183eb07264da415ec109145e25c2016c9dd0466279c11983951be2054413086852b3a1814332846107fa00b41fc863d057a17dcabb83c32f02457c17d831906724f4c50b8a9b07ee0fec10587030b4a22fc45987dd11e20b7c06b838114e2168638884be870303843988938857b054413086852b3a08cc1ca846107fa0fdc00f802d00620f1c3a6915f07ce253c17d833927a651440878a9b142e24dc538820b1c1d08ce2d08233057a0a445c381510c0a07ac1fb8edd1db644d474f8381141a082c51f868112fe35d21c0cb870c0a0fdc11982bd204a117c0188381073225640b7817721ed0af61198b8702a2098430281eb07ee29140488c2d1dba3a7c5ea8a4d1bda26ca119cb87138a0a4c5c3872b149a26a40f5846104661a1c15e89b3949226be3df847d14750af64d488e3135208cc39582bc8d4f0ff41fc86a723d926a60a882610066007c957815104c207ac2308033003e0a4c11e894f0d0265c46ba49a1829e43a2314ca330c5218b46ba46298c52189c6c0499f933e2b0c3de8a90933f1f0c3db8a94933b2aac55e87c5152125fe23083fd07ee1a2c34382911bc5253e019801f0b7608f24a2c0e12155247e20e9166920f2b043db8abc906702ec4f6477787a60ad23acc1eb149a29243d987bf14a258fc51d472b8d062e1c5224151950a05442d0c1eb0d860f8c52242bd88c21b0c343415187d62a142d0872b0eb20f5c22f83f707e200c41fc829107260dec0b787772236437c2678833224a0a8c329846d057a27ac4a78151107920ce23086bd0d6a186434347778eee2a142d0872b0eb20dec19b83d708c2117c1fb83fb004e0fb447b8305078e0f143af80bb25a61a1c35e883320521f5c83e4833adca0a8c41947778b420cdc049475988c21a2c3158bd48e57168419b8a8507ee00cc00f872b07ce0e441ca89dd01221af433f8e9f047e3b847548bcf1c391cae18783050d1916862d089b10d06266a346ce9f07d51686542860503d60ff41fc89b513621af42d089b30f661efc4db89a9078e1eacb1f875912fe2684165929f05fe0c6419c832f0bee247c4cf89af2b9a23bc58a82b11339168654289b1136a181433284610c36189c19d89af0d1a26b42be86fb0b4222f448387770e560f9a3bbc33b06b60e4c1bd894513421d143bb85132746269a6dec9b1066e29125dec7bf14752aae3e087c315192a1630289d987ee45e2395c9af07ee009c1e183c7078a26744db96d301761a4c5de460587fa0fe42fc86050e562764555868313c236f454286090c0e296c96a89a4950b1cac555867f0d06024430285f908c20ff4019801f005a0fe46de8609150a1c943a693d31d3e4a8411f8def1bf31a942f74defac5e26ba542c09103d637bc3dd87b91b8e2a141fe83f90e4e17cc74f8df185fe49926f7c3fd07f22abc96a89b69b8f0ff41fc8a4125aa268a6dec67f012207ac1fe83f9152e1c9c2f785f30d4a3a7c17f830b154e0f9c3dd8a3e95570fe42fc83fd0c0a1cac4ec8dbd15561afc2f74aab83d62aac556860d0f7e296c542c477150936f64ec872b0c0a17e40f58dbd1556361455689af0f660cdc94f8aae9b7b0ff41fc85ef07fa0fe496a86a5136626d43d989b693b317e41fe83f913b217cc17f93009b7726d43db89b693b31cac3028dbb0d0627626ddc5f90c0a07ac5568dbb155e1edc9318a409b7718143958461170e290456580fb0d192e1e1f181ea93c711841fe83f913c51cae2fc860507fa0fe455492d50be60bfc1858dbb1b7a1cac1f68a448c0b18146f88df91bde17e43028df11bf2371c2eb8a9b1566291419b8e1303d611841fb868b156e08a43d9971f04fe2ae4185824f170d384e34289dc9b8f371c5594df98bf236ec19d8a449be318142fc846132e218143958def8bf62aca395cab307ae17e40f583f707f61cac3dd8d7515362ae434287250e9a5c5476896a897f71c9455fc74d26c518166f886050bf22afc5ea929308f62fea6efca490bf628fa55fcdf103d6)))) (q (q (ReplayFast.packedGroup 6 0x117c0b9853507fa0fdc1fd80310f0a127c250872501ee4a243bf816b01223a144cb814f1459128653b80e31439127e1fe83f707f6398c26f441f83d6023c1f18a4888371c4c3a983850f1501be539802d0f1e054c0b9801f00621e243898a190222038c037838913c101be1fb90b702e6117c018816f00dd0fc607190b6877b0ff41fb87090c4e172a1ccca890f8a2aca195c32b152a1eec546432b8f8a1ef4560422595721ef4544420d8efe082617d923a82a707ac1f1815282ab2a0c3e28a9e82a7023c4e28153005a0a520a9c91f077a00cc104801f02a65d441ad808f147e0554506870307e2292449c925482ab0e644e24153811e082451f820702a614241de802d03d60fdc1068a4d0df6247c8bd8769138a055452487bf147614b451a83f1044a268c304914f0836290430e8a33093e0caa20dc5d708ee19021f8ca3f040e0ff4019801f07f2283411e8ab525ba213452088bd0bf615f42d34155841a247c104815308be00cc00f81550a661c2ca5f92fb047905561fb81eb011e0834526802d22f61da41048153077a007c018852d146a05544718d17141a24a4087894482ab00cc00f81552fad083610481530a120ef4047852f0a6228ec51a8a45011e28fc1038033003e08341f88a4925265f821f8c701011e00b40f587b914a21d34119878b14821c4c2fd8a0d093e5732106c08f147e1c04103802d03d617e41068a490f72294424f874d2b9a1e2c3898a0c841b17e451f8701040e00cc00f92bb0c3608f45208c310afa035c2d38893094108260a983bd011e00b40f583fd07ee0824106852f0e1e1e2c51d85cb0e9a29443dc8a450c4e2922106c08f005a07ac52683f722f61da48a54209840e054c1de808f005a07ac22f83fd07ee0d6c104839f073208a45268a0d13461bfc18e82db109223c448f820d0b9649b4384853308ee29241958a32841b18a449c832b1491082604789c482a70ef45c3808f02a62934016878f073e27120a9c08f005a07ac1fb851102a6052c51f901b0ece45ea0a9c3f703d600b4288891b18de023c0a98833147e05544a789a282ab18d4522415387ee07ac01685111236245c6378761011e0ff41f883f9149235d43d9917b14a21d9c4a592dd0c6e18ac5208a33147e107420d841f0cce28dc4e28bb907320e1c55d898d141a288487a820d0412054c0aa87da9297023c0f58a490f7e28ec3d98a510ec235d46c5894f147e18a4309894b1481253e10589c5073228324a5c437011e00b41fb83fb07f2175c20e8641146e6544967451183d61d840478511149225064d78d748a230fdc0f5802d18de0ff448f89390a2207ac01683f7123e31bc019801f1fba5d4249cc033003e189c31a9750923f023c522491ba2461d9c88f491787ee0fe48b7876722d122fe19f83f707f60fe498096591a5e188c53f8a63123e2ab2459c70b096d20ce1fe83f70e12174a317c3fd07ee172c2e9862f2e490ef6047802d03d6256441988b312ea0ef43e187bd12f225f425fc7070e9a1e221dec8b312ea0ef4a5f8950877b22cc4ba8833005a11841fb801f07f600c416c83bd1236042445f89790f1e1c1c25f878912c24da407090bb216e426c274851911a722a432688d2917f0b6445989751066023c4ac802d03d60ff41fb83fb0ec21edc637897d074a45ec94487670e1642dc0708960877b22cc4ba8833005a07ac1fb8033003e345c4c9956d12f21c244b8917b0c6a1d9c11e83bd223d22ce047895903d61f144b3847d12e120ce047895903d6117c1fe83f707f6009c0188833116625d43e287bb12ce25f44b887252b8a03dc3a68091017605ac4a0877f26c60d54389895512a20d7487481b120e522ce0478959106600b40f583fd07f61c8c45989670f7a25c44be80910efe1bd2459c08f12b220cc4c9891b0a562584018801f02160fdca5f895101c242d2419c1eb08be0fdc00f83fb006225e429c87c112ea311ca5f870b02a11cc65598ab90f662ada353c7b9156516fe38884bc89bf39843bf42e98722497a15ec3c33025023e047845f07ee007c01883eb05d25bb41c6837b02de137c1f683390579137e23083f7004e0f0c1e383c50d6e20ca174c9dd011f0ba41fb81eb08be007c01883eb09be23dc19c832f011e5bb41bd839502de0424517897912ea1ecc07d897c811f137c47b832f06720cdc18186a7005a023c17483eb012207ac1fb8033003e5b6c4f085bf13ca1efc3d989d113d263dc23b99510c8116fe1fe83f7003e0fec01888b289bf00b404782e907d602441fe83f7003e0fec013803109be02ec1e283ed24620c0c19785bf13c21cc44f288b3872e1dfc4a5810905d51cc60f587bf08fa27422dfc3030122118422f8033003e0dec1ca80fb0ebe16fc14a44df811e0ba41f581eb09be0e5407d860588fa0b7a26fc3f713761b044f642e9867623dc047861b0c66117c1fb83fb004e0fe45aa929f07da5b4c1e280bb08fa27b42b484df13e2261450489fd13ee27d42a2841d22d508de2ad929484670ff41fc8df8811f0fac016846107fa0fdc01383f904660e4c1c7823725aa0cdc1f688f7011e22ca11bc02d046e5c944ee847b133627244ea9843137908de1fe83f70066007c0a585cb05d208da119c23313b20fdc01387310c0a212c1f688f711670f144f18833906627fa425c3fd07f20bfc19b85f31bad) (q (ReplayFast.packedGroup 6 0x2904494831f06be10042fe8a350e164a2497d8a2113460d94124892286bf2e1c606425f970e097a1aacb87297e097e524894103d5092e0a78a3f005a0d046238a35080228cc319930084670cbc1e0837907d1050618585a4823b07ac08e87950c0a1cc208ec02d03d600cc00f8233023a05040718a71297e097c50d870524c65d342fc8aa30802092c531425f83d604740a080e314e21bf4119802d0066007c931974d0bf2023c52f824b9a5e188411e81eb156e1c743a08a17153626c455482c9063a082c2be824b2dde29ec24087df108e22e416d87690b45092e50b8493003e00c4087893701c2429a0a0cab70f6a2a2208ec2330e7e053c08e8aa304660cec0168a6308024e8c53a411d829e08cc19d879503d611841fc87b5023a2a0c23b94bf14b2050468b88f72dde186c4fd86bb14f22a5c349841d233d05060a78a1508ee29640718a6d003e009c0188933021e03849318635013626b40408f6c823b08cc39f81eb0f6a08cc19d811d0282092c9d18a6a849708cc19d87950066007c1fc80e3297e28441258d1711ee3f74b7798150c365b4c4f989a714d229bc349820b083a44b2125c0e30676284411bc92d0066007c0138fdd302a269c04d820b01023e220a0ca5701c6294a08ec1eb0f6a08cc19d871d005a0fec1fc840114ae498c2fc861b0c6a296c4d28249297e283c164831d0416047452a934d2dde655c08a892b131e05041df9212823b082c18e802d08021bec3a08481046e1f7408e82da846f15f438e88c70d9e38f416482cb13e2283c51183792f0108ce3ca8b87005a07ac12f80e3148a28d40a78477147e100451941519182239a071c3f7003e0fec0188c470e164e8c071833502a1083630d823282a7299c553840114ed053e0a792730c4e37b20a7c6810779038e1fb83fb0a5a22ca06fc4011505023e54d840114e101be06f8a1101ba24b2016c1eb07ee00b40a9817300de0d540a7835f041a092c8bd808f15861d9c85b84b90941023e0f5820d011e054c3db8237005a01bc0f58355041a023c69983bd1546053c50d835f02a60fdc019801f0682311c53a88bf302a038c6dd820b2149023e0a9817300de08341af824b029e023c01681eb07ee2934506917b0ece42dc06e80e31252311c51a425f933e294452687b5147508361af835500de1c8c0a98173011e07ac22f83fd07ee0fec018870704be08341b193630efe1d4c0b78366844b0894522436381220894288420d84be01bc39183fd07f6083412f852b00de264c383835f029e054c0b9808f005a07ac22f83f700621e2c3a9816f06c605cc690436786c6062480a817f1fe90d8e855909b03063f8212fc06f0e0e0d7c0a98173005a11843c7878926d2097a1afc14f00de054c0b9801f00620d7a1aac14f00de054c0b9801f00620d541afc111188e04221aac08f06aa2e1c5068a4d00de054c0b9802d03d60ff41fb83fb049631bc1d292890e1628d428983f086ab01bc0a98173005a117c383874d17f61e2417d98008497117c1fb83fb0a721c2c25e423783c224ea0a7d4bf00df107c0378237029e0d5426f82d10e262fea0a7c06f03d6023c6ba847d133901be11b803102a605cc22f806f02de1874047802d03d60ff41fb83f91492288438d82cb06be35d4526836722f608cc37987630ece1efc6c28a3b029e26343ac83d31772156c34886a9146e1eb426586d30496172c51f8ddf0afa23848b6918b1186131446b435f811e292411b861d0a222fec3878713147e0d8c30485fb1b8d0d5611b815302e60fdc00f80310b7e04443888ed117f508de0f5808f0656169c0f5815300de18741fb8629083e1eec5188ab906be024411b914b07fa0fdc1fd877f2c921c9c76e8aa70bf62aba11bc5bf096e137a037c15302e6023c01681eb07ee007c018823706560d5431487530836590c08884df14e62864071836900de127c855435583d6023c11b832b02a605cc016801f0062292452887b3149a1d4c20d9643141a04441aa878f07122712195c32b279908de04781eb07fa0fec94482370c6e26745248bbd149918de0a98173005a117c1fb801f0062106c38881110a6a0baa11bc15302e608dc8fa461d82a605cc04781eb0c3a2e1c5248a4d0f661efc5288a3b046e47d40a98173011e18745c38a4d03d629243d98a51005a0fdc6ba917b0ed21d9c3df8a3b046e053c4c686c10eb1053e510817308be0fdc1fd814f21d243d41d2853903aa2394494423788be00c40b7823702d518a648387c10f762b0a30ec5f9083e0d8c2dfc08f03d60b443898bfb07c629443dc8a3b0b4f11f4522436382a605cc04781eb003e00c41b181110e2212dc29585a70f8a0cac54487250e9a02449b145a787ee28ec3dc8ed11daa2afc52844b782a605cc00f803102220dbe38883f707f612da1b1c153011e00b41fb83fb09be283419086f906aa1e3c1ad95cd11e2212477185a114690d560f5808f02a614440b983f706aa29443dc8a3b0a5628d4071849f21560d8c1b78a208a23024452243558e9a1c940b9845f07fa0fdc1fd80310efe4d8c3888a350a6a038c07b90ab02d60d8c1aa8a2089bf07ac1fb83fb0f7616fc0a983f705d6054c0b981eb08be0fdc29a84df0a220f7c855451182e6117c1fb8031094203dc0b583550a22169c50580e31449169e1af89a08a23261c071899089bf) (ReplayFast.packedGroup 6 0x4bfc87941d7959a077c0ed81d715a50eae38a93a0873360acb5e966307e25bc493a992286df13a4976432b8a5a14ac1d5432180ce11bca20800329c10c7e43487872bc9097600f83cd313e4a52125c395052d089600f825704ba00d2106c01f27925bd43d641ebac164a5c5ed416f839e24920aac5610eae4e120a7c56127910476221842f31a210b2071c09d056500b601c93053185007e00f802c81bf1a4c8c8406d8322208a00fc01f00da1812047d1bf0372422a036c08f003e083455b847b169601b2047c01f023901bec1790ca80670c049c440319f6e009e09c90ca803f007c036847908f607ac1cc86670ec6009c00f806d08f611e40f583990f0a0faa013c01f00da11e423d81eb07320554b5089dc803f279c383873f03d6009c383872307fa0fec39d82fb0efe0dbc00f847b08fa053c06f8650803f00c4a5f8993003e0ff4013872307f61c1c39d82fb0efe0dbc08781eb0e62055422f822508f2023c2d3839f02de1b344b840278e621c1c0aa845f00621e3c39b8993297e009c3168627106611fc29780e312e205bcb0b806f213a05e4856402787f21c1c39d833f297e264c0aa878f03d61bd4019801f004e08f4195852f0e560c7c328809b04960c82195c3f7003e0fec0188109097a60dc23c847d011d08262b9903682ab055423c847d00da038c709808e82ab0cac3a68155041218ba0aac1eb06561c940aa847b07320f9c346475381320a0a195c1eb065601b423d8666865707ac019801f07f21c8c398872b0ca211fcade80910d0619fc95d841f11c63a7caee824b0656445c21c91348e5711ec395473185a61d4c317472b93ce0892317c7230e0e4d8a2e5c39507d50cae5f289c0863f0e7c14b4153863e477206fc0df17fe1ef40a943219f1210ec89442e9808a59ea036c32102aa0ff41fb802703d60474387832b1afe0f9c03684cf066e0fb41f5830f078a3a7c05d80bf27de174a036c15503d60cac6bf83e706420474387865107fa0fdc00f802707f218bc2e885cb0d0a5c94174830d00da026cbf4462f83d635fc08e980f07d61c3c1fe83f70066007c1ca83911d3e4a321f3c2fb0e550cae1908155023a1c3c1fe83f70cfe172c3158731012207ac23e832b102a18bc181830f07ce0e543ed48158f1e5a843edc3912e490c860aa83210fb60554190881508fe02440f5862f065621361818092902b14ac08e462f82aa07ac195811d07fa0fec31747db86de0472333c66715711d661cb83ea8c6f0c7453e43218ca2023c0aa81530eb207ac3dc847d01bd055640a83f7109a0554476863682ab0c840aa808f811e1942317c77f07d50c860aa87250ca220543a687db0c5e0bec18288b3111a285c1908b87148a0f9c918839706b624dc8ee897091670554559488d87fa0fe42fc860d0c0222344d84893812a5b3a446d2d5155121360aa847e902b083440a484b85fe0cc41b24815956e05560aa881501221f6c07d820d13c920560aa820d01f627940aa80fb0122194431b89cb080227520aac47d02a91f76ab392672639055632880910fba05540f547dd812219443ee8a4d0c6e1f6c5ff47dd8ec218120aac99d17f618dc3878155080229ac3e28a728fb71c3c5fd465194be02443ed895d0fba20543288604902b25743ed8a3314ae29843e281ea8fbb28cc52b8a670f7a07aa3edc7db14be03ec4e447db8fb6257452b8a6703d61ee44f38a608fb708345314763878e2fec17d83ec8eb329cc5308401153d1cfe1048bfa8e630ff41fb867f0ba50e661cc8a448d9f1b0c3c746a786060c3c1f246678d4e2a22328c70717f518de3888bfa8c6b3f2c7cc876d1f7918ce08886cc8c5f0ff41fd82d130e918a61808311050518769a6812f0ad1182603f84548c0b2e1c1068a4c823b083408e8ac2876f0edc48845bf88c64c2a2d3c7090c5d02b60bb80ac8b4b00fcb3345138e0a3b8a288c3fb1c09137e18f92e089970fd444640ff8e4a03fa262c071085d12de21e94068943113ccaf449f863e65a2230c4f52e710cb60228404864f0cb419342ab8556544a20fc70719290fc62278ede87d3122c72a43bd878e0ad2106c76104190de60bb956e86d300ec40a436780825f521b2d80f27b9039601d80e486c711c4328435f87ea554216fc4631d69097e0c98ef0846f1b04b4e420d841a07ac11b825f13c21efc4e8420d841a07ac11b825f05be03ec69b435582de1b3212fc25f08ee0d54106811d046e2ae41e383eb07da0d6c18c8339065e24dc50b835f2b9a277447896ed10922e744b8435f8bf2212a12fc47d04be0d5611b8ab284bf11f452f820d023a2ae41e38b8707d60fb41ad8339065e36f449b8a170c1a57344ee88f1072621244b880dd11f1092ec27899a846f083419d811d046e4a7c55c40df81be29aa11bc20d023a08dc5a5873f01f108de106833b086e08dc94f814f01221c8c106811d005a118422f8153143a1c2c1198b82846f10dc106833b029e047401682370926092a11bc437041a0cec0a7811d005a08dc623824ba53e054a11bc20d0676047411b824b253e24f211bc437029e0cec385823714d9092e106833b11ee053c0488723023a325497d93630bf2186c6bb835b04be092c94f8aa684bf4a7c4db424b863e020453e8245049227f2106c11d170e00b41fe83fb14a20d54506825f148a053c106824b147e))) (q (ReplayFast.packedGroup 6 0x27c234495baef2256a519c463146526f6c4589bc83d717e40f5484b866a212a37cc4f516590ec637c8aba858f0b1c1d84a6d90f22a5a4eac72514d925162dd89d487571ca41d548518b56251212ec85104b9137e38284de958716ac66a4885809234c22ffc721110917762ff85dc9583014c5df4abf81224dca55ec5831781046e37f811a957704f458c43b183462dba18dc31b07611e9e18587a695631b945584ab999fe5af255bc43f1fe52ad6bed932a956730c411e4aafa97e48ec13c82388ea70cdc3a94aad8daa1b8c3c64a8986060c4c14140f581ea2a24555cd791a7a1eec07a4aa98d9a2a42553c9b52c2d2a8e36a8738937335f46bd87b31af122ee29988bb1d1905fe7fc817f1fc926664e18999057226e2157c2bd055d29de27b84bc869b19643be834d14ed2a868bf94cf20812a7e0e187da950f36bc5438db0953713f45d54a3b866e28ea54bc8e324aa08e254ad3bd0f6a1efc63f4a91978e2f743e28bac8e7b238c39e8238951b36cc6d887b71aad2a263dc8d44950f1ecc6d94a85887e52ca019c03323e12a0ec578034879f0f3cb964a7f975a2dac15c8b8e92b72a3c4ad879086c32c3c5c88b9706c22e4a00fc065003d29f69de8c6918bd29ee1e9820c94f32f2c5da8be717c529de27f975a83830704c954a759b6e63b46da87b71ab129ce3948e5a94e335a43038d5e855f444415786b694df35a42fd8d64879f0f4c1e786b694db1c4494848c780ca231a535d71302d529a626896a894cf36cc6d787bb1aad298e5b5979917b904d60678053026a0442530c75d06a5296e52d8c3694bf0f4cadf4a5b98c21edc631425f8ed6097c1ef81ad30d60dd252cc18509d24cc202ec05d00d9295e40f881d1026482cb034a55a20a24fa529c04d141529462bb81b12be1293617f83e494930a840dc96ea914f50444538516948b126c62747d784ce1f5a520c2930d1d09fe03d9275324609fc18084d890c707dc90c4187868a061cb5c97b110c5285650a8f52947f5c7c4f187ad181106560c4819520b928ee1489722946f13a40c29674946b1eec5f0491389f6209a0dec5751d91000e0de89130006519a12cc2d705a20c2417d988c82b71c540ad84bc81a71b94c9480d304b128ce64886b6850f523c1434a318aea2872516c13109b9195e32a8656944b10dca404939926624e2511c3e30aee07b2510c43928f5286e1488a1a943b0f8c160950b03d9286e17393de94335c7ccaa85070dae174250bc0a9017d2856c8c82671e8d284613f81ea941f1e842bd4a0d819e06740884a0b813e033c01a4a098be6645435a4a05866e2df2501cdaf08f236324ffc09f2a8611a24fec06f22f527ee1f185771aad27de1f18b5e93eb64645b549f387c641024f8c3ed074927ae81b901f09363f924f4c2fb060e0a0cc0649e5807e2a8420249e386164a5c54349e18b8e491a4eec6590522438a4ecd3131ed92756148945c93a706147bd425584aa2492398c99d0e61274611285f69397176468c49c98322062486949c58f0e40224e0c4b32a3926f670397332c4e5d0a4ddc4b112523d0a166c29130350a36166828c84db09b41f082c4936f13d4c6949b58036594a4bac65d12e926ce3cb86532e2d26c624584d6935f164419649ad87a664aa4d4ce1110f9269e3f696e8920f241c0e949a5ac0a06b42b549a3819e043a4d0c5912e55267ec378686933b1fbc9128cf49337191cc3d49978c9a378229fc53f101d26461a180c12ff1263e0cd935c931b4ad494149878a563a0a4c2c0d302e125fe27a9339270d25f61ad83db07d630d24bcc5d91a3506f603381bc85cb0b94aba497589fe11a2265c187099525c6b5998610a02070ca79496785225ac2499c4ff0cc211a2147c1f3051d072e18a830f03964cea35ec1391fc90a1e32c86bd104e586c143962d1265258e83b8451211125861f1877292bb0fbcc86866308d12566067954910ad0a36165828c92ab15a4b8d856492a30a8caaf494f827243124a5d2d328d125162ef81609283489481f96e5200d24f61ed9152927700ccbc94939ac36494c234493787b64d5a499c7870d0d24b639387230c81087e3a78506803f007c10f4231803e08c2495c01f291524a600f8dfa9247007c798491f803e258a48dc01f1d0d245e00f94e8920f007ca224255803e0952098c01f026123e600f8ccc91e7007c6844251803e0942090c01f0241209e00f88268857007c21548ed803e536a472c01f3165238600f989e918f007c75f48c3803e528a45fc01f13a503c600f80f09173007c990474f803e1d3a459c01f2b75223600f8d8890af007ca884833803e4902178c01f05e1208e00f930888d3007c23440ed803e03b240ac01f23c100d600f80348fb71404c168e348ca30a44b404287803e1af44138ec70ca106f6902947882bf0a841a284ef037a52ec3fd8813244a0a1c0af45178936145a143c00f050d0dae2cc826706d51d8e3ae83568e7f012c479473191b2486a395c01f27fa027420984110b6a340c6808f348e331a1ccb9904e8deb1644a3444cb8ca613a41a2881b09951a361e395be8ccf54644924651852656aa317c19b27d90dae338821106d60b12302c7bf1899169e11d823904021c6437745618ca60a8c42b93f688bf0b3416787ca87fb1c6419882f487f70f4435882b487f3094c30c929687ef) (q (ReplayFast.packedGroup 6 0x2b5c23d8ace9d0f0f6c15d4a4d87862932403c26f018a201a3fcc03f087e1fe24bcc46d12f102ce05990369d0b114405f48df886263fc00b967c8167237c05980be94bb29745968d909b3f110c9e88057023a59f42da84851567136434cc3110be201e22e7c12102910c969378c9f22c102ce7ec85cf064a02ccc1580712e0502ce2e78453064a16ec361827b229a2714152993108ea013c8169039202e019c32981b927c202cc7fc81f3120e2aca192c475064a5af42eb903d20820a9434c4325a07a40b4152864900ce0c943ca8d9f20721e5c8204d9fa07a5b640d68d9f2081173e7ec804f0d2238a47429059203e3a1cc1596bd00e211242eb86530b9d3a1e81d87fda05a61243fe4e85a07638a4348903d0c9239e4816982b2d7a01c422485d70b9f173ca9c809f1ff139e615289152a6a63ea4a0c1b91281173e2e780350856123473c49ef8d22038c15289ee9cf315e427a85cf266e11a4c3b858905fe0c2c129954f2c1a03b4c1448df91be02fa6edc44d30d125060d88ffc926b24d45968b4291bf3f6473c845308ea237c361993112825af42eb8d1b2026376c8054941854a1a44816921512821fea46fc8df200e40f43a5902c91bf5af42eb8e8511bd376ecb695351bb53a1623a8d1a91bf0a9423a900f20261a66324869911be21149a14e79a0763996709900697cf13ec5f34e638af228a2730c593245d2fde2bc93cb123628a25f7d3cb14521c4493c82688c271134b3183992d7a15e4309847e937f3d3480f843b20591f665f789bf17ed09a6134856688675af49ac96712de2160c21999228c23407c21f8f4c85f3643417c42698eee1592044c2690b3202243ec86109cb70bb411e4e219d22388272ad6c114a526f604f89bc9c7b0a94ab181df0581204624d88109c63126c8534d09886e34224ddc1a3137527e6ae88ab8898b466c70991288867111426289f9024e0bfc2f88432914b027445297208d2b15a42b584fd0d292a961508aa5240138be7cc85991f0d1a5627f8694900f00ec403808a914b62ac54188a530e138467088c8890370d1440d4e2b9b1a022a70ed89b200d386e1f784bb0cc6121c2344c6598ca5a8a70bc50108d1384e13381f731313846a8a8cb29c1f05145774e05aeaa22fa6fdc29532320a0460e4df9aaa602ea6f8c5e3287201e426c4defaece3e526e3c6531b8d37b6a0f81e89bc73f9424d90368e3f093c492469d8e3a1c7c34e4ddfa5ca521a4acc4fb033e2562337c64d2a0e19ba6ebc46909ee12f436a87152909373e88a859b21c9371e27795ee9b7b05cc0bd933f1fed2c5e0fb94612c65282e0298a0a96270fac49e8b2286bb2c4c591835d162d36ee09c90a69b6f00f401d90a484e70c4413946698c8e19a24d2cf2b3109216629c8a7327c9205e25897ae8d2b4ba4b1c445d8daa4a8a1afc3f509d2192422e881706be236443d85d910b2108434a800909861e544d24db58fde204cba495a485eb0e8c17e82f49b4f06c41b7475d9e561e423adc75b0eb90d86643867d06c11e462e18da686a70d4c3ad87909b4f52bc4ff4d8d827242fa6c5d1c504d244da6c4c6471bc136162b683cd02e11d763ae8468914f012ca5e4811818a0124274817b114e504440881dd24fd3606c6782a511aa21149d34d7f8a0263626bbc2670b325c026bad04d2dca402a6acd50728cd10ce222807108662f147fd462fa64a116c317406380c64c4a6a2c4e9030a57fcaf14d37af9e4332699c063014534c6933978294275dd49838a128d371e5c34d40638fea018c3f6473f88721cfa690c7cd2b7123ee22b845b11f534262eb96ba99ff56fc5334cd599d215bc3e287bf174232d41de8cea999f5a1ca084ccd8b2e2912541c42f2d822a0a225c04f089531fe2cb97d097ab11147fd96710b862f5425d4c6f8086029a000c2a508ea194c4ce88fb0ff60002634c7cd0575313eabd80a497cf067c5f34c33a6ea489a618c13921692c661ed8b1880c7210c46e920b00c530b6afc90f2937b033cbcf89bc920f4d1c27d809f00a6067caa48906981b11cc27781791819112e13d844a981b295cb974bff8b3e5d4cab34bfb8c921f725f3d3932a9213240e9407d86120c1c03e88b8954b2a94465800b2e9d0006000920297cb1fec058405d88e601725f1c39702d1017601c805c882b1b4420a4bdb84ce565250ad91914292f5624284c4979f4c1cbb8811085330a8414c462f83365ab43174bcb8dae645a5e0cc8f057232d2253c4e3032215cc2534bbf84a209f25dec63b186619125dcc31132b12ed601c967a975704e4ab24ba39de65c425cec4730d910ff6b1283fd01352e5e8c585992241217e133885e8e5f12cc255892285f30fbc1d540638c920a9423a8b090e5e480c48089152ac65b9c34c82492d4a018c1df82f89723558c40185cc9057166413380431055107e3dc8c3b083e31da5c7c5c30d0d2e1e1f18b83854626749a84b7d8f2e35b25b7d7c1254e597a596d9670f521d5c2344b198272549258ac3eb127a355a2b0c4e307e611c42b0469b8546194cb7296bf0d352c3e61d8ccf18f52abe3838aaf0e791eee67487bb19692b3632d85f694cf299c56687c50f7a373a566ca671ada1ee46b44abb9a8636343dd8d90946b2f7451a8bac952f118c27c84f72d521a1a530cd8d1b221ecc6c7416dae2605b23c8ca610f22) (ReplayFast.packedGroup 6 0x44c4a6390a69287023c7a48f9d011e3d247db808f1e923db40478f4912863e247d8849b17fd250e0248f890b3e250c6f8c6c11fc2111cc988df09287250c7da4f49a03e40f47f280492ba25f6c81d90071287099c7ee408f942e4064047982b216a45ec02080a30fea4c3c4218839128613542248071009e558490096d503e61644130809b2afa08f24a1cb9d22ed023e80c95d120964714865931303121fd43f9884326a6023cc1792e728ae182cb6a408fad7a1124ae891cd011e15e427a99311e921a944a18468811f02a48df808f2d2d412e80c901d883258cc3fa930f10860a84a9393432fbd1b26b1987f5261e1b24a938473237940667a69019203e40f4ae8850920763f946f1901ca03340f480f8b1d2ba2406258ed6bd0892574481b993109ea15e482086a50d3e2c744a1c943149d406681d90390b2e4062815d0ed285540762cb8049080e21d49879526a03311cc552501591d63f32809c7870a4a5194149500f8d7e19642dc89e39812278c106436d8e220db238cc6bf0cb218843168718a0171afc32c99730d651d8ebbc876308d1402636b97dc98bf11f462f4ffd8bc6237a7fbd2db10f25a427fac2f930553fce32693269fcf49449974df19be21b5ca1d4fe1888e01ec2f186c129923f7e91a863a9fbb07dcac8954b2ac13f6ea0c99049faf4b5ca6a442d84ce291a03cc6c10bc6111c21686b300f251aa7e4c09f1db624aa527c927149d3ebe04f84fb08d13eae79087ec90af215c4ac4ebf88925b0475f4fa79f4a06a251cca0912d23e9c51c4a098b62196435f961b18121e84c9c8307141128e6cb086bf305601ec2ab8a39121255da7d3c6590d7e586c182834d2a8128e635f865911ca24e4c51957692d31afcc158b0d0aa20fac49e896929d5155635f86590aaa156c2348a392aed3e9635f8659248e0e7c3434dd78d7e19646eb8a3f052257027d1c6bf0af62c324a0c0a9039a0fac49e8bad180a06e44a0818f22b13e86731867f32612fbe27a857917dd2e3e2438b8e98171c3c2c185d0969b1afc32c8bd51f0a0144b31844f20b20fc43728c0913c6121c93595bf08d25704149835900420ff41d24ac583ae2b146058b4c843f087c2344ebfb05610acb5e49878d7e19646ed89872439375e60489e32b7d09fe1f8844f04fe60aa0adc6bf0cb21e1cb79950f0d0e0a440ad498b9f4230224abc1a50152073432c86bf2c365744c1596bd161a63a42f48e3b07d624f44ab8469122e375ca4284f7152e4f94a5591e52b862c4493790bd1fe2428cc9b90d692af255c75f898a93e30b4416982fb060a27c27d0c7ad1dae0c2c94b4f9f8cb21afcb7982910f0e1a1cae8982b08925af403d8b0d0bd2174436b95c309b263f4abb431f89f6027c23489c1063d2e3e3658b8f097528462288a109e4311cc35f920b110e02c42a7829b0f2a55da508c659013e11a427d86bf20b2113c7be82fb060e0b54a1a8a111e413e16b3183f10b8612ea7bec6590d7e586c4ff96629d03202497c4b8d94fe11f45d48b8d05722d9270dd90d1c3538d627a857904d2136ca5092e8981704cc0f38ae088673bbc2194969813e25a40d489569807345c96d810e972f2ea423e8bac93870a5c49e80bf0af23d2445983eb13852d46bed8b96838b0a840dc847309c602c4a1887fa827f112403d8f2b3056033c0ce95792bd604fc5a88317038a38d25a8c04d2d7a60ac39385ed28b6136418b85032a9124ce23c847b1815215e27d988b03a6215c49944c9907e0afa09fc04d027e1324a5c8e80969f0dec5a74ae195c2300c0f08b50888b64841f8422d889e0fc425496630e2a01444fc8f2b305601c479d98e909b249d404d844516aa08b4114891d065624f44e14f69a79664bc73144db8af213d426d96d891470f8c3b388a291fb15e47a348578af24ce220dc1a31c0e1dfc731434f888e342c47e41d3813e13ec0cf80cf268e3c04aa4885703a60d3cb618315204e043420d95e49a17111c68549338af2027c4994f559c0e1dfa7a8c8d124b261727a7c6610cbe506420b4933926613ec04f902731c13d2e2bc88b31e931124b5e869f08fd3d1e229937c8b5b006c2d64f43a552029279ad90d2a8911162228071085e3fec242957e87ab06b41ea4f319d962562792c6c304f6112c8a68127302d395622480711ca91b7e36f811c94f311f453c4ef588a656f2778cab908662db2777c0513056184c17c4ee380aa48424a9c4932795241ebf88f9e851f241c1478f008dbf110c2688ed88b7b064436f45ad889a33f420885ad0b7a105425d84892f951da60c78769263d16a623a82a90b52254a770d71316393b7ec0d89c132c93b76599847d167d0be6221967d05f2104a76dc5030a0a5aa4ad54ed9a8264f42595ced9165611e45984ed988f65efa755c5111711367eac487fb2b2d2db62e08eab1b3d022601e80888307060c5b647c78aea1f1a46fc44311bd3b5e23199129d9311b4ba24db7807e36da4eec6bf13b93b1e28196769d7f428404f818902ea3ff404e81b91fad097e0c9825e8caf193432b4ac3895e3bd22d3d74b0b4d221656192328e57015c395417f8936221208cc11902fd3ade3a787889d6b4b6c43c96368eaf4b243d487570a653aae2e0805708860474b3e93d109a2172425d4ea9a5a648ca74fc5c3096a505249ac79712693a563b0975e9d1b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11241908f9f32c215bc35f82672c66250449e87f302e64d52190c003002a60ac261844904ce023c05491bf326e1534884854f236d099e00a8267142e000c224982b207a1afc47699611ff215442ac81b1132a53aa133c267002a0c847a69039207600fc3088a3c8643000c224903d32c215bc7d190390372000c0548adb1f3e3fe4606901684cf000c05495d1017d08de11b904e802b285c001807f203a0052036d9191f6a099c7c44015942e000cae8903b0b2e549c6ec8aa51e6636644688473200e18344459039163a1f248204003811e0054001806d092e0c848b3919d21fa06c40bb965f23421fd43f687f31072481c9a9846f1446465a237d8c703064552190c06708de023c669917b21e606c4190959722ea1fecc638813244a060c8a5449780da0054686916721fa597c1efc7f50fda20e40569560858f10dcc98406d8006005447682c7173a45ea001c01500da125c054910510fa1fec3f7963322ee43cc0bb800280db0f7c00a808f0152153c0369167233a46644cf919680db027c3ff804500da196435f8a512c3611a421b843909c2141428199610ade215c4a182e91e06252c8de485797b246ca3ffd177135245d2036c06708de46fc03691b68a9f027c42b84fb0cb211a21efc0a9058e441400a83df092f28848b343df88de21f43fd87ef2c66567c87942c7811e19940548857002a34345244113aa0e269a00ac2c702260054816903d1ff206c4c5f90410ffe4d4c1ef903702f6288a1efc0a920823fe40d886bf011e631c470901712b60d141ef8989121a287a163c113002a23b481e41138226081481b4113a05a199404780a910ae3fe424b98be802b313c81c902d207a11cc0dc86590d7e21f43ff88b1002a40dc27185730a9e1e54089843702bf15eccb040159c52023c712831f1ff206e443e87fb10de209435f8659203e057c80b81a30f0e0b1c34382910b22401c025991103ee3d3400a804d114d31fe401815a989f40e462781c5206d313e81c902d00ce539c3fd84730cca023c05488571ff213bca18494387e6250a5a9ca9b248d294632c8d12935306440dc8c4e92875d04443920b1c6e191c4a1495787b61db46bb449d8bbe5c4a0adc3f3284103163c783eb127a45843b393b31ab5023e24e808f018a23b40ad90f3216a3e7435f81b112ae01041b794e122ea459c224993092af056c80f40c582b63e740ad901f22ee42d404781b9018a26a48ba40c582b645dc85a808f0cb202a47d790f309de03144ab91669353138c4d4941691070a4476d417f910652a20adc49d02b6023c0bf88ed1fca427435f865912ca06c4b2f90cf12a61fcc862872da6a6288a0bfc15b011e05fc39690c7133e43124d4c5731f55267e2b981b909c63eacafb472d82fe01140ad808f0cb23ebc396909d29c2378a396cf71326e3d8a0bfcfe502b7023c35f86590e5a23b40ad818912a612e40d3817e92bf3514973856f086e65820bfc8ed26261fb43f887f3240e202492c895f1f6205fc7bd495f933e4c4c3f992590fe220243f6920711da062432c89a9093651ec0bf895f086e43f423499610aa260aa4d4c8ed0d7e465c881982b161a06c42ac8b52933f4c4c3f6920b11da062402486bf0cb25034a709215086e36fc14d996112be23944d54953b26210dc72c92e7034a254a0adc08f0e5a056c47690371ff22944820415b811e1afc32c8579326222cc7a68453208265c40ad892f87d6290a396c08f0e5a26a463f86bf1be2196498981890fda1fcc92c892f2366466424d94c7161a16442b7899e925f221c90586bf0cb224bc4a18b0d232d31fe35f86591f663ec40dc8573031a138c7908c7e9be340e481b902d089240aa4d4c72d011e19647d789a91bc63eccc9b8f7a9bc702a404786591f5e255c510d199326e43f24d4cf4d0152023c32c8faf205a255e7cf89568e5b023c0338df11bc626a4033872d236628848de857b1de9378e03390391bc654ec81b4df180ce11bc024865901523ebc8828df10312537a6f8c0a90cb23ebc882887d0ff6204c81c934b1ff124be905856f0cb206e4ac18f21053613844d58469013e4ae44974cdf927a2e9263fc49b10da2284a0886f58dea14725ffc43f087646ba5ceccd32339228e2bb88a290bf10fca3a408f811e127603f8a16811f12747ce849d011e217c6698fa893531cb47d940c5818a05d40d889a890bf3d3424ec49d22f6023c24e901f1a1a459a24ec08f093a217c66990be928711cc0dc857309c63864ac1485f811e127442f919d26261fd498789431493465cbe191a092872e748cc88fd2a4e466a42fccd3093b023c24e9037207a081610290408ee706ac25186c987d62eb2325c3e3149112767f2903d205a012424e88fd1cae40ea24ec0672072539c24bc2a11002210c1b5d34320810a661ed876d06e907e62cf8810811f07e47ce81f9011e3eda10ac59b298d023e047894303f208547b68f8919be3ec210ac1f91f3a07e47db894303f2023c7c4859f1be210b47da41f9811e07e48bd95d122f24474133829883f3023c4a181f92ba244dcbd5842d238907e6ae8808f2fb6250c0fc90a7085a43220fcd5d1011e5f6c4a1814b0d922ffcb19821b042a531c3fa849d092e3bfc8da930f108620a442f8c7f04ce19ac1b581f9213e192c3b946c9aba25f6c0158f4b0d913d260dc969697ff) (ReplayFast.packedGroup 6 0x16c40e690cd1cce431c35f865932c23df449c8555326242740d396fe839b02a49ac81cd04f709ec227815e84f70fc425693592cc616c42288715089e28e20e6cf151e262464ca091c0837309dc01581cd037109de001917c839b0fc425693592cc616440e68205123246e48e096e90fea1fb4987920b240e19ac22c86471206385c88541cdacc60fc438a802b239609ec7878f11237e20cc0c896e922121fcc8e681b10e5906e686682052195001e29e802b0152001c13b8205000606e422783f100a21afc32c99610926586cc6e8a11039a0a3c73390c5213a340429696fe851f4d642bd4277805645f486683f126b2124cc6e91b8837300ac8bd844504f5001e13b996d1002237442187fb256a1fbc15281b908e600acb74827b1612028cbaf93a712025e249a1869d0b22001c37d87990afa598c5c88ecf283509ee865917b26b246da13bd96d0ff6489440987ef054a06e429e802b01525ba41c1827720b242d48ba865305120a3c00794fd21e509de853911d26b244c211bccc308f23362116cee31bb61b2c7414215834e2d9a031d3d72b4900ae50b844101ae60ac224802b00c6000cae88ab91ff62f54cb0848501c715e413f40638002018c98987f326a606248e08f49239d018e0718441042a184c01584490af256f403193130fea4c3c11691391232472c4598647263908b60718441042a11242bc95bd0b510856000802b238e1f5c89c40e381c611d422096bd0bae010468c40e380561104c1584c30892035c89c87ff237215348e084d101c6471c10a917d1f0a3bc2071c441089260ac261854d238213542688f13005644e406b8eef22fa08d432382a1162d00ae22080d70056038cae882cd045a472c8dc97c3239d08b606b844101c61704b5e85e12ba20b3413d822d0056473c11b91c0845b60ac26888b30cc61b4c3a78a8081c7013c220807114e65af4c1580d704ee038c10280030bd23c3cb3183f105f208b42e483ab158615e439b87a1149e4732071c0e304f700ac48c40e388825af422496c1009e01c406b80e30b1261dc8f382ff11e6026a071c44130561124b60804f00e200d424680d70056038a13bc02b009e1104b5e8449305601c406b9491000624644538ebf0a22038a098c09f1dc1038eb608919026208d4541402b809e1104b5e844900e2035c0548691031216a4a4882b304f65f3c4f682cd01c6026cb7891e704ee3afc8bc86d50e7227bc50086070055038e220844901ae16a4166818904f65f3ca488691009e02a48bb8ebf174606e407142cd88923c94c15427bad7a1124c1584d5059a112c13d86c3302e4532166c0a90d220acc0278071114e635c5418065054a25340d381a505220b344c09462914f196cc3b91e73052026a2d4c6910882035c2d48f0f2f9e018c7778ef08d031a0423f488b97da310c0ef8c3481c7038c15289828c1b183459d860b15e11836303860d15d521f60408c7a90af4714a9f919c8fff46e46d3910a888311040c482050ffe000c42b818901ae02a435f86591d0a21f40d38881142e3e144b785109103069c0018b4d142d21f605480030cb2035c04f84690a063e1405f4857888221f432c8faf0082215c87e81b1054223ec976487d888208140c487ffa8da4672220c87d054a110402080a910ae3bac8b38ee71a66467474284c520b21ffc7d4487da33e215e0c4946c90ab10fcc1a444185424c4c3f6920b242a0ffc00a97cf233d0dce200844101ce03a4440813b06e51ffe23a952b241d1f2e3cb8bb280c7000c8bd917d1da63b3c031459980861664c3f80a68e9713845858e9287670b041d993f28c97649c449403395a200cc5d345e385464c3c42188392a5a0afc91e85912009125e1518b83014a0f5c3fa87ed261e0a2cbc6975e84ab027412a400584de125c0029898892f0a8c13782bf31322104005930288df1f94404954c87bf633c1ed94fa802700e423884e3294e028c009923e869b0f8c1ed8770840b285c10280032cc616446e24321895a1042102c205200e199400180a90e9640b4133c9f9017d0816102825f015202fc82082a1163a0f8c97a902c84bf40e4820823788e6192a0e5c1f72a0e1f2c4c895e882d7193442a413f82720f8c9c1408f82d605a423193c480f71964b0d89fe80bb5c34aab4003827e0054001808f00ba23b487981b1039605dc8bf807b22ea36d440f8a2280f701ec71d917f0d7e15e4c63892f11c1072e00a901e80bb00540019177203e072c8ba805d1f3a1124c9d982a8397005480f9177037211cc04780a90a9e43cc0bb84ef14ae5f048bf413f802a45ec80f8015027e43cc1ef8c2c827f005404780a90a9e45d4be1917e802b005450b407b8bc608da00ac1cb0642099c00180a9089260acb5e807b09a217a400a86590d7e65842a8855729d61adc157890925160c1403286590006574435f997100e229cc4b4834d0dde1e0c3438a8b312a16448e4842d2275005600a81cb04ce01148db81912b4a1fcc9a9813f221206c451191cc827f099c00a8045039646dcad287f326a61fd4433808f00060c8405480cf0a0204fc8ae825f2399072e1908015015202fc054808f0a9e000c27a81cb0af2640c026844930565af47a58b0d32c213442f4802900ca024435291cd13861dfc601892703a10c8650b800308920c84cb0857b0152023c2a791050006)) (q (ReplayFast.packedGroup 6 0x30dc3619918931310fc0024983808e099409c956b01cd260603089e492d31d3cb2149638e223ada0c0c181148908a632c86bf2b8208a4343494d88f611f46bc494b8d7e56c24a1d2db13b6543a4a0c535072e14ca014c0291d990c860ce810c81c70fc4c158ab90892500c2d883ab090a3cec3bd843301c60c8249fc5971a624932497c0a90ffa1f3ca6387f8924f636c6fb49219586197c7d749198e2a372a48ac2a91dbe381c2e288c2921b0fac65a4909949a5dfa481c09d1165240602484e92bc24bb4b0087f103ba3a020e6d6e5054620d441e81cc91f715cc9a581b5186515663268d0509d265120cac559085d0006000819491e70004c7c48b18002273a457c0011c9922a60009068914f00047b048a3800241ea44fc0011c7d2206000906490af000483148558002419a427c00120d5212e0008e5290670004840481380023d62401c00120dd200600090708fff000482d47fd80023f623fdc00120c11fe6000905e8fb7000484647d7800241d23e7c00120ed1f26000907e8f330004848475580023d7239fc00121051cb600090968dbf00047ab469d8002422234dc0012125198e0008f5e8c3b000484a4613800241e22e6c001213116ce0008f5a8b53000472345558002393a2a6c0011c91145e0008e4a8a2b0004728450b8002391227fc0011c85139e6b18d490802353a0c1d7c52a16060a272c4711b8d1356238869a896f0c54188830d0602554c333448d8f2e11c42ba88ae88eb008c00b810888e7125424c87de88b3070c8f140e78076039a228cb410f662cfa225c001210d111600089628883000484543838002423a102c5790c26500c1f884a9038a4fea0f9cd151d9102ce7d880bd01530004842400d83e611a2001c39f310d00060018205001a000405480b3207d097e3e18d7c82332ffc8c74003800240f408c800d000202a40599037207e000c32c86bf130e3ebc81d825f202e0e0ccb084370886113c8168fd71e990e0e0008ff9001a02a481b856f0af240e48828c0c84bf00040069037015202cc81f80030d7e19647148e250f0e1a1c2e185b127ca0c842bc825e8643196435f868732c2102429942a5a04a10ec8184119854a000481e800d000202a40599037207e000c32c86bf13ba535ca3285c71f5e1a1c80b85311ff2046493b8b9e85531ba436a85b31e890a96000900685431e5c2ba8d5c818b14248b0857701890a3e75b874f307509fe2b183cd0f35039e09c80e683e716fc0d88564839b099474341c58dca13fc0d8861d0ac906c627f875508d104d637486630a2102c686591cb10ae3eda033d0c902723ed2008cc7b08fa318a006c001001a40e403381c5207900360008067016240fc23a8e29207a3894284800d203e04d42e0903b055206c47a6920f002239e43fd8ff9205a4ad45b686df1a0a589c80b41b18002019c058903f207a003480f84752cc6164455241358002401c000800d203e019c058903f08ea40f432482a9284a20e441a88011196483c3e78f4c801b04d40008067016240fc81e800d200e0fcc23a86490552512c0fb81f2801b04d4249800103623f9403380b1207e11d481e86490552360400690172e663fe209ac00103623f941ff8067016240fc23a903d0c92142405482a51b022fec0069017200e3fe40ce82e70a0204d405f41b187e6000403380b1207e11d481e8649031a06c42e6880f108a200c4508e3d0a2d06c627384e5000206c403380b1207e40f4324849b031a388c71390410ece333c2ce859311ae23c4aab88a9115a1f24bce88a28363000403380b1207e11d481e8597282221d4436887711ba48ac3f5851510aa40b47a684492d76175cafe40b18002081481e40678002019c05888ed1ff202a40bd80bf000223b47fc81b10a7a38a471280030d22113c02883f1039a658442789210aaa24fa058c0a90a12019c0018e85000238a471286590d7e285c7be844f20b2598c1f899611102001c2568a0f04fe3022033c2a1051e11d400080a91c4a38a481c82a5064240ec3618067088e3bdc2b79041017e0f8cb5d982b113e175c2688ff9013e385c15994af19f6346c1f590070f061942033c00101520a8481c832120760a3c1598653000240b436182a508ea02a405880671a0e114c05f4067800240b403383f50d8610dc20e95bd1a1e41042ac812b07c6367c67d8ff90fb60faa058c47501610c86000828f0bf20e0c80f87fd00020a3c1908f4d054240e41c1901f0882401c02786530bf20a9423a84492d7601c40068ff9013e385c72a88a6888311d4000873f1a363974684902c870700041908f4d20b23992190c0010ff212dc709901f205a379c80342cd896e40b2150c28f00020a84b82900685430a84000901f32da17046f38801207640b446e8ec8854311d4cb6865318fd0a3e000903e84ef19249fb41f38a1650a2008c649054a11d4006c1f3001a0044a204235887610120f9c1b12b122f92058c2a90ca654dc48a40ad814a47fcbaf40018002285a015d5a7254e288a00ac443000f015419099388003001c0158001008a0ffc00a80a319a60a843fa87ed233e20e490580713056560c05691c10512135426884590c8e08d405881b1221500ae00083ff002a00ac69b41b9909628ac9438a40815b07cc0568a532215001ebe780018056001c0008277089e598c1f887150372) (q (ReplayFast.packedGroup 6 0x3d3405f809d08f215bc36194910b763e7437094bf048218fc11c94f1052258cc7cb893d07d61fcc9a981f103da04cc0d680bb04b61f9c0d48ba5154e12e2120c6e102c611e4a488f9d0b761b0c33784c90af23d3405f809d12ea09e413a873b24764e8ca8c82410dae2884328830d269a118c1f58f97127a15b45d28a8f1d611b862dd86c302c611e433784c90af23d3405f809d0c8a18ec12987d10dc206a43f3ce1711da2b323e8c5bb0ca2251414887830bee1ba4a5646e184a652447ce8f97127a0fac5d2994f321e08a42fb424184f252447ce85bb017e09041f686672aa623b44a2822930fa3e9cc878cde8cdf0c54181830f06261b84391980f024a16ec13e44c99e9a02fc28384c88ab33de45c38f768a0f37cc6fa8fbb050e0f8c28344c98af6058e7a681631f5202fc361847f089a3e7421b84c90ab21964476987d299e164492386871f4e172c337871987c63eea337cba91f7615dc7d84559816651ec7dc8f6d0ca611b422c80a11ef513264d789030f0e19f449e890c82c71b0c23f844d1f3a10dc05f8f4d02c626bc3c3893d07d615642648fb28ab31e1c413961d050e1c642948e5f15223832264c9af25923eec5be8fb882c73ea42268f9d086e1b0c7d881912bee533c7d987ed0b22138c2b9922102c60ba2262cfb11f6e3e547a6819b0eda19342628b0b263d13167a684c503361db42d9809d08d21384264849311a6146a264cf4d098a16cc04e846909c213247b6805503361db42088417094216441fa866f08d615647d98e171ef513263268f4d03361db4020931e898b191c99240878546132200acb4d04de1f9c0c880392b4e1fb43f887f3240e1f949a98015010662c402d8009263261c405d910d035a580a00ac7e72b4e1fcc9a987f5108606440438909169a02744ba8a59098a3c4c8cf8f15002a4ea2262c26f169a02744ba85f9098a5dbc74887d10886288c99b800724c129668be8e132239021e13787e72632569c3f887e500722d3421f808700b661c405d81ad14b124265a68909086e2e8c6f38b6d800a467a484d49122fe4ee48be4819a14e294485a47e784de20645a6890916da1f9a484cb4d0a12388413780bd013a25d42fc88f529220a048168e2500ee62ac00a8b9d028a069c3668ac691eb110c81647e784de02f4308808b0fce4d4cc58904090332d3481f902d00ee389471080bd013a25d42fc81391fca00545b68611203e00fc40c98ab2d82175c5ce88c911ea3fe42c890071d4e524c80b48198a12407c05e861102723f94099847908f62e447fc84e91212206406080091e6e2b02484ce65207d2066099903f1c4a02744ba881901722424c7a82910ad22a6cad54819817606b40ac82a31032344442181e7058524260d48909158929661378a59000a442a5d1c5f900fe115421b95a70fe21f943fa884304de022c61888b52ede452c52c96b321e52e7e2fc847908fa2eec3ea4b9188b2407ca3a8fe496db2d342fc819102f62e4403b8ff916da2e7604e8e1731be61c25c8c191031a36f47f14b6d832205ec04e897500ee62ac23c8ff9038661c40bd819116da14047fc4b6db1ea15a20cac47903292d363fe87db27720e0a59dc8ed11512c769eb939e86bf11b41af4b1b807e57cca1641d183a20e0a264c99d09912c2e02280391f392bc627a800d038a04d45784b0989ea4ce49e584852a9d2bc69a684db061a1eaa38fc71f062d092601f843b1bca109c9f5939f08061014124958695b71c1c3c44ab986b60f6c552c3eb15c90df61e0837d06a52a0623d8aee94e710fc8bf4a578316063c7f84a51887e5eea4cad5e127ae4f6235cc5f30d711a664ca87c30f7a32022f6c09d08c665dc0d8856c8a0f2e0c7dc42d5890a1364c868698843f027435f8659104e586c16a8a5100ee110c3e882a71bce17b4b2e99610502122c52b8507043e1b4c343995909b210ac18080550e721b340d3858b1ea63f0c7bf95011ee5295e221965d0916027427c891731d23be2528ca5114a7209c32c86bf013a403c92390130d0d29467a682d5104e655435f86591f6629446ed8ee307de4fa2528d93f0f2a3ec42b996e90fda221c7bd8fa908d65dda16ac6590d7e244c16a801700ee01d405b92110d6a4a5c20b8a4d89263d347d984a71f6129267e184a71f790b5635f809d149a01ec2e385b914920c1c16a98e91c020a04b2e81ea949b244c35f86592c36209c5288417171e294420b809d11721afc32c8687248e070441385052832033cbcf8a4c94a31afc32c8687248e070400d8057149b0a4c9238fa5071256fc0b480b91355292635f807b081a22e2522c09d157e14ca51ec64d1ea250ca51cc92b178528862888ca6935f58cc73f87f108c621c44d78686943f06841a946f789ea15e450f847e893b23b43c1849d201507ce0f9800b0ded287e21b8e7e942f2f7c6b596ed19d52856b74925b295128466eb92469403562c61549ff8d0e185493749f982724e0a4f7d47d106515661a2855893db1ff405e84432cba27b402b88a50e560be24f6ca151b712296221807700ae22949e849e580fe05124eec3d1041925ce4b98359079602ea228c4511685143e63d8c770f6631e203ec07d2a810abe28782ae939f39ec95249c3887e1a724d4cb1b1a7a077460049a7813a1ff24cfc43b1301265662087b5187d26461f1857713f6) (ReplayFast.packedGroup 6 0x129c483411f9f3a047c2d98f4d09260314b0f9633086e5fa4bf687f51d22597442198e9090a1364180830d025e4d14492411f89263d347ce821f161616cc04e80c50bf21b04685961f043658cc21b97f32fd61fd49be8575108614b428f81630c8e19841f18b6f1ef6083c7db8df52686409c14d829d0ed20b147b686371f2a09840c48b95171a0e345c24105818a087c7e284a71f7d0366369983a818f070c4c240c59e9a16cc06280d9089a3e7421b961f0926253458580c71206040e4cd950e81b302fc06c80c681d305c4011970e81b3031413f86c1013a253410f85791206047c32387f5261e19b433587610b22543c514817305163e7498e80e901b2040c08281a321de3e22074c09d018a09fc360811f0fea210c13082c507c6021c7ea40d9813a15e4062827f0d8213d4006894d1206191c08f87f5261e19b43b0950f012228a40b9828b09261fc44388f9d2d264c7458584850cd61bec3f993531012210c4aa855901d203142fc894d1f723eec9a697f507c610646f680d906e50a2e2e08f8928e23ee2074c173092615e4585855901d2525c0608f7b038606841dd83cd18e1047e10f95f9014a3dec0b9811f17ed056605287f5107223744219767051648f40fd815884ff64c4063c2d91299031606280c71f3a16cc04e827f327a3ec213fc27f12990b667d8827faf863eea063c94d1f6a5e8cb1940c5818a3e74b1987f50fe24c3c438894d1f6a16cc7b6859718560274a08864711663ec2062c5b31f6a276404e8df51be61fd4987894d018a031c7dd8f892f863ec42bc88b312fe19a2063c82b129903167dc894d018e0314c3e80a50fea237498793811f3a38cc764894d0c9212841af8f88818b25340638e33018a047c3fa930f068e2534324866d0ec25ea47ce827f013e385c3358591043e0b647c44347ad6616ca16ccf352c6d09fe2bc97bc823f4c4cb1996e9014a3e7405981731d9615e436f95b504fe0eea063c0c50cc6031c46a87f72bf24c4c7bf96b31ee5031e7018dff129a192429e866d0cd61bec16c987d1ef602943fa87ed0fe6237441c92071706021ca3895d3247a0d241a383e307c2002c00781fd03f609c40ac882d11821f7c42996a509e2131c0d780c7023d0b664a686490cda198c062835b029a5acc7b9931303121fd441c828b9706021ca3895d3247a0f841ec834b03f620bc13840c5929a031414582d9017e240c323837707b6063c45a80a50fea4c3c421866b0c165d5c7e6437785b203141458437017e240c323894d1f323e6c7198f8706be23543fb95f926263decbd68f6686bf253433597a90b224f447ce42d9818a0a2c21b894d01663e5cb7487f5261e210c16c8f991f364e04b7b8f9d0b224f4471742d9929a633c1ed8fcd058a182cbc140c5929a087c2b78579016618bc062428b929a087c14580b31f2e5ba43fa87ed261e48ac16c80ad2a5a633c31a85910b2e204c7178f9d27a2110c7c9835f08423dec26195b485b302ccb7487f510ce4c3c7cb894d043e3f3480a8f9b1f3a255c45a83db0eda0ddcbc18f9104c20b642c8805721dd0a2e4a6828b2a1e4f2c3b08173015a029445387f512064c3cba3428b8926587c7ce84b130160294bae87f482b32e0c1ec83e10546194c90d869708ae02943fa87ed1072481c145923d099a003c4878159035e2032566cb2115a63b7459b83eb072e29663d98b3492ab0c041868311123e2552501c2ff066e0d924f3c75b06b1253610f8fb6921319740b148d388f611f46be47e7929a280a3b5c76b04b51f460e183bb151e35fa10fc7191e9a2e0c10f41f3854617640f946e1a6963db2364c44308fd087e10f8fb88cdf027c70b45e587d606a45d445079ad25bb45ee44c9ac3e3e7212dc5770483064492e422d8e9e493a10fc5b301421afc32c822d0d0e164410f88ed1e9a61f4b0d809d0482209a116c0a1043e23b47a6987d0d7e1964b0d822d0b66027441389031f4e1644120c24132c210dca678f9d1be63aaa120c09d08f223942a8965d181108b611680a1043e23b47a6987d04821a14476987d0d7e2e12120ce3b0d7e491c148828114c63ed2116c21f11da3d34c3e86bf127a1b2210fcfbb0b66087c7ce80a10d7e3d3402288271f6615d45b780a31ef61fd43f984fb108649642bd8fb1213e37dca0e8b1500da124cb998f6c81430284223822d2d6a02fa116c0a1045a3bdc2bd80bf0a0e3d32116cf4d01423bdc2bc822c82c7027423440a19be61b0c0b184790cde13242bc8f4d017e02744ba80a125a613f4413822d81663eec9dc8fb8814309040b184790d860284ca3825b0ec208b418882ff24760492116c16309923d345e98579017e027423c856f0d8609f419f863b10a211a428888e5045a13847ce82e92fe22aec7e0425b84820284ca386c302c611e433784c90af23d3405f809d12ea288405996e90fe64d4c12d88511fbd096e0c8831105fe1c7c0d68a231f750286361816308f219bc26485791e9a02fc04e89750c8a18fc37082ff00ea179412d923b274602ccc388a211bb63dec3238f9d01423ea42368fb88dc31b0c7a68163017e027426489750af2090423c86450dc218fc337856f0fce61f44288a210d120e7c3e848518cb22b323e8c7072476279c17e8b8d0fa2491c15847d18cfa1444a9982b110a21bba370d825148109060b184c90af2)))) (q (q (ReplayFast.packedGroup 6 0x2441f884a900a2598c2bc84f52672171c5c487910d023e84aa0867f04ba00840d287a507fa0e8c502809a84ff113c3629930840b15e427a9339089e64c404883f109520144b3185c1243a18ac9fd8205052a1e940108999013748c404d417d8f9e1ff40be82718fb607f65c3838282fb1fe40c493a5014a05f447e93130fea4c3c34e9527088107ee34e8597088105f632c86bf11da254a01dc189027200eca77817d195a39c400581fd03f606cc0d784f30106235c18e88048483263441f421f831a15dc32c87fd26261fcc92c821f09361bd4a63421f831a0f8c2bb86592c36142410f81a70cb225bc5d68bc7055e11a210fc7fd031a4c4c3f99353316204e405280410aee027c23484e10a061414b00945509261d841f88687113e1644b5492d3100610b4309420fa4de2a2c10641f38a6a3c7c29d415982ee063c42a41578dd21b5425e41498572312208fc8c11216047a02fc2b907c2201409b805e823f19241d982c1057e11b4bdc41058ade56f2064c43f007256940c88dd4818b167cbe840a58b6605241388f4d020a03240c8811f043e5ccc0ce8295014a15cc0ac40a584e23d340c880a50fea03140ab8f8c82b32e0423e8b84819303240a4c14906950326064827e82af031410f8fc51e9a010cb9e83231f3903267bd835b04e203147378f4d13a6041404e821f0ae606d40ac82952dd2129c12087f50fda1fcc1d687610dfa20e490393530182003c16780c902ae5f040f6834306920f5c1d183a705c604045df816b2abe0a2470487710caa4c6a0b5c3d705360ae4708847d183905667bd8f4d04e2041408f805305ce15ccb7487ed0fe6481c9a98378820b05247a681591ede04143fa9312820b3d340a481591ede01044a6864d020a3e7408f930f02d60d3c7c5416b823e2f6cb95828b1f7905667a6894d020a3e740a480c502b20d1c0f98f711eee138c0b594711ec907ce4a68159041e05247a68347020a3e7408f94170fea1fb498781f3244212842078591242d05660ac8f6c82d703147b8811f00ae58dcb3e85911ed60fd4235816a82b33d34a0b87f5261e01044a681051f3a047c062864d02b20c8c7c6834fa72e58da191c0c5023e2f6cb958fc305171644226840e82b325343268f4d282e1fb402081051f3a047c06292211f5259f47fe80571f6a2f6c7c4410582923d3410f81591f7e3dd424d810484e305247d8415982923ec47b68f4d0936505c3f888092df61fcc92c87f5261e51ec21b819704e20314a0e95572fe603146fe85f91e9a5ad4c558fc70bae0564baf42719eda3d340a480c526261fd43f9930f24b2549c7de941d1f8505261bb8f6d06be05240d1894d04e23d34062842132020d3c7ce8b0b0646115c1458f7a88af047c7d798e12bca4d1cb99865f32ae37a4763877e8843047c1af81a304e202740628421282a641498a847b13c611e4ad444219e9a253408f835f018a3e74585963306461fd498795271f863f3c89a8b6f2e663dfa0a4c11f05a20c2417d81492c8d0d7e04e811f10d21d8c7a6987d1ef602943f99353043e0a5c7a680c5127a0fac651834522c25f048ac427186ee3d3408f80c5043e09c47e28fd11eea0a8c329835f32023e741f99633162e1fb47c7979100a60dcc7c0435f843e09c47e8865305460ddc7ba80c51f8a3d3408f8fcb1c263e3c02983731f0213bcc3e81b52ab6207cbe08fd284e30ddc7a6842104e23ddcc808b0b014609c408f83771eee1084c808f9d1e9a2c2c1918f9100a60dcc7c180c51f8e1fcc9a997c11fa90c8ebda8f4c84e310841bb811f018a09c41af85c11ee23d9426a8f7884e3083c7ce84571f3a16742cf8f4d161610842fc8509010e2e0cb198ff306460f6c1f187f5107248f4ae981fb139a20c41384457afce3d32210cf4d08421c645c14421841e3d347e684211f3a2c2c500442186ee3ddc0628fc7041e047ca0a99050b223eb433588cb1e6237847c14377818a3ecc7a68041262654043fa8f7b261e3ebc3238f4d023e087c7db8fbb0ed24a0cc368f9486e760744ac435f889a0154208434b843e1312145cfb316de3eea0f9c11f018a3f1ca9685912c6e103c7c6844d0b323f0a08fcf4d092607cc7ce961f03e63e741458f4d1616106408f80a30fea237413f846b1f7226ccbf541f3823e087c0f9834b0ca63f421a5c1f3023e083e3248fb883e7047c7dc820f089a10dc14581f31f69083e0628fb3129a047c7dc8f4d041e164433588cb11aa20d43fb8cf4841f3d3414593d10826006c01b80a30fea1fb44218de12ae23dec6f78f4d018a0a2c20c820f153a12c408f821f03421e4c2ac82952c7a06245c5854716fd0a2e7d4811f018a0a2c3aa807706965974242837286973d34249835e85170d2c145435f886e110c264434b86963e741af85d708e21cc47a6437389b204bc6fc435f818a237a1a5c5b31e9a11c424982a30ca62674b0f88d9086e5e54c554347832202ca145cfb9023f047c2d9809d041e253414586c1321211342e0851f293a197c16c8df315850b66181831304fa603a145c11f041e12c47a6828b05f60c1c6ee8283031233849fc428b9e9a047c10784b1018a0a2cc3e80a50fda481c7d986e11ef50a2e08f820f0b6602746fa892084ff03147d9420f818a293208fc5b31e9a124c0628f9d023e0414b0f821b086e165c52496b52fe6) (q (ReplayFast.packedGroup 6 0x1f3c0009359017d001e03481130f9e02fc02880011d3e1964b0d802108321ff4b31844f07e230242d89961092612b45048a0f000e038c253851682271a743e7802100a21f6c13880be80d31a743e780510d7e00843fe8069089e029437587da80d3014435f8021292209743ed402180d2008434e407180a21ff40c2895e804320cc02880710cb201e4153802129d501c603880bf00fe2d34059407180d201c441987db00a203b477b81098af2027a076c7fd170e1872038c06900a2000477199070e7d01a60388069000203b43e7407180d201441ff817d0d7e042421b8070821301440be86bf0cb21ff40348109014a39641c196df0fad0426028817d0d7e0ffc0348833089201c6c98809e80d301a43ed81090f9e1ff403888010b3610b2038c0a900a21afc32c961b0bf21ff40008113086e270c47999610a160294c5d856f032201c499a95e10fe6496409687610d0e1a2c11485c5052204c439c81a90b1504b602887fd032252a47578b3b0895044e0548833017e01443fe81910d7e19642fc8449161a15bca6785910d0e1d8471d82e90e8e1384a75410982fa02fc028827b000103b6c838832813f01443fe80010a1615343e7844b07060c7c076406983fa1ff2028c7fd0002027c02880a932021a742588068813f014405484410f9e1ff404f81090d3a165c000854f04365f4445484930ec2543c1c18b6f0895042604f805101521f3c3fe80bf0a16000447e844b03a60e0c076cb6f1151027e02880a908821f3c3fe80bf000201143ed86490226112c07688a91e021ec427d8001033e55240678f01268e027c3248113009a2f9c70f8ef32d864c9c25993a3025a2d5408483830ec20bc4677411380024c9c1c187610ed2398c0d187d681db19241f997910fda57e204dc7990c3a2dbc427407d81da03c429a405180a21ff2034c00100aa0fc4b3e89ef0149014622097c30705011e176878a80332b140eb8ae103c6079456e4001800202a43fc93a5014a01441f880010032011cb3187150976122424286ed089e11fc2b786f9082a124c3fe809b282e58043f984e926a6496428e838311521d9c511809f088206b475c8d8480a31ff4028809b003200043e787f9125e126c2cb8901088222a44768b4c80a301a434e4047817e011c35f8b4c808f01f43fc806902260144023813b0ece1102028c0511145011e023941110ee1fdcaf087fc8227044c0fd87ce827718742e685970f91044e02381130aee18742e687c9199e116c6664113808e34943e7409b83221ff203ec7f90882011cb31859107e2124c02e838280d31ff4034807d0d821b0c39693b90b9901f61c187f90ffa01a4220821f27721f6a034c3832f861ff2023c1970ff90066023844b0ff200643e7992d0ff901463b387c88033112c00c850b274a0294419805100023fd2023c0010151006600c8493000202a43fc92230ff900663fc83f1014a000405481450ae604e400c813b16550066271846b07ea376c22081130ff9000604d8069040a00047fe99090b82261c2b787f90032112c419807d100211041fa846b07e2011c3fe80a5031256e403081391e861fd43f681ad220a20e40e540e3915e155437740198ff2081403480013212113404d8019013e269ca028411031214b452a40018ff2026c00089a7013e112ca8088a8800301a434e80012cc602fa000c0690002099c1f880a501c61ff43fc883302765202133c069040a01f6285854d1a01000604d8069040a01f404880010ff2112c2a6937f09f622a4a8087fc800301a4000807d08f60a24102809101c61c3c133428989522f2c02b841084cf15349b8949d0a4a0fc405289ef0ff901f6034847f089e029421b80e30ffa1fe4a4088328003038c10280690136196435f961b293a13dc27c8267089e1a74000840d00f9000610286591f5e1ff435f80690d0e38ec3c385290a4a0004a32828114c5099e32c949d32c2403c28f840e81c70814034826701c653ac79d80be81c701a422182671bce026c010842f31d2038c05f426784ce0a244d3426784ce01a422193d10b6a015cb3e82051e56142c561428980d2099c02b967d0952110c9e885b501363cac010842f086263a48f283ab051201a42218021085e026c02b967d28be14ac1868ff708fa0e0c5aa820e8513027c03484a9040a026c23f86a5051214c43bf92ad0002251a144c46708ca14dc3af837d123909fe795842f086263a42f48ac284cf08141338068840b01a404d8205073202fa102c0bf10661fe43ed8069040a1ff40c496630b224fe42208271a0b209764bc8800840b01a4b3185910fb60ffc10284450ffa11040c496e2840b01a4b3185910fb61fec2e085b90ffe215c32487fd0086563209dc43d0d3901a63fc80bf0f9e026c0be844b040a11043fe84ff0b5201241f981892bc21fd43f687f10fe64c3c42193532a4e1a74229937d2ba215bc419838300d211ac1f196972686541c0f88ff327f206ec14e84ed09d604ec3b28e60840b112c32c87fd1f5e441499988a882fb09c43fe409b82fa026c22780be813715e404d990909ea1ff499c9931017e500ccb0809107e216444a193870952081452788810b9a22c49fc420581226584c8487a10d4a3b6414a89df13ae271c300869c813702fc0be83f1089e12a4c98809108660acc26d809b040a09fa04dc44f3262) (ReplayFast.packedGroup 6 0x1fcc92c819104de099486490a70b8201bc84e810909d2074e86593af219d000e7f2857900064df48678b872199000e000857909ea3f9405e80a5086e113422390b5217e51fca0090a70fc621ec9f582610006027cada81d1b0ca4332001c965299e4b9c2c884932a1e4f2c00181a48397000402890c9218a3f940c8843700fe569c3f887e5039642d422a94d10832432c00a88ed0211072e8648443279e42fa084c1090277000423d8479017a051436681a7026a43148678577178d04d60008437017a029409c8e8c8213000405e8145014a1b340d394910972072c09a813913d62b3c0849175132a10048da85bb15a9042625c80a5027645fc2bb810883970004a4880bd014a1b340d390c51fca42d409880010b220114ad287f326a61fc43f283ff0972427486784e907c615dc511876b174a35140d690ad1476100414888f71d7504c600080452b4a1fc443886cd034e533ca638437026200a40528235087e42fc86496b5219a281c86586c30b762f42098c3ff00021b3405e80a503a2074c09881cb28ae5f0c4fe41d183a2407a0e9c0010d9a02f405281d3087610fc21b8db703ae5694a2b94c70fea38c486790c9217e210c13283e32b7a01dc0ca976883af3f944088ff883a7074ca678fe524f63fe20e9d01f223a30c4a8f41d1a23a30c4ab241cba21a433c408917e832f406cbed984b2279061614a8b5682fb44ecc4d91ce82b32cdc59a87b7164104ee24d8135814a051409c8ad08263407c81e8fe5200e40dc0fc8ff8825b279c1d1411380d2000404f80ed0826103c97480172aa661c2034c09f018e044c00085010b2a070c0b885ad00d1044e00081c33156031c8fc85e72e6901a604f806901db00042808163038615b42f683cd1d3901a6000806f018e02fc04f80bd014a14040e180690256618c0b8817303560f341c58387077615bc23e81090d1e5fa419440c7800201dc5ce98aa80d3000404f859500d212dc9a6406f800e000404f85010b2a01bc04c847d077656d44aa83cd018e4d32037c001017e02f40a280a508fe15bc03780ed218a04e4bdf40ed813e044a037c0a50ade042404f84b900de03b4bf8406f814a15bc03781088227029408484b901db02940a280ed02262cba084d0b522ea04fc8bf406f8002001c25c9679028a029404f850103864cec2ca8109080203b408991b9140e01bc59c897525a5044e9c1849b07c6433a076c0ed014904260a280a5013e2cbc076d3a9027249849dc90c4817f000425c80bd028a02944f5901f206e3f94a3a89bf01321af4597409f800223b405e809b013e02fc0e18501055a058c2f6812b02e20d4cc089863015205141c386a3160102a605281390062498405486bc81c7646457140bf800e000428080bf315611e445f83ba817f000403b82a71739027e00081c30176008cc318073002e3a948fc809b017a23b41be809f03560d4c3e88a8f052e1e3c4b8965708f211f4974810f082252fc9378c8b1985027e0008ea5038602ec01198630a0260441c3809f000256d423e80bd013623b40a280a5017e1af458040bf828a0294580813900624984054d7c32189027e00081c30a023a9405e9811028a02ec0119863070e01cc00b91f90136029447692e9013e0eec23c847d0822330c4df80a918622c02054d7f12fd65f0cb1a409f800e00040e180bb0a023a940119863070e60441be809b017a155c4118145014a027409c926113f6431204ecafd15b2077c57b409b800e00042808595038615e4b6c88b32b6a4d9c45f865f1d4a287c5844099800e000403b850130e211f423499330775025e3c386c30ca101c600384f50af24ce43bf84d1001901a600386e5026901960008051817a0292014c0bd0001008615b977b0b49001e04e80018042014405f800702fa3d1c2b78659000201343618ee30ffa142c3e7844b0706011447e88ed015225ec45495f709d201c4a2a87f30ed6124c3b093530fae3ce434398b10b5616dc09980291271008605f800702fa3d1c000853d004222a42a7857a804301443fe8001000e3b8c3e78b6f0705001e02880650d7e1a743fe8007008a00843ed846d1395019601080070d3a10e403280510ffa01a4054844b2c66138c23581910ae61fdc174815b299e1d843238b7480d30084003869d0872019402887fd015258cc0c894cf0b22546c3ed865911da1a1c45483830ec213a412d4065800e01443fe800100d2038c21b8479135e1e1c4ed83eb00ca212c28a861d01da0c7c521869b11c2026a032c00700a21ff403480e3086e11e44d789db0f0e008420c83ff08aa026404b8001021219642a7809f25ce533c2498591248e298c294846905260194b2a4109800e01443fe806901c610dc010841907fe115423c89af0f0e0fac4ed877b01320e0c5218a67165a63d415a84f50f4e28e2071c069000e008420c869d0872038c3ed85d91b0e0a142f7944f0daa1cdcb0540e38042001c34e843900a21ff403486591c7665847d78e59013e533c2c88747122e1a1a04fc1590ff901a600383ff0212027c27a933900a21afc1598001318e0fac034804d00421064071950f0d0609a455f899902560254032810e81c7027c27a933900a20004c6383eb12861afc0488021083212ac71a89c103a211a204fc00707fe027a034c0510d7e00843fe80a50fb61bac34e4007800e))) (q (ReplayFast.packedGroup 6 0x1442f182e722b506ee0db95f92c66441c7989178823f001c027803b036e3c3478487ed0fe6481c9a9805122b6026c883973309f6589c813409baf824722028c1b706b65dcc4ac9106809f0004003803b036e14247868f09237a13d448197ad220e05dcafc87f5261e210c46e883910ce02b48e386610cbe409c20d950f22b61d8449b403b809e46f402891c521924c4c3f888090fca1fb490387f510722374421930f0312010410381b70a123c2c78380ad238e00a404d80a5028a019c88392ff26d6124c382803b2796543c1a281a5073e23a45368b02815b54b405682a32ba6047cbb386fb26862dca028c001036e13d441380a900a1013e864804f2a02441a027c001219206240db8f0d1e123ebc323804f037647144899599238e45e415195e10fea23749fb91c8837700a486493130fea4c3c0dd91c72a5a16443f8804f092606dc7d78647031214247858f07014a019c237843727a245e4178994a8377001c00090c926261fcc9a987f51086013c2498189036e3c34784892122f2587c01482cf2fd1013e00081b71f5e191c27d90c9031214247868f0b1e0e3c240dd801b002e013c02b80a5028a019c8bc986707e657848cd87ed0fe64d4c17691c505e2471c32f81c104ce456c1a983db2d89099e0d0964b04ce2b22178c0012bc21fcc9a987f510864c3c3f683f308e254b40568363101e164c2ce8ded09d60f6c4b042ed800206dc7d786472dfa244c8ad91c707b65b44238853f03d106ee00090c9031206ec8bc95e10fe64d4c3fa884300520294c33919b059f01dc51891c884cf099c3bf41bb800202f4208967d014a28948cd41b7859e15ec00081b7238e46d416791bd207602f400980a4836f46d481d81b732c24714be191c8836f4724003800108f606dc167903b236a5f0c8e2865914f64f6a0dbc001236a40ec05e80a5059e46f42718573176a1d8421b8191037624cc0db81b5226a01b4883951f16ca3064033819d052506ee00080bd1e1a3c243148e7b0e3e0cdc19f8229239106de00091b5207602f405295a70fe649649a984370d220b3c8de8573032224cc0da9107037606dc4c798b122b604cca2c80668377000400382cf237a06d488391b5207602f405295a70fe21f9410f84930ae63c34045932d27d604cc03381db00b6466c0299459019e30dcc958a131276043a0dbc2cf237a06dc0dd8207207646d42718573176a3c2c783826b04c6214c42d88ef12221cccae48db31b5e2d2c4718d570636349a167d1c9236a40ec16793b9238d0b3e00091b520765f0c8e28577017a0294ad387f324b200e40c888ed104e196435f910709c21d2c757876b0ec2456c34382910b2244d40368a468567000448189c12a090abe003857909ea003214ed1a70876461a145d97b17b90a2606885ae84f7197c35c4271a24215d4893416f82de0002134c30129fd03a6000850103860f3407482b484cf1b9436b878b06a2382a12ece9d000108a679f82290f861efc6b442299ad61f146e6421f8072249a102c00106020c340df892483fb458c0c7904283f30b8c19041d3afb643c45a881d31429075e5b88bd704162e620e9c1912049074659f8aef0c062cf20e5c0010a0a2422084c37f17c502a600384f50af24ce40548bef2796398c4db8abf04d20c243648cd08153001c000857912ea02a40e183bb30822a3c638802331ea61c2054c17300fe06943c380a9021104c67fc86bd100d042600399310f0e543c27a857900fe250c006877505ba27141408bc3226a40ec076d471238d02a600080072a1e240c32d857909ea4ce4048847b0ce619dc4db8955001a22ec974807731562a0c8f3823900b101be0008e671cd602f4052806f1206000c32390c9015203b485f810921964fc485a84430e562292084c001000e03b485f80a900de000c86480bd014a23846f390cd131242d2076c001017a02940378003219251f47f240a9800202f4052806f000643247f280a928fa42fa054c0070002429c03780032192240c323857909ea3f9405e80a51cce39ac0549931018e2594ae78819219626dc52240a9886e110ca5b90b480df00047f280bd014a43140c8806f086e02a4853948d00c242fc221844710324322054c00100de10dc7f280bd014a4314ad387ed2456072c22390bf0152027c0e880ec8153000405e80a500de072c2e090b51fca4314ad387f10fca111c85f85a5026e10dc9f5826304d621c401c8403092a12640c894cf07e61fb490387f5107239a484e810909d2432c2c98d592996608a037c00103a642d48628fe5017a0294ad387f10fca01bcbd390bf00d204c42c881a7097202a40c890cf2f860f8c8658ba502122f4a0e9c001015201bc7f280bd014a4314ad387f326a606440eb909d09d2074c0fc98b1219d074e0008fe5017a0294ad387f324b206440e981fb8b8e16e414041d780023f9405e80a5218a569c3fa930f03f502a60008fe5017a029486295a70fea4c3c0eb80a903f7027c0348113219a42fc2c886eb2a5a43242dc90ca8153000400381d700de3f9405e90c5032205147338e6b213a069c56381f916ae4dec05441f980023f9405e80a52b4e1fcc92c87f51086103c249976d2b41075e000806f1fca02f405290c52b4e1fc43f28191216a12e4bd390bf00d2069c0988b6308022d82037c0011fca02f405290c52b4e) (q (ReplayFast.packedGroup 6 0x4d401d404f807640dc0279016812703ccc849663014a024cc858ff71a2e3ad492a8e3b06be0a54071409381e66424b3180a50126038410a832881c30004003874f01e6038403b84432d2209fccb09640842b085404980f332120384b31823b08f60df211dc00700021d3c533872514f64a544ee820d01760c1417e8e7b2cae005c012841706c608f411d839b052e294ca284363800e000400b84170e9e0d8c14a86c705260e6c413865914a611d45c74363800e1c44923891b1d6e4d9468192b2842b024c07980e107d62d541ca868d04020df423d8ba084030004221969128be5972049c00101e603841b18093088662acb48965d08fe1a94a2f8b5504cd024e0038363129603ccc8480e12cc60df423d8229012605043a9827b041a080414a8ba08403001c0a0827b07da0bec10a8b552f26015cb1b8eb304720804c6096ed158650645e198b5051509ee1e183c704f60af21bec0f33212598c05293d108260a0402a814506be00ec137838686c703ccc849663014a0d8c9b2814524c20df41c193d1050247241c3c60d15cd0e0e07091c301e66424b3180a5086e110c23d808b0fc61f843f7922b007604d42eb8c85206a4c4c861437d81e664241bcd663014a0dde137803a86c7252c07999092cc60d8c2499637081e0d4623d835086c703848e19663014a46ec10f904086bf1af401d947d1b1903ce00080f32cc60d7c29685232c6e103c413844d08ee0d421afc0e10af50d466fd80a4869f253c0c886bc8643582c01d4135967a2cfc2fd8b3881e711f409a80f284a3276c1a542158dc61984c9f4135800e038409a86db0dce1b8c561857a826b001c09a80e12cc615ec2578215089a170416c8d0105f60c1c13e9806842b001c19092db0126340416882d305f60c141f6820d060e0a0c664821481270c0c544809304a10d2e5e1803a8643001c4b4413580020384413851f0af503860009663014a027c11880e10af203cc09a85c119fa1b0402a81450d9a069c03783212b620a5409c8ac886430004b2186cb09fa209a09ac0e1013e04d402a8479082509463938725178649bc79e4215ac860a541d28324826b03cc96d85792cc61b340d3803b042a0a0409a93d0842b2d9c23b8a6281e711e420740e1813e598c0529909042a03ccb1b94150502051407081a70d9a00ec037826f06422b1c5b18c2916b5038604f93cb2a1e06941cf839d007601bc1378ae3181e038460b40f3800e000410a8443081603cc4bf84f50612334445c80b50acd03ce12883eb0692085422199092cc6029407983288693491c35f8659072a1a1a079d66304a22d548f783eb01e6027c10a813506925bb41c68aa705290d260039663013e642410a8135096a3adc12883eb01e64b6c05282592d62646212ccc1918421efc60f425181e6598cc8482150886124c05282510652598c052803b206e15dc1f1825884a302941288328868f029cad2886086530c8c01d42518072027c12881912b4a1fcc92c83290aee0f8cbe185e517523e948844329807213a451b851b0f864f0c01d4251813e25ec128425984de30da128d8c30fe21f9401d93cf232d03ce00080072cc6027cc8482150886102c09a84b5095a4b6c21b8231014a09841408a8904b205cc0798fa704a23adc14182fb066e3d3c377976b2f3e016c1a392d904ce0ca21a3c05b04520ca6016832320a509660009663321218a49868a891cf60a0410a8443046209647a786ef02c65dac12998ef08ea11ec19480b90d621a52194c001318a02ea191d1a128fa410209ac1450d9a069c09a806e864300ec140847b14c508560039909013e598c9e88413081e11fc140805525b602444bf81b70d9a085218dcff121ba004c86a40bd831202f2176c49f120a572a167d94726ed0ace00080b931e1099e53a82670f7e1ee43e28d7284cf099c3de87c31ba5099e6b787b51ae10816aa98204838307046d58cc501022c120e0ccbf01022b320b3c08102cd06ee6608c9b198e331465e8cbf0a82450a0b3cafd15fe2c1c5798b0515f61504c71411f96ae2dec0408ac881db001c3ad816730061bba05ec18d2091026eaa9945e80db019c1ed807f0bf209bc03682812922379c0a2809b0d7a11ec591409bad2a21fc3f887e51c5501b603f83db186a110c0a28ae50d7a04e443f90be80cf0f6c1378067277e5a52033c43f086e09bc2fc807f07b60d6c80f949105020a4c609404f8326142413785f900fe0f6c1ad804f086e1844a488413050201540d58b5e809f00040c9850907b60d6c9c8804f175a355c0d581a90ae6116481c404f88f634f4021c577208100ee81d8001009e00ec89a8043036e01b48de97ad220e05dc05387f50136019c8e2409b8002001c01d91350086013c0db806d237a5eb48838177014e1fd441c8f0d1e120acc470915b2e16471a036c04f007644d402181b71e1a3c2403691c5063e441c0bb80a70fe64d4c04d406d809e00ec89a8043036e028c3fa8067ae5616449b28ab4809f000401d90c9009e0a5405e828100da05140338ae2809f001c01d9135036e062402791072a0246f447080ec809f000401d9135036e244c076403b800e06dc7868f090076013c8e294d7063e45e4883965f0fea1fb441c920700a2456cbb9978f237a23848e34051800e0a4448a404f809e00ec02981bb0fea1fb408f9207238e) (ReplayFast.packedGroup 6 0x1c11244458cce0002220c72b00010eee1dd800088732ac40004433800e4f4a118c231000110c6003892a885f001c75c442d800e24a2215c007123d10864928000882f001c48b4415800e1442209c00711f1103e2ca8000881b001cca1440b800e2e22090c00702410ff6413800087e3001c21543ef800e64f21e5d92b00010f0eada80008767625c00043ad800e23921ccd8ab00010e1eb6e80008707001c470437db0c200021bcd6cb00010dbebd6800086c75acc00042ab855600021afd51900010d3eb2e800086573a440004329a7ce000217acec500010b66752800085ab001c46142d3a3f20002167d70f00010b3600388be855b53640004285ad6a0002078c00701e10856b4f80008403001c45c41e5800e1d3a0e4c0071119071e99f80008387001ca4241c1800e208a05dc0bb000102de05b800080eb01d4000407380e600020dfc00708d106ee156800082fb001c40a406b80d6000201ac0070069059e0e1800082c707240004159837e000209ac1c7000102d605a8000817302e4000407780ee0002071c031001a16e401480a50b22038c132903d287e4102071c5c1200d00c62e08031200e00c40719901206d038e0188029014a099400685910d7a038c08ed09f2081038e01e883f108220949614031801a16e40498031320246da018c093001a16e42e09137005200342dc8031014a00e42c8826523f902f63fa97070fe102be0c497a08137253cab29130812700a4052933d0fea2684006406384de414a01bc60f1525006e00084432cba00e4006859101461fd498b930f053619ac8fc864707d2058a006c001001a00ec0499663014a006c714903f1c4a00dc9b281450d7a3f94a9f902d2d2222944f6828125b6183201bc093003640fc01b800d0076598c05280630d7a3f94057953f11e9018e049903f001a00ecb3180a500aa104c22182cc803700dc006803b0126598c052809b0036018c05e8413081e015485f806f05aa047205ed663014a024c006803b006e026c21b844316d9018e00d9663014a024c006803b006e026c01c80d7027202bc21b84430116018c8cb40afacc60514006803b01264f442078281321a2bac573860d0bfa62f4576811d0bdd006eb3180a50126003401d8037013602bc0009365001a024c85f806f003502be000966326ca051401b800d0076024c0528189027202bc14093d12c6e229423d9157050a04d2057c0072cc64d940a2800d0076024c5758aef158e11ec2078ae70a4e18342fe8469319a6354576409b8072018421e93eb09061f8c3f795a523724d948668189005900de006837880370474b4882012d0a554c8fc400d800e0004b31844d0b82059c67e8017013602ec02a8145006e006c2078093001a2cb405784a9095e038c0ac87610e9e14c4292852b08d256f423f86470f1602443bf8589052a190405e8bd302cb2bdc56481e515f905660038001089a103c67e8017013602ec00696630b82006c01b805501262cb405780e3095e12a40b380a502ca0564076c2d301d9059e189821482cb113420780af095e12a42e09663052a0a4cade86c31d0614b416c89f1295d03b600380010eb625cc07683cb06a60ca423e97bc82b305641f592c11c1609a20acccef02f9038e0038145014a1c8ca5f93a3067e0cec18082fb05fa09a4a2f8faf2b320a540718e0b2b46246c29681bb193e059c8b086991c21038e7d795990c8e05141a9832b2e321d8405e8af715f62c1c57e87bd01c502f60528031264e1af2057c093001a33f402a844d081e15ecade80af017903ce0ac80f316921f0c59340f38f6a1ef459240bd8002001c226800d0af6103cade827f01262cb467e8017013602ecb318055028a029405e80f3034e05944ae40bd8af60d3c05e995302272cdc52c8edc817b02f486740f3800e1134207800d0af656f413f847f01262cb4b318cfd00aa051424980a514f2470c9308ad3041246ec91190ce801b000467e8017013602ec0d68055089a103c04981c730e2072408983ef321a069c36687ab00de0704006847d032a0ca42fb830705fe4e8c092400d800e1054c8695bd08fe024413f8a790e1662f4079800c84ff001c4b141c1a21a46ec1b790408227000467e8017013602ec0e3966300aa0514226840f0b82024c05282af0af264c4481856325d22f14ade80910bc2187c30d8b09052a05cc298817d04ce09641eb81c08137000400380930172026c08996d9036263d2089c007089a026c207811304fe0b3c23e851f30060ca2167c001022602e4b31844d081e2a7404985c1014a56f414d82950fb244ccc4d91c084ff1134207809323da0ca404886c308fa09fc17f824f2746190213fc001000e113404d840f095e12a405c8cfd00aa006c2e080932cc6085437789230eb61d3c638829507020bd41584215860609f449641138126554c100409b822615ec0898cfd00aa113420785c10126598cade847f013602be385821481370004c86809b015e47b416786408227000467e8055089a103c20a990d07de02e414d85c10126598c0528113034e1b34c7a835f08fe15a42b5809104fe62f453c913b314241021afc001321a11f419491ed2cba62f41678644865318fc31d833f274509fe24394190d9508ee6408c730d2630ba10ac0071c3504b60039719025903ce24393e50975038e2a091c281c3))))) (q (q (q (ReplayFast.packedGroup 6 0x24e2319495295d0226b89816e80f7481c380846b1bc20dc4211857f0e9217fa036c70100c211ac2128423101e15f427685fe80bb111c14240578d7e570202ac1ab0352014c4d1403d86be15aa018c69914b5006e2c28b9a801b00a405284ff001a006c8168093200e53543f488430062646408e400d80ba024c00d8029014a015435e800d0062024c1958443069e0e642c1805d31d20154044806d09fe00f4a0781d0807b006c01480a50126017402a8fe5200e00f481c806d08860d3cc74832b00626464140800d0b22015c81b8209257a23ec574903f1ff211f403d40898e2a50dc262954680ab110c1a793070732003402a83f1044a6562036c443069e00a40a292753209017600d800d00ba01b41958443069e1344712840a80db017427f8029014a024c00d800d200e3894714902d30b610bc81f405d89fe00c401480a501266464140801b0162017423c847b017a383c06b80290062006c05480a50126646414084ff08f211ec05e808b0fd2210c3f192b5001a1644803902d207a0184044867104da01b205ed007205a53543f48c5d10865db202ec0290062006c05880a909fe02940499919050200342c880bd173e310c0638055262a104424994370b0e03c457381e3207a40dc02e832281e304848f780f1016a222a063c0a5028a1af457340bd805200c400d80a9014a024cc8c8281001a160c94b9437324e104457380550d7902c60188029014a024cc8c8281003600342218399018e160ca9494372a1e641436681a7028a1af456340a9814a40ec21e902c813728f48204093803627cc27f800d0b8e006c81e8029014a09bc2c882c51d3220fa036c00d07fe102423c847b18a63174b3992c50485006e0188029014a0ddc00d4057801a170c2d893e5098a10c410e8532803700c401d8093006200a4006809b0036015c2048715095201b401480a5006200342c88f0f1e22432c5d591370882131c058406d828a02940fd85b100da04e4c488e6b05a901b62d885c70b222b9c21e806d017a0ecc3ae8eed05a901b627a840d0151015e014809b01260294006859100ae171c03687872dfa543c11080bd92ca02f485391332a02438205ec039017908866dd896518de1fd4414980480db00a400681fb028a02941f5822100da3852110c93d15490876014800d03f611f457740578136006c01480a5004e05140498031001a164410e80570b9216d4208843701161f8c3f78a81151208849ea89e927ca11e429a42218052029401c8173014d087605291371756432a0e8c0310052029400681d11796135c26c807708860e6409780bb2cfe37ea0e8c031001a015cb3e841108b60874c60847b03a1026e0498029014a4c54c8384b1086e026c9e5846102e60cca04dc093262a10dc01480a50072026c09992850115026e04d809309624c540068e2d044216c42e1822306a24f94a4a82d486a31c8c39286a708f211ec5338f1c84474c543c38479102d08860498031005208841a893148443024c98a84370962641c02a8029014a088411191e92e620ccc0bb818f28fa43aa199c02d00c222d48aa4223801a171c02a80310052649c934848306060bec199846f268108860068093262a10dc25880550052087411182212fb259941b981a32cae4d7cc228c1317d211ec0ef82368137024c258990700aa003404d838708b661341119664870f0fbc049409b801a641c1c381bf0b0a026c2588031179654a4a8784d6870f13d44d8409b89624c54006843108f214ca049c00d0126171c285832b08860e641a7809b00aa64141c384ad081613645dc83f08137024c288800d0b8e00a40528591013514462888029014a00e4ad287f326a60644285800d0126171c28a8dbb316244ea28ac00d0b8e3ab419585b100520294c828fdb092612ec10f91328a2300342c88a468a1700c401d800d0126171c01480a50072142c9cf87e30fde56948988029014a00e4285939f0fc6209400685913009142e8cb8029014a00e4ad287f51086427c19142f9948e44d2049c511012600a4052800d0b22009cab284ff0a16110c1a78f0f226e015c17c4511806200ec02a809300520294006850b00ee0cac2219585320a0e1c2499419236e087c8df8231010e472a285c039236e467458e95a489ff00c401d401b89fe00a4052947d003642fa27fc029014a4cf43f888090fca00e4018800d0b22062409c8bab0116020c21b800900c2039c249841100ae44d400d912881c74cf43e6909e817b02f46374031805202940718039006256943fa8829001a164476080e3006200342dc85c1226e5f0c89d407d80de431a003c00700f913e60038a7a89e7001c3ad44f1800e279a000cb9d000113bebb7800089d7001c4ee44db8bda000226ac973000113360038a208993240c000422d800e08b2263c8a50001131600389188977001c4ba44b7948a000225ac00715e1116622c8000838b001c0e241b1800e06c2147c007051d060e0c18000895f618c00044a1800e3ada12ac2550001127e00389d08913001c8074485800e1d8a241c0070b9d11dec38800088df001c4dd446d9bda0002234c0071c09119eb90800088cb001c596445b800e28b222bc0070e5d115654f800088a75cb4000444f935a00021e7c3cf0001113650e8000850f0a1c000444b92260002224c00712710836003820c844b) (q (ReplayFast.packedGroup 6 0x33da021c049206e405c0c98207001a407c1fe84e1009e17e4014805d0b7600fc816894b08761d8458d8499092a010c006901f009240dc7138e233236146432b88a11156488440d9039013e3fe2027c049002a40da024c049009e40f42258383011a3fe481c90172e7615d4820404f8092003480f813100ca03f492490070cca013c14b8049001a407c032813101fa4924803804f202e0f6c095803b0d82050c4ac8ff912b632a20a1c065202e0f6c35e89e507d62bda095c26f249a585416240fd886e10fc9be803a811b0194027900704ca0124098800d203e38947148287089665843c3838300763fe430490390b3603f429d836903463f92027c0491c4a38a4027903d0d7e1e1c54b83fc809f0124103835b001a407c032803f02623894714969b0c9a00ec9be805d24a210dc8168061009e04ac7f286bd13ca53343f187e1011a21bc202859103e606847fc8de1048e40e4474950f073e2abc581412b83463d5429d404f801a407c032803f026238947148493080621dc3f585a50d7a068c22b4049801a407c03280490076013c0a1800d203e019401f903f009200ecbd2902d025604c47128e2901fa1e1c12182910a664f942e297288287019470e903e809340fc82083e302560194151989b200e025c81e9757107e20f495a8889250609dc3b090390092068c731412ba082062c81f9017079a11940d884f5055e158cc7a82d3025605c40a1418b87d640fc80b83db02620a8481c83bb0287524c7fc4131a0820f8c2bc800d203e0194098820d09d613e41e382d3205a10ec9c8413188f211f4032813120820f8c2bc800d203e38947148143207a5a6c01d805d205a10ec661939104965bb4530833b32ba05d647b8a3282870ff41438e3b0a4200ec21f8a60826315e481c9041207e11943cb813100ca11f435e89e5168504c68208579207240fc3cb846507c6003480f8e2500ca11f423c8b7d14ba0fac5aa843f0876068c01d902d17c204c41cc834f1b42178426c840102861b5c2458dc30ba610c41b84131a08215e481c903f0f2e11941f1851f037e191c2968493001a407c07e903d0fba401c23e847902622df45f08399069e0fac2c481428263019423e86bd13ca24d207ece251c5203f4225831f1fca062c10280bf3082517c23c834e81fb38947148ff901fa147c2bc81bf07fa410481c89c1207e12347f240fd9dee019401d84931c4a38a409884ab0966270416a81bf0992149c2928175042a119c1a780fd28be5a145aa801882eb06fc77b8065007609bc006901f087e3894714847b152e1a1c80385911d1104c6006901f087e3fe47f281750261062e225903f001a407c80b83db03160a0c2bc852d207240fc82083eb08ca1f2a141cef700ca262401d404989ea06fc2bc800d203e3f9405f8ff9207a0a0c01d85970092124ca87894100363c9c4f98d5e80930124203887310164bfc03242839fca0e1c2bc84f5001a407c02480bf1ff2389422381c70732019404685e125fe01c497e40bf801a0d8c04f80bf03420d420e3c83f00ba40fc151836a8287014c1738e251c5205cc5e781c70836226c7fc407f80fe050a02cc07f00b10a0603f828284fb01fc13e40a580fe0a02026c04d014901ae03580a4849351fc12440a9832202a21f7c2ab1fcd0c961d1832487671b0c26643878af212d21b9c6851f910dc603b885886db57641b24351801a2fba1a2c49d07f90cce2bc8b08811f12bc04743238912375a145ca79051509ee185827a806f09bc01b42a98676280a153c00d1ed10a16bed8dce84db073c169424782ea4daa102c3090409025604a864a830313a40c042438dba0aa203cc46300f1006e33c801a81d303a496442258a4a0db2111c16326cd028603a927c805300a4050422180ee58a210ec1670f3507ee03b843483a3003476841b7801a3b520dac32b1dd905fe006917c828b405c7fc829726da0d1494d8b76805f142480b83db03523fe424283eb2ec10056006901f0a1200a4052803b016209bc42f80f11fca005401780c1019e3fe40bd8145202e06a41ed8485068a5d844e78b5c828b217c7f2826f007e05142c88981080a40b443a886d10ee210c90387eb2d3213bc9ec41459d4e013eb4d903c802b1424006901f0052029405880f10076217c7f2804f002a05cc0c982472c2d0056284800d203e00a405280b101e200ec42f8fe5009e00fc0bf9459202e24fc81e80152072262481f814507f9005604f903f2f4a00520bfc85f1fca00fc2848ff909d22b04249840327fe57b443688770012481c3f5969903ba4f62027c029014a00ec137800d203e02c401f8133324e49a404587e310de4934202903d0b22259c9c5804e828b15cc01480a50a12003480f80b1007609bc078885f1fca051401f8e251c525564249817f0a0a5ccc80b893f207a5aa41f5804e82ff3fe456081b5026620820a2c50909fa121c247850320722b047fc8573026605ec0da882081e3003480f8029014a401c1329249207a03c4816924513021f8c2c8859b269e489401d8e251c52401cb72903f07fa252c92384e120821d8414985770a32127444840f1801a401c03b80f1054e047681f802931360292078d01f200e397401d40d9804e1af44758c3081930364acd84bc818f014c4de40bd8af6299a058c43f036d02a6ad387f324b21fb4064817f2441) (ReplayFast.packedGroup 6 0xeac02c9821063e0404bbc832483730fac93791610cb617e43328bbd0b7619ec1ed81b9196e32e464c8cbb0de655543a0876e82f3000c1178465082e06fc93786871e3a58b2094c27d06c900b623c83eb001a10dc0168229002a26bc8bf405b9dca26bc71c402d8252000c10b822f03861dec0948003042e08bc2238029086e0c3418784330cf219f431e826102f263d41e9996701760054157805b066605cc016417987d610dc04d916102f2470c26e83db197632cc2a08cb0845f0ff4b0e8286842f1b74374865b0b56084cc4241c387d61dec3d5809b0006085c33e81c2842f3c7421941c3a2c20fac1ed8cb482f309840018015055e0ccc0b9802d00c24682094c7270c4a185c0bc800d000600a422381c3050e47b42fb865d00ea0c4417f830b04ae65241a983e50f56026c00f87810cfa4fd400a917f227651fc8d0401fa2c211e405d846300061a3c52085330a6e27040949261003e0d720bcc5df0cb6132430b86e30f52189437485e10d0e13240df8faf082e0fac26b852914ce470c8b08215031e05e480142158a8602e453f4213aed60a4a108c3011dee1372104d4af01263b1c0d24201824605220fad371037d079e00184210d760c2c2f941d189ea15920a3cb5307f9013613081332ec5000e0f3840f01220134032847f001a074400a8e8b02ee000c17a803b040229444ca8ead00a66242001c091028e013423f8437002a07440f3840f1d1605dca67859109ea50043f18065088e3ba4c33947f27d6000c4668eac83cf01340edc2fb01221b9c36c83050f5a1cec1f68a671e31013603282fb060a02440a383ed0db21cec2bc830905a20b5cca48f1907c6083c297852b009a2c44733414780ca076c0a3856f03a23bf400a821f1a8a3c0c2078e8a828f08240ed814702e610dc00a92e703a1076e17d8065061265240a38173001a62e416882d703b6043c02981e703ea111c0e88ead002a294401d41f583ea0826048847e83eb003403281e705f60c1c0ed830932920b5cc5c82d1021e005c18286ed08f20d3c1cc98e905de154405d81bf0d5a0ac20f3c1db05f60c24ca482d731720b44087805303a23ab477481dfa8fe00520edce6d03a1051e16b82d106120bec00698b9009a019473382fb06120b5c16898b9009a051c0e88e6d002a0624c488ad0809b043408899490099004e21f843b054a468c8d880132355073613d83c508a5071e0f28ada835702c40ccc43d22cd064eacd81be83170e8caea818789e613520c0d3990c6257520b8cd2311d235a20adc12702930d04ca441458d6218ea0a1c14313522b7c0ef8b28828704cc4d481e703b6301a08ec623023904ae68381491a850476129833f050103c661d87c318f102fe5908081186d026e23d847914cd023665d8cb70f7232ca03cc2b10175017e320847b0c790126218867d0471006e27a85792672132400689c11dee12dca879509003619f4c424043899215e40d282a70b7d00be19c9948802b012481b8033207a00dc80b8193002a40fc32498cf2646234481c886505320d0c01781671afd00560249037002a01748168037202e0f6c0c98033207a1934b479039013e06a40a24037809240dc006901f00ca00fc01b9007006640f402f94751fca010c8168061011a1f8c042813328b201e2046c037200e0194006901f009240dc02f94751fca0b9c029803f006640f443784030926283403cc09b1ff1010e01b900700ca003480f8049206e017ca3a8fe505ce014c00a803f006640f402e81c7207e489432482a312a2178c021800b0fd2526202fc049206e00540328033207a003480f843b205a01740e3903f256a5f8c820404b85fe4eea021d22510de4ed201bc065006e00cc81e800d203e167c0258049206e389c7118265133e40b402e903f2a5a084c5fd83df119e235400581f50fca47ec422821704220afc16284df075e212402f4037806640f4006901f00962f6c01d40338066401c021811c8067019401982910092003480f8e251c5200dc21b80b1087616ec3619681246640b403c8783295e13441a74037801a407c01f8033009240dc820803700f202fc7fc83e30aee05ec93d84e92bda3f942498967143609849ca4079a082010c81f8049206e003480f8561207100de021903f001a407c01f8049206e38947148591112a101401b826f10da40b446488870bae07ec261808d2072138c03c408d897629a203cc4710ae2152a021c033009240dc006901f1c4a38a435f83fd0cb2138402190070522251476d8057248e3fe482087610ea208bc11285912d522a6c0c0898b091e40e47f2807700ca231c0888571007e02c40b98e7680870ff4006901f009240dc10381f700ca2adc01d8079205a10ec0784033809200cc1498043207e0ff402b92470ea24ada027c26500c9010e019900703ee405c006901f2dca20dc8fd9239007607340144033a02e012481b800d00863f9425c89eb033206ac1ed803302720192021c049206e0054021903f0546194c80b83db009240dc0c9800d203e0fcc2dd86c3009e40e423884e504122a64c2b815b1ff220743b0883b019e4dbc34395d3035a118cc35404f805240fc1519017009240dc027902d00ee111c77b819501760e6482085e7030e5cd41be8ff8809f40fc1519017001a407c02490370876132c7fc845906fa11e41f583530792))) (q (ReplayFast.packedGroup 6 0x16e00e87870c5a0cec9d18dea80a349bc54686390d320994138404188f2007c232801d308200343c382f5005a49bc43c92db1bd500b65aa838132fa02ea00fc003001a00743c3865907fa015c4a5822f1c76586c76b8a97147e08a42f496ed27ca1c540f9400f800600744e0964680170194005800d001e45fc00e8787150a508c2c889c51296451a007c00b239e000c00e87870cb20ff44a5822f2c362a5c2c8991905f1002e00580650ca60a8c006801d0f0e00b400f800f2386631c37b90bc805b000c006801d2dfa124c016831f219d00b61958ee52412587a00fc003001a007475190a321f6014458b90e6801f019401c86532949002e020818928e2029c3fa87f110721f94404923d0016003c03280d7003a1e1c1ad86650a1204e404180e504d6046c4f28b40803b00740068003003e15e426484f5070612ecc98950f1cc64ce40bc89c1005a069417a847731ea0eea00fc01d003e0334033805b25b61ce43848dea80b7019c032847f086e0fac00f800d003a08a402d826f00c626bc8c9405b80ce11fc00f800d00ca182417a8437003a0fac114805b23864584066893d0006047405d84f9026226ac0fd80e100ca000c0df85330cb627048f3966924c22ae208ec4eb023904c6b4283e90a65047605c824b0239019e06683eb003e0074980810108f2458449e83eb00ca00ec0338d42819b007c001800d003a0c0c17f82fd041a033423c806502622a5c1fe81bf30ee0e640c7833f10f21f5401d418f85fe0fac937818f04c2076a0c7c1eb007504c603283eb148221e49379161014a64644be806700750336181801f0006007423f8065019a03860708e92819b0bfc180800d07fa06fc299987728be033208ecc37188215145f540cd83f6182200fc02d0e46000c1178029003a0facaed94bf003e033452085b70c2a58b439d8399037e0c0417e829309ba0d4c64f9161031e270404940cd805a000c11795db003e52fc49e83eb0e4600a400e85bb2d022a5c343865d0386098413c8275044e086408e93a330020e640b9845b024203340c781a5238649841948b27163e152456e40cd88fe15bc49e83eb00060c7c1ab810f019a0c5c10498c3026108263fa87f310864d4c15d81ed05360f520edc01522fe0adc8d0412182421c320e1c01d0b761a1c32d802d297e1c8c11789b50c7e070c02989c1093e043c0ad834e838727940c792611625063e4f2893d07d62c4c9d4813916fa01f200fc02d297e0fac3918003045e00a400e84790c5a18e46f58687148253c44e08c4727460bf40258353003e2a34079857502fb04e403e41798006003439185792a1e398c4e08c2507860692097c2ff067e214431f4101841e49bc1e983d108ca1e8c169865907fa262c4a540e1952e0a4a00ec1010f02003423f83eb003a0384016809b05ea104c05d87770706297a070c01d0202019423f80030f021c8ca5f89db1a5e188477b821708664f9433e8049002a03841ee890c81c300348aa911928fe452a00ec10108fe000c3c0801d08c60384342812f0e4665c4310821327c904be0708685003a13d48e185290a4a13ec27b846322c2040403283eb08fe000c0068781005a0bd4304832b27ca084c2f584290bd21d5c09780a5050205f418082fd067a0b9406a412f842a063c00a40e1803a14a427d84f709ea118c8b0810100ca0fac23f8003001a1dec344812f005a038417a8609017613541958269190e5aa4943412f8c5a65c200ec3eb0202000c3c081bf086219f4097853102f20074391923b13b608441044179825e05cc08081bf07fa11fc21b806500061e041579339002a130ca5798c309a21fb491591cf1bca4682097c1bf0cfa196c21883fd07d6000c097801d06660aba097c1bf0cfa10c41f5810108fe2abc6978178820304042bc852107fa14bc3c081bf08620fac32d867d003a48ec4ed82ff05fa0cfc1a9822b05a611e4ac941018af214841fe852f037e10c41f5867d0096600400e40e180ca007433c84170f02104c00e859114ce00b400a803b001a2a148bf401d8f0200b49238465020200742978a6700ca0384025824b03850386080924708ca00742978a670a6258dc032802d04861a243c080bb03b611fc304832b041210a4097825704da63844f2926101c1095e18582fd0502070e06d93f4803b00b40808243248e1e043bd8065003a070ca7280ba803b012caa99949049608e49fa8ebd05e600740ff82b1021660e418785a68497093c140424380ea01acaea939b06620a020e1c02d248e1a2423281010f0202ec115824322c24564032809b14ce14ac12582f313ca070a125cf0100a609cc233828103d63ffc53f4243990e01941798f0104e661dc140834a84570c0c16f8268820300b408080650373646460e4179a2c256ac344853502f2321c1688a2b05ee0c0c4e04179a2c249dca41895914ae29fa080c0a500c900b6016800d000600a4ade9931045e0fac232817908c6196c080852b086219f42978645177a26941a784d3260e1c345db977903720de43bc810d00b106e61f5827903724f7c643916122b2070e49e8b7d162242c20dcc2f30456042a080c02d2b7a64c41f58179000608bc2328509037201dc1a79307020219ec149817d0c8904060168509001a00a4001822f326256f423283eb02f206e41a7832b0cb61974b40868f06f2) (q (ReplayFast.packedGroup 6 0xc00685370a6a1d846c181572a9e034cc94801507120dfc01c801f02c9001e00e8faf09f600140068065002a001c01385350926006c064402780ca001c4f28005002a58cc3f99353007e00747d784fb001a15bc23e8027087610fc01d80370a72032402e90bf1b1a01060c48ad6806f191c0028761003e4c9c86580af2399009e00e84fb002a587c24985390ec215bc032800713ca00fc7d786471656007e0328005264e009a003c005002a58cc3f887e5003a003403289591e024d1c003847d08f2007cb99964b006e02543c2813304024f64be3803a803f124c00f961e806f3c04af3964a803f019421f803b087606d423c80b5092612cc255852b043616440764007803a4d1c1b78959000a0054b1987f110e21fd49878065007e638400384932d0a5164b0f942d086e03f41a7919f225254c48ce4007b1c24d1c05a8faf09f6000c032801f000e163422b401d802a00740068037145e019401c98c30fe22024020801d001a010c02d95012169016e00690f2808700348bb4041801a01949e5849307ee01ba01bc01d002a00dc27a857906a24f2c15382312b5a07440b1849303920b1cb0f4037800a58cc3fa883911ba210c987801d00ca14244b2803700fa46fcc33969b015a466401d805d238100de00296330fe221c43f6922b00ca00fc1f985090082493401d803700860184c33843b285a117c196864d00d9010e85f950121f900de02e8447006e175c1cc4041a19654048844037806e11c43984037a2165404866401d803a005200fc3150606652200ec005003a0a54029829705ce007cb1987f50fda1fc44388037008200ec2238071179e0d3a020d6330fe21f9403293d9087e04ccb0f84932e6100de42183f3000a007414a8053052e0b9c0328041006e00ec137909f249a4732020c005070e01048e59109308e46fa020c5e32216467c4cb91c0806f494436080370082586c74781b51b123c12020d25100a6381c17380031eaa0104021842d2e625f642d781210479010e00184b30a3e07d2020c00308ae14ea01bc00309ea15e499c841a803f019401c8005003a0a5c14a82e7000600348bd81b721e619340518177092e1fd43f6817f1086007c8b3947d1bc2024401d401f801a019402e803b04de427c8bf401d801a019400e801f0082016c00a98c30fea210c01d826f213e2d5c0528043006e45fa020c015003e019400298c30fe221c43fa801d001a01048b3919d249a5cf401d912905ce014c2f1919f0d822e12020c065001a0104132947f01c645fa020c0650072007c00298c30fe21f949cf803b0fda1fd400e8003001a01048bd81b721e6447432682e700a6178c6f0817f012345dc928841a80830194c6187ed00722524030845f0fe221c491580d70a1210eca1694cf0122124c87093cb00f644ca00fc01d00ca007c01f8041002a05dc87e843b28fe4384048cddf2c65016e00e80710086016a038c4470732178402e800300e2398a02dc447073217842f3805d00ee061c195801d000600340328005005a0de41d083a7020e0b8ca5f81f304fa11f4be4404180ee061c195801f003a0014001800d006e010c020805d088e0d3c1cc802d0bc20e9c3bf848b0325010e03b81870656007400182e71c0e014c1d083a90efe2f3c110802c80830194002814b3232029460d828502ee403201bc32b0006019400284c90af2118422b84930b0a16342c49449073210dc223961f323240340528c1a803f003487981770029007600e8977002900761f5893d16f1006e07e961e801f003c56c81d915f9003e0ea81e317f1002e0919948800b002c00786c300ca0034028801b000a00ea00dc00b0d7e0194361800f002a00ec8cf8d1f02fd003e005847b069e0e6400586c3001e003435f8091003a132427a84bb0036026433b867531be61dc45d804305a60c2c0a0812c803b0d3c1cc800b0d86003c19586bf003a0b4c1f49685096d0076aeb95532935003e23e800b801600dc00e400b80160194006801d0f0e007cc98804100b61194937800f069e025c02892552602012c0954097814e003c1a7801d0f0e0104c98805b08ca49bc39194bf00ca000c0068097019a65249d1873b00ce592cb2386d7061609cc06a805904a903361a7872308fe000c00e878705fa1cd402580cd0176008cbfe84f1074a14b42918491295e06fa066c2fd326200743c381cf2e323ebc33d812e80cf019c39d40a7801e0d3c00e8787008264c402d846524de0194180831126021cec04b806784fa0db2007d9310082016c00784dd2a5e01ccaa980ba801f019400e8787008264c402d846524de056c39494bf001a0e6403380970bc227fc1bc800f00b1019ecb898d52601016e001801d0f0e08bc71d8100808364c4001801d16aa010402d83fd045e0c8c27b806389b20d3a02dc0412e9a05045aa993100ca00743c3846514c2016c03b834f005a517cb7e405b801a00740288097055204a2028c03b087e0662020c14116aa64c400e87870d0e1a3c4a584630cb65bb4cae9879069e17dc5de88b70075007e005800d003a1e1c23c801f0706543cc6382af184a0b740318228803f10dc00e878708f226bcc20800b00ca003400f84650082025c0288b5523d600b402d80630b6e2e84031800d003a1e1c33d838d2dda06fc29d847514ed018e00e87870d0e1a3c23196ed0a6d) (ReplayFast.packedGroup 6 0xbf4186806700ca4c040a486c101920082033c01300ca0cec5a580ad258223dc1e083cb1356008c00b802500d2118c12e806680d3114c19d8723057a1b0464a86d503cd019e00280ad07820cec5aa83eb297e00bc9d19815021e0a540d383a880b7196402e9970807f00148d29185208a0184c33803f2c3e58cca3f82b729661fb43f882630e0248ac3f285db084a0214213846b2b65004e002806900b611f423c801305fa0c2c18680650af60524980816300ce0b4c47b83e301a501a6002801305fa016c9d1847d08f20c2c186806500fe15eca5f81490e764c04384836d29e259540348187034e034c1d2893c80ff0bf41c083c50176005c012981480b7004c17e807f07020f1405d8017004a6054009830b00fe0e041e383c505a602ec00b802300ca0f5c17e830d00061c8c02d847f086e4e8c01794bf0e76043c36b934d007a0244595806527522e0c35e405b86160e041e383c505a602ec066806507ae003423d8acb012e1b0c14a805b01da337460c8cbf1912335c13280d90d261d9c8a240ed88f601941eb800d0f6a03e406fc57701b1016e14a847b00ca00346798cdb1842324c6628ce719c6099434980d900b65f0c8a240cd80ca003464a88e30bea25ac38494f1323203b423d80df019a31546358c73047631342fe84012321037e62d8c6318a231646218c270bfa100406f40cd800a3254384896b0f6a03e462b8c75019a31b2076cc7b18f21ed462e407f80260bf4032807f004211941e983d1059e4e8c1698023002e001417e830d297e052439d810f0dae4d3400a83c31d86069c53f407f87c6004c23d82fd01c2025c03f80650732003406c830d00ca15dc0a480be81b3001414e80d908762e0c817407f80ca0bf41868007079a0f4c1f181431a8e34f46a08d3f1a56056c623807f0aee15f437d82cb0e8a34ec69c80d70bfd033628684010bfa460a04bc2fd0616186c55185f080270f8c05680cd015e0084032803108f6001c04080f306820384623807102b60994131826f0026356c6a98d6108021c04072861b012e359a072c005001a15dc8c140e18c4e1c2439c4013800a033405780ad00ca00c4010847b000e02040798c4700e2056c1a7826f001a004c6ae850d053a0364273843b0c4e468a06cc00517064082009c0cd015e02b4032803108f6001c04080f3188e01c437e815b0682000c39187b50e82354424080130a7a0eec01e82b309e20c447088cf900fe130406b80d91aaa1004252888f12160a8c3cf40d98d02189c3624013800a1ed40798c4700e211ec032815b069e001c00680d9002610043138d5481b30014032800d01b21e5c14e938320510366002902327064602003c0d91a8e001c6a440d981b235ec3de8d9681b31edc12f40d59682363c0408c7881a711f403280c7818e4e42066c47d08f202b4066873b26021c2431f9329015a019400187230842080406440cd80960d04064c47d08f2019409583e3018f2c8c0408c3a815f08340d887aa815b0cec1f640a78d7e196422486b30b06491a04cca9514f9025e20e8c64812b00147504091800a654a03dc0050da21b6c3c4407180e201ec6ce87b71b3501ee3de87c31b4501c66a78d4d0f6a352a02dc0050aee0ee2023c00502e60d52021c577027d00860108a8d0f861ef46e8404198f631743de841e80432a346b687b51ad5001e3da8d3c800b0194001800702e6010401f805b000a068c0d080152bc21fc43f2880900423c74867910d006e4bfca80805d088e124c8e182af004e543c268877e80430104032800702e6001400a95e10fe64d4c3f888090fca1fd442181a103460d6c1f180e304ca09ac1318021027205f45b7909c804300fc2d281e908da43f40d781b31dd63b9c85f824710a64bfc3829502800b24f40328041007e001c0b980050a120054af087f50fda1fc43f9884324561f9443893530086473478b8071027249840cf910d012246849048061285e50b4a67807b2276124c2c891c30042543c2bc81c5008d0246021800700ca05cc020893d002a57843fa88430fe21f943f9935300e249840cf910d22c21fb49038839007e01dc0c140718b4a11b48d04043808201940038173002a57843f993530fe21f9449e805b000a01c42d281f103d215d40d68043237e4674b6c805d05a606c4c7a4043808201940038173002a57843f99353127a01c40f885750fe21f942d287f5108600fc236915500864662038c005002a0fac49e806501c6020414b8cb508f632ba02dc03b00b624f403293c30029016e0328041000e05cc0068005034600ec21f80d9132a0052020c00d203e0034002917b00ca00e4003800d267a1fb43f89207101201040d181a121e642d49a592ff22ee124c08184c8808300348a580070082067c879917f00ca4cf43f9935300720034be0917700871da432384c88083003485a8007034a3ebc323800d22960d9c8bf4037a4c216948d040278bc20e6200fc649264d00760bb97ff2f81006e011801700e66224ca4810a800f0034032801d1f5e191c003801b12b23c049a38343016a005401c801f1dca031c0518863224d007e00a8959001a019400f813328b2447413280e2803f019400a8039268e06b41b7800d22ee07bc95380a280370054032800d000e30c400d847d00ca2794003800d008242d200dc06513ca00747d7864709f6)))) (q (q (ReplayFast.packedGroup 6 0x136c09580bb00a201d41b286ab0c85004e133847d24dd003e01f8013001e00bc23c856909fa118c2b5804316aa65ac9a686b3019900be007804300ca2d540038a61005e01a4287400f808600fc0098007001e0f1c0a080af08fe01c41d681eb0d56025e321803a801f00fc1f583c70026003c05d802308aa005c23c843724622d540a09797008600340328007012e11d408781730726124c9cc8c1d04ca0054973911c812f001436681a701dd003e009803f078e02bc03881b108f210dc9188043001a01945aa83e7109a001c35886af082a023cbc583ef0766164414a8c1d001e099400a94cf2239023e006860900c901c603b846905a501b623c8557069d010e009806508f611f401f8b550282001c0368099005e02b4021807080db11f400383c72f2e03ec0d898f7015e02ec36093993232096201fc065000e01b43d780c7007d010e04080c8807f023c03687af00ca001c021801300da0fac01f83810176009401187af000e0a4474993992d6e08cc1c780470515023e009803f00da1ebc0a080070d860e04169836508f2025a036c03f00ca0f9c426800707fa015c35f8c911dae5bb41458015032201b4002894b0b061afc1fe800d00ba16dc30b971314c21e7421d85bc80db00fc1fe8c91000e015c1f582910d7e0194021d9190a1d00fe00a800500860fac00980a107ae0194348800d00da4614b1987f5108600fc8d2938d05a500fe0029185083251f421d803e80db00148d983d72786001401c800d003a4cf43fa884326860a6c3f8887110724c3c07182650fda193414692010b22023c0369174811f001405d8025002e008c16991a3225643fc3609751011d01b61f9922b007210ecc33806d2859010e1eb8065000e010c00a803901461fcc9a987f5108600342bb97c300fe4e0c0c8918d027a045c06a80d323590356be185770072028c3f888710fca1fb4915843b00c251f4124942d112e1f9a021c015002602841eb80652b4e1fcc9a987f5108615c49c18133043e124c0c8804300720074be1800d07d6034c06e80e101aa5ccc0ce86c11b160612070ce751ce642ec05490c081bb440474d8e9721f202a6ad387f110e2087c01c849528fe02a411a40d587d660440fc817481a701dc22640cd87020b4a050c7af00ca001c05080c788fa11ec0638098819303245a487bf168d03263da87b91689031e5aa802f012202b64dc80810225028600287af000e15ec04bc091150d01a6040845080270194009847d000e004c03380690a1d0216002905123a601fe0c8802a80d3004c033800700d2020423c8a6080d3019c960833908a1019e2ad84f880274b0419c8007002609bc033808100d201fc1eb80850f7e33a40f18506810b4b041978dcd07d60d6c1eb8d2902a6285a03fc3c508f601c40a7842a80e301c43da87bf1b2901c66c987b91b2d01a6960833900ce02040348d7b08f636c2034d2c10672019c04087e725820ce403380810f6601a44698a8680d31c6c960832f0672019c18c83c501720fac1ad814f0856349c68882c9048a3364b76837b01de34d406e820d076a41b42b1884712da3692033c067166a2ccc3d98afd166e03ec598406780ce2d143dc8b41169203ec58240678f6a1efc59f8b4701f62c0a009c0070132004c0338005078a001c04c814f25820ce419783e7109a003423d81bf015e197c32c82592dda0a54077820d03622d3c10e86cd021a585c553828924d9019e0038c4b0c0a310a009c3c516aa0034009816709f1004e0028437035a073c2b1834f002a25ec01580128063001400a9175056e465a010c33b2581004ebf79174800f01940098067000e0084018870900d255b403840698062004c0338007004221e4316847e8063004c0038069059a019c0098007004201a403f803107fa021467d82451aae35ac032826b1abe1bec65a8297052a000c39189fb012e0aac050809104461112050c00506b6081c17083411a462c8c77d8eff05b604dc14f9212812f0ddc032408580620b3415c8d110f86347203fc02100ca11e40df86ab0c7e345c038c3e3018d01a6002800708c601a41d6857a80d3004c4a58067000e00843488031297e01a46b58cb51a46357c14a82970dfe082c18e94f106b6002c16d86b1108e05446b2406992961a4403487c319b236a469382950416320ca7888470016230435888e71b5901a6002894b19d64edc14a835b1b821e5469494f10bba002c3588dc8806303c462e402188fa1afc35486a508f61b043508399037e238c00580b5004200c407094f1052a2ec2018c34107c630dc5f581dd15c9008605a806511c611ec23e991929e203841a0814300ca0034028400b889e053c05d400780ce004c032800b08fa11ec3608031000e09bc04080f30682056c62380e1069e01c4002800d00ca0a941f180210aee5fdc0724021800a35549c198e480170014005806700261a4403286b700421acc05b80b9037601a40ad89e5029215ec15681150a7a13c41f18c3b1ad635b46968c0504d6098c38e8741077e0edc3cf4069804211e403f80648017019c009806508c601a4360802108f201fc002834102b6002c2b6857a80d3019c0328069004211e468b807f81a603543db8d9110fa2d0a034c06500d2019c00980030e4611f4351847b0d3e00c40038081323203cc05083412e7e1082034c0130376) (q (ReplayFast.packedGroup 6 0x11e423d809107c6355c1ca823680830104003405f800a01a4003805f0d8a018c23c84a10e0e026c1ca8ba080c7001402f86c5012a003400398f3201200cc00d80632c1601b4559834e80db0014362800d000e63cc3b0991918ce31240cb81d30231018e00281c7000d017e0028095001a001cc79806900661284383805f00c6026c22381410bed018e002803300d2006c006800731e6007c03184a10e0e017c04a83e300da17dc056831102822aacca480be80db00141f1800d000e63cc2508707003e402403b834f019202448f280bf1555018e002800d000e63cc250870700be0254804830105fe018c2fb402b800a069c3668bc8803f001400384790141006e00280690066001c0068079003600acc79806d012e111c00f80a188fa071c322401f800a001c01580690ec20eec04e80a1002a46dc01c801e813b15dc0038761002a5f0c5da84e92211025e002809505fe001c2fb81c700bd01b6002802b012a003400398f3006601a403c801b05fe1b142f88251000d00ae019806900f2006c00180070efa1e0c015843109fa1bbc2c1806d00ee02740fd406d800e00ac342803300d201e43be80030cf210c427e8ea90f061bbc2c38879015d00ae003878300561cdc019806900f2006c015833b066a001c3c1877d0d86012c042809708f218841dd806d1c2202b6002800d0aee465c8ba81df226101b6002877d000600341cf806d14fe0584ca797d90d99025e00286c306820cec19a82ff001a14f4003863f025e17dc919994f07c60e7c0868b1100f902160018447015a3bda015c03300d201e400d82ff0056021402f86c3246619142238850810b00ac0038783006601a403c801b05fe000c0428077012e19d423d81bf069e02762af804b0175025e34494ad30ee13440fd4085b23200ac0198c1d000a00cc034807900360bfc2fa99190056001c3c1877d000611f433a847b0776105462286ef226a4a740578025009602ec46281ad072e0e440428b6903ae1a4c5ac4079800a003400387270da21b74391884d00f6026ca6085d1323231145878f2308fa264200dc0072476006c14a802b800e172c34186850199006e002800d00d200cc003801b004a00acc7980792a66017c06480d2812b001422e800680f348ec003402b800e48ec00d80070efa1e0c012800300d200cc01594af0dde22142c38203295a0d7cc8c847d017623dc462402b80d200cc0038415012e19d433c80cc8037006c039830d062204d403c401b800a000c00680690066001c063900900560e5c1bf8141258223dc10e82d30176652404a934d003600f43668479023d00ae003923b000a003400380c731e601a4019809b01a65f24320800508fa0eec04d8003001a652400a897b013a06b41af85e707c600ac06c8cae813b050c04e80811189034e04d86c50641031e00180690066001c3c180c70cea19e4a578097247603360348033013619141904097800e19d42318141258215a421c8479247621440f58096818f001c3c1877d000610540df88850dde4b340578077018e032696088f70175031e00392cd00d200cc04d834f0aa20316c8c88c4815f0014003877d00d200ccc8c80af08fa4b2c2c785f502822312057c0050cde001c3448c77157a31ec58787b9072e31745b58b9f253901a60028033000e1c94964874d056a03a41de82cf31ea0c1418580770046005c01280690dd21b543c4865b037e0eb404388851c2229942fa81610cfe3352043c005001a0e6c1cf868314fe1b34112811080d31c9400392c9056a0c143a68069052a01b63c1867d082a1bba034c007056a0c2c96482cf00ee17dc392830505fa1d341de803300ce1e0c37780ff082a10c433a81b92e4e001a033c005001a001cc7984bf07c6304c02f99188067001c01992c9056a0b3c18582fd04fa01aa019c069067e098403280a500ce01b418182fb0136001c3be87830d8611fc05680af010e00ca057d19f002a019415b817e815b0014013834f179a1bba04cc0052c66626c88f406d800a0034130806d0536026405082bf107e1fbc95a80ad230a58cc82240ad9d2a001a050c005001a001c3b091d7227e411c06291868133019404c80a1001a5f0c81490110b3e50fa050c06520aa0f8c63495a6813302641f182c3107e1fbcad3903c8133001c3b083e3058620fc95a975e80db0014003900900ce01a419f809b05fe098403280a500da187c53384a10daa17dc1a782ef05a5022652595cc80db003404d8065073200c400a80070ec202240df84e104b501a603280a500ce001c13e831106260c1c185824d04a6093c034806d000a0224006800704c2019413e82530ec207940df8adb09c2026c1cc801504b600c2044c005051e001a036c0070f061b0c03686792476026c092406d910a06fc37484fd011101a614a867d0d0a1df43c181bf02c25c4c37784fd02dd019e19b814104fa0192003c0070029010e43580ba800f0194003826101c500fe23282cf015d00be18582fd0501004e0d48bac801f0c2c17e827c800f01940078007002600bc01f8c7d0f8a318423e8c78807f1f043e18c5f18ed00be0038c3d187e1efc61d847d186d004e0078007002600bc114800d08f600fc23280af061a0bf41e8816332920b4c1f1814301be02fa01fc22904de1b0401d402f800a019c2bd800d08f211f42ab806d075a) (ReplayFast.packedGroup 6 0xf9c426800706fe0e441cb800f05221df400885c70b7619fcb54801b07fa051c0e68373091e122c50892312c2e04ec1a7401b800a001c33f867907ce21340df841506e6121c2bd8091005a017c5e34011800e00041c8800f052228ecaea80c8800300140078291000e1e0c3be8001128a16ec36192330cb600445578bbd08f2026c074803f004a0604753839d155100461958084800300440078291000e000c00d80010cfe0084391927311c64b341b98a9b2732012c13480ba8043001c33f801700c5000600782910022005c00387830e7a006c231868908fa11ec07a8065001a014400d8463001e0a44344847b08fa001c3c1873d0486004400b832b2d820e641a78ea7091600ac102800109b1006e00782910022005c032800d000e1e0c21881bf0e7a19d432d809b0036479c1cc80511575006e0078291000e08e44b38ebd070a0e740238a34802f019400180070e4a4b2415a803f005e4e6c54d8430802300140078291000e278435f83fd0cb2491c001961d15362844536857b079e33fa007c0070022019400680030036003c00b86bf07fa19643be878313561acc05b802100460e6c1cf80310bbe02944fa4031800a1acca99961d00ca001c3778449090e123c01a8059021a15ec4c98bc880470014010800f0022005c35f86590d66001c3c18003001a491c0538c0b0c2a02f2010c0050022003c00b86bf0cb21acc0038783000600341ca8349014e302c30b815e802f003c008801b000e005c360829500420e5c5c24021800a001c0e38062802f001c00d8065014a64640208017073e27da00bc00700360194052991900822ec2007c0050022006c0068065000e003c358801731e612fc14a83e300420294c8c81850eb2019a010c6b10d52019402e863b2f1611e405684cf1965005e008801b001e1abc3548007015602e4392800307fa13f42a98017110a172c1cf8a9124760d0400c40178022003c354800701560ff42a9847f017201c4047400f800a005c392801b000600340088065000e003c35f83fd0016008c0398075006256fc17e8021073e00cc0d34031800a1afc32c86b50f060ff400680590e4a000c47684fd01fe15742d085830bbe56dc1a480a5010d003e0028017003600340088065000e63cc25f80310d82016c2ea800f2b7e01a45488479075a1aac31d4069800a0e2c16c81a680b7004401886c1000e005c00d806500b60e5c1ca868d13ca14f40be8ac88063006c0328007014a6464018805b00830e5c0c24031800a0194c8c80a5001a001cc79847d052a306460d8577032d005e00280070e9a000c00880650082402404a878913aa1c4c03480310d821a940e080a50016008c00b8111073e019a018c005000e01048048003012a27543a687890e2601a425f801b0022019402d8261014a0174036819d001a019404e803080db001c548810d01ee224c03a80ba80d3001c1cb83c72462043202dca7f073e2f0460e40418036000c006801100ca001c35f83fd0cb21ad400580770046005c039807500821d641cf8fa507f25844036996080830084112988880431c9418b827d078e29fa00dc00d0022001c02d83fd044a0014010801100b60ff4b0e801b000e1a143c1865907120e6c2e58003001a019402f80691356444405c807905d61b341a280a5323262d421f804108f2312203cc00502e6001c513810d1126264c04d86452c164a72034c00507fa05cc003800b01561ac447680ff0d9a5f640b0405f800a05cc0118017016a05a4319405b852a006a010c01b00221afc14a401b8022006c02f806900f2025c01092470cb2016c94c86b2812f001400386bf094101e600280070136018c250847d32c101a6002805f0036000c0068011000e1c943a687890d7e0ff492380690066402c50c80ab0c32185cade806d8ade32d40b58c8e80d3491c1fe86bf000e1d34392806509fa4b4c05281b880bf006c0b98011000e1b4c38887130e0e0e8402f8069013e4a52034c06500c611f436080a50189018e3dd8cec80bf00140b986cd00c6135200dc00502e6001c1c8801b0d9a017c0108711021a0ce406480638046005c088405f800a006c366884d000e0e440b980030022019435f83fd248e19643be82bd24620fb40868337090e4b4c0dc4021800a1284003401b909a001c1bf817300060034008821d0066025400d8707004205b200dc005000e00440068003109a0dfc0b9821d0066006c2504033a48e0d14605900a80370014006800731e60dfc0b9821d0d1a05340a0884d0722000c032835b0de21c4400d832906320cdc19c803319e233946508c2304de60f2019c03300be2be465282ed1995017e28988471092217447895cb15ea3044655826f064d00ce6078c97193a09bc38b95ca8037001c1bf8173043a1a340a6839100220d6c0848023079603249188319003600cc57981d517e100ce0198af903aa2fd2019c513108e2174ae58bf303aa2bd200dcbfd03aa2c1a008c06500da018c003805f0f061df4019806900f200341f18097058a20fc3f780a10022569c04c4011806601a4036801b00f2017c003877d0f06018c1f18097058a20fc3f780a1002248946ba40a1801a0284814843b087e40cc042905081430014b1995a7230d00462ba87970021025e61a8395182901b6002805f3232006c031857b2b79018e003801b086e))) (q (ReplayFast.packedGroup 6 0x5ccc8e18bcf0926004c21b8015094e587c8c44013869e004a003c009127a0b9c0038013802a003e0058001000a46ec00080452b4a1fc48d087e510e2003c032400780ca002449e82e700a6001c00a80130fea00048e685e3239d001e000800d00ba00ec1378a73002e1f8c045904122fe47340f08006802f00043f79041002700140008039068d003e01c82b7046a1694026942c80130054032800b001e00441ec83db07c201f400095f70fe220243f28191008a5abc24d94c70272260c07380eb0012030c381808305b6098c4238f1b10a5004600280012375003e00280010016003c00891d921aa3ca479681890026476c05986490272619c17891a88027001400090d526261fd4987952723aa017403298672351004600083f3325a57dc86d87f50fda5df498790dd002230ac91090d900ba430a008c0010c9a436a007c0010016011449e866502ba003cc9695f70ae6138c4938e7d0fda1fcc174849924b21d84008801321ba1d0c327847311fe0d32008c00100ae252c14885912152013c523400f80020014007800b127a000c86a8f2f03124c4c3fa87ed1052481c9a59113002e138400d91db0d7e220c0089141005207dc91c91d4803700141f980b308e2529a00bc001000a002c86a8189127a0ff48ed80b305464c5c00891d505221b0c5c2400f801e0192009c00107e6507454c90dc801f002c007893c8023000400295e10fe220243f290d500264502007c001000a05ccaf087f110121f94007801121aa004e09c898317561004a8f4011800257843f99259283a433a007c005000205ccaf087f324b2003c1489141283a42a2007c005000205ccaf087f324b2069c0e5800f21aa450409c899523aa1b0cb4087831e5e619c04291a8801f0004002941d2f6e0c6c3b0805680170004006917e800f534401d4001800224f40028015000e00043c7806507d6079495080130016005c3fa8867001e45640cd96b9068601fc3b581ad09c206fc7588360801f002c00b87f324b2005400387612f6d002e002801323660014009800700021e3c0f2878d0e0e4adc1f58aad003a1b0c00d800b2592026c5de400b800a001c000878f03ca4adc00a80650072491c14980a30fe64d4c0028001000e079495094510022081c3c6870707d60194005857503e204cc02a800f172500760028001000e1e3c0f2945125424adc00a80650072002c3b0916303fa15d400e9695221e1fd43f98867115a4d4c1ba87c7037a2c640f8834323a606b48688133144e491c02a82928037001400a8013000e00043c781e50f1a1c1c95b83eb0d86017422392c90c8a2df413088b522c9005eb7480148027005403280131a425b82009c0050026001c000878f03ca1e3438392a107d6002c89a86c30ee6348c6b480d701125a9a009c0050002001c3c781e528a24a841f58011002e1afc4768012802f001400380010f1e07943c686d128a24a8400b81a900aa19bc280820500331c340244017800a0004003878f03ca4a84a2880110f1a1c1c1f58bad0d9e1a0c23e80171791002e00285f9000e00043c78aad00ca09bc1f581e5256e1e3438383e3003211ec04d8d5f187629bc8f392d507f60ff403b800a80330014003800103ca1e3438392b700ca0fac1378019003629c46a1401b800a0004003878f03ca01942fc80a50f1a1c1c1f5800d155a1afc341847d1c82005c1cc81ab01e9006661c8c3d0c0e30d2008c00502e624c425180532739003e1d88bae800300140088001001e081c1ad800700320e6c1cf806500362b6c00f802107c62e4c5d793c311d10086002801f000e000400d87890e1e1c4400c800d073e0044010902107c62eb423d8ba4804315dc1f18b96803f0014003800100361e24388800f0042007c822817b031a4004b998fec803f0014000800f0032001c00d87890e1e1c441cf8761003e32341308241213d007e002801f031a00040078019001a0084003801b15b601941c4839f07360044103835b0ec21b3417583e3043a5a6c9418fe91fd6232c0b899630d823fba00fc0050002003c00c800d0042001c1cd838900361e24388805f0e1e2b6c032839f00221d8481083e32d364a0c82188d5108a427c9a1975704c20a6c823801f136a323405d86c114ce05540234021800a001c000801b0f121c4400780650ec200e47f9800513925cccc0f401b83ca001a00cc0050002001c00c871309410066007801b2baa001c00c802500424b22012c0050002004400381e515b6018c23e83e30119006600280010006003c00d82390022001c03d801903ca09fc56d806308fa0eec015944927be07fc19e803d0047049c3864019800a009400080650006003c00d95d500220254003807b20121d3425f89d5059e1eacaea82cf0472008c016833d003203dc2a982cd017500b622282810d520512012c00500ca000c007801b04720984aea8011000e000403d843708f2079413f8adb013600fc22795bf00460064099833d01160d7c3f4884307c6010a00cd3df004a0e8400c816723e900960028069034e1404166402384725754126824f289211dc03481870741008622795be8037001400080070e1e1282008c00500020254003807b2012003c1c883950006004411695d50472133c05d4011800a000c00383950722000404a807b2012003c9608337045a08e2000c0050002) (q (ReplayFast.packedGroup 4 0x2cb1987f50fe2210c3f28871036a468406d8077000602c401d9475080a5a4ca5b93d9219e1644249913b0266286c505916107d606a488684852ec1000e0028003000e000403b819101b6111c02e80271dee04141a791cf0af627e426884bb00de065437792d305a60a6ca3882bb227609840298e5a801b0014000806107ea00e400895a70fda1fc4915845f0fca21c49e7800b28fe619c2d28249046a50b409981370e4212043808493015201f446d889d113222f42d185810fa60304065814d158244ea004c0012399001e000800d0012001c820917f227658cc3fa87f1107221c4032947f28a6468401d805d2dca473a004c0011e39001e009893d000e002417383d7002e62542798018802f00140008017000e002449e82e700a6000c00681e50036118c00e85910cfe5aa454d80d10af6044423f8173086e2a8200ec29105ce014c11f896727be48cc126833d0502019200dc783052200241738003037e10c4049804900464f7a00bc0050002004c49e8007052200241738053001a0f5c9218019044a005a00cd8950522062c0c383590b7601ac0179398802f10c406d823e802700140038009127a0b9c001800d07ae033c0ce94592e663d04c0c994f0f06089453581bf02b20062003c001000a002449e82e700a600340038363033a) (ReplayFast.packedGroup 3 0x650016001c0018015267a1fd400080052e7a0032002c015000251fc0044001800e005499e87f1001600143f28000800b003c00980030cca0044c2c8005052e006a009c3eb001f0054173800f000f001c40f87ef267a0052003c00700ba004400a933d03221fd44218013002e007c040829b05a606b400e8003267a1fd49878011003200840054007800e0052010d61f0a1a5d7a003c0070075000e0018014800f001c9e14001800200da00fc00708d9007600381ec8037001c65c4005800a1e3a00cc001239d005e00382c08027001c162400d800244ba004c0012275000e00880050002001c00680390012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40641 : (runProg 6 (evenMask 217) (s40641,get4 s40641 0) p40641).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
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
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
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
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6671 := (m.poolC false [45, 63] [58] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h22 h24 h38 h44 h56 h70 h72 h80 h85 h102 h103 h104 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s40641 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3388,(R Z6929 u70 70),(R u1 Z3 1)⟩,⟨(R u65 Z866 65),Z4410,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1726,Z5258,Z1726,Z1726⟩,⟨Z2655,Z6014,Z2655,Z2655⟩⟩,⟨⟨Z161,Z3653,(R (R Z7138 u44 44) u108 108),Z161⟩,⟨(R Z1038 u88 88),Z4650,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u57 Z2067 57),Z5417,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2792,Z6249,Z2792,Z2792⟩⟩,⟨⟨Z502,Z3874,Z7367,Z502⟩,⟨(R u91 Z1381 91),(R (R Z4962 u22 22) u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2317 101),Z5544,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2954 57),(R (R Z6633 u44 44) u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z678,(R Z4194 u22 22),Z7754,Z678⟩,⟨Z1531,(R Z5095 u22 22),Z1531,Z1531⟩,⟨(R u57 Z2497 57),(R Z5775 u56 56),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3201,Z6776,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3472,(R Z6995 u70 70),(R u65 Z24 65)⟩,⟨Z916,Z4472,Z916,Z916⟩,⟨Z1786,(R Z5325 u22 22),Z1786,Z1786⟩,⟨Z2681,(R Z6068 u70 70),Z2681,Z2681⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3742,Z7183,(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u24 (R u21 Z1151 21) 24),Z4686,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R Z2139 u44 44),(R Z5442 u22 22),(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨Z2834,(R Z6290 u128 128),Z2834,Z2834⟩⟩,⟨⟨(R u91 Z541 91),(R Z4062 u22 22),Z7526,(R u91 Z541 91)⟩,⟨(R u27 Z1398 27),Z5005,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2358,Z5599,Z2358,Z2358⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6658,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z707,Z4268,(R (R (R Z7781 u44 44) u108 108) u128 128),Z707⟩,⟨Z1547,Z5135,Z1547,Z1547⟩,⟨Z2562,(R Z5813 u56 56),Z2562,Z2562⟩,⟨Z3251,Z6843,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3547,(R (R (R (R Z7021 u44 44) u70 70) u108 108) u128 128),(R u1 Z40 1)⟩,⟨Z935,Z4536,Z935,Z935⟩,⟨(R (R Z1843 u40 40) u44 44),Z5372,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2697,Z6134,Z2697,Z2697⟩⟩,⟨⟨Z406,Z3784,Z7262,Z406⟩,⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),Z4728,(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56)⟩,⟨(R Z2169 u108 108),(R Z5467 u22 22),(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u104 Z2891 104),Z6510,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z605,Z4124,(R Z7556 u128 128),Z605⟩,⟨(R u91 Z1430 91),(R Z5052 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2388,Z5712,Z2388,Z2388⟩,⟨(R u57 Z3106 57),Z6704,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z764,(R Z4324 u22 22),(R (R Z7825 u44 44) u108 108),Z764⟩,⟨(R u91 Z1580 91),Z5165,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2583,(R Z5858 u56 56),Z2583,Z2583⟩,⟨Z3277,(R Z6873 u128 128),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3593,Z7049,(R u1 Z92 1)⟩,⟨Z989,Z4580,Z989,Z989⟩,⟨(R u101 Z1899 101),Z5401,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2740 101),Z6194,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z475,Z3830,(R (R Z7313 u44 44) u108 108),Z475⟩,⟨Z1344,Z4930,Z1344,Z1344⟩,⟨Z2276,(R Z5496 u22 22),Z2276,Z2276⟩,⟨(R u121 Z2938 121),Z6564,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z645,Z4156,(R (R (R Z7717 u44 44) u108 108) u128 128),Z645⟩,⟨Z1504,Z5078,Z1504,Z1504⟩,⟨Z2424,Z5741,Z2424,Z2424⟩,⟨Z3158,Z6746,Z3158,Z3158⟩⟩,⟨⟨(R u16 Z789 16),(R Z4360 u22 22),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u24 (R u16 Z1623 16) 24),(R Z5189 u56 56),(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨Z2623,Z5965,Z2623,Z2623⟩,⟨Z3351,(R Z6907 u70 70),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3415,(R Z6953 u70 70),(R u1 Z9 1)⟩,⟨Z892,Z4420,Z892,Z892⟩,⟨Z1752,Z5276,Z1752,Z1752⟩,⟨Z2662,Z6019,Z2662,Z2662⟩⟩,⟨⟨Z165,Z3666,(R (R Z7154 u44 44) u108 108),Z165⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R Z4660 u56 56),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u121 Z2100 121),(R Z5424 u22 22),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z2802 u102 102),(R (R Z6265 u44 44) u108 108),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z506,Z3879,(R (R Z7380 u44 44) u108 108),Z506⟩,⟨(R u91 Z1385 91),Z4968,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2329,Z5548,Z2329,Z2329⟩,⟨(R u121 Z2974 121),(R (R Z6638 u44 44) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u16 Z682 16),Z4206,(R Z7758 u128 128),(R u16 Z682 16)⟩,⟨Z1535,(R Z5100 u22 22),Z1535,Z1535⟩,⟨(R u121 Z2525 121),Z5780,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R Z3205 u128 128),(R (R Z6799 u44 44) u108 108),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3495,(R Z6999 u70 70),(R u65 Z28 65)⟩,⟨Z922,Z4496,Z922,Z922⟩,⟨Z1799,Z5335,Z1799,Z1799⟩,⟨Z2685,(R (R (R Z6076 u44 44) u70 70) u108 108),Z2685,Z2685⟩⟩,⟨⟨Z300,Z3747,(R Z7214 u128 128),Z300⟩,⟨(R u21 Z1164 21),(R Z4696 u56 56),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2148,(R (R Z5450 u22 22) u56 56),Z2148,Z2148⟩,⟨Z2841,Z6364,Z2841,Z2841⟩⟩,⟨⟨(R u91 Z550 91),Z4080,(R (R Z7532 u44 44) u108 108),(R u91 Z550 91)⟩,⟨(R u27 Z1402 27),Z5014,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2365,(R Z5648 u56 56),Z2365,Z2365⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6669 u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z4288,(R Z7786 u128 128),(R (R Z721 u70 70) u80 80)⟩,⟨Z1551,Z5141,Z1551,Z1551⟩,⟨Z2567,(R Z5839 u56 56),Z2567,Z2567⟩,⟨(R Z3258 u128 128),(R (R Z6849 u44 44) u108 108),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3564,(R (R Z7026 u70 70) u128 128),(R u1 Z44 1)⟩,⟨(R u27 Z945 27),Z4544,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u104 Z1851 104),(R Z5378 u56 56),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u37 Z2703 37),(R (R Z6144 u44 44) u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u1 Z424 1),Z3799,(R (R Z7274 u44 44) u108 108),(R u1 Z424 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4906 u22 22),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2188,(R Z5474 u22 22),Z2188,Z2188⟩,⟨(R u57 Z2916 57),Z6525,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4131 u22 22),Z7688,(R (R Z616 u80 80) u108 108)⟩,⟨(R u21 Z1467 21),Z5056,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2401,Z5716,Z2401,Z2401⟩,⟨(R u57 Z3123 57),(R Z6721 u70 70),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z770,(R Z4332 u22 22),(R (R (R Z7829 u44 44) u108 108) u128 128),Z770⟩,⟨(R u91 Z1590 91),Z5175,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2587,(R Z5864 u56 56),Z2587,Z2587⟩,⟨(R Z3290 u56 56),(R Z6877 u128 128),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3613,(R (R Z7061 u44 44) u108 108),(R u1 Z103 1)⟩,⟨Z1005,Z4592,Z1005,Z1005⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z5405,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z6207 u44 44) u108 108),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z484,Z3840,Z7343,Z484⟩,⟨Z1351,Z4945,Z1351,Z1351⟩,⟨(R u37 Z2285 37),(R (R Z5503 u22 22) u56 56),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2942 121),(R (R Z6574 u44 44) u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z665,Z4166,Z7735,Z665⟩,⟨Z1512,Z5083,Z1512,Z1512⟩,⟨(R Z2432 u103 103),(R Z5747 u56 56),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3173,Z6754,Z3173,Z3173⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R Z4368 u22 22),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5193 u22 22),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2632,Z5976,Z2632,Z2632⟩,⟨Z3357,(R Z6912 u70 70),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3441,(R Z6957 u70 70),(R u1 Z16 1)⟩,⟨(R Z905 u22 22),Z4436,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R Z1760 u102 102),(R Z5315 u22 22),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2673 u56 56),(R Z6030 u70 70),(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨(R u72 Z173 72),Z3708,Z7163,(R u72 Z173 72)⟩,⟨Z1139,Z4668,Z1139,Z1139⟩,⟨Z2112,(R Z5428 u22 22),Z2112,Z2112⟩,⟨Z2806,Z6269,Z2806,Z2806⟩⟩,⟨⟨Z510,Z3886,Z7385,Z510⟩,⟨(R u91 Z1390 91),Z4980,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2345,(R Z5568 u56 56),Z2345,Z2345⟩,⟨(R u121 Z2978 121),(R (R Z6644 u44 44) u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u16 Z686 16),Z4220,Z7764,(R u16 Z686 16)⟩,⟨Z1539,Z5115,Z1539,Z1539⟩,⟨Z2541,(R Z5785 u56 56),Z2541,Z2541⟩,⟨Z3209,Z6804,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3512,(R Z7005 u70 70),(R u65 Z32 65)⟩,⟨Z926,Z4512,Z926,Z926⟩,⟨(R Z1814 u103 103),Z5339,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2689,(R Z6088 u70 70),Z2689,Z2689⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3754,Z7246,(R (R Z324 u5 5) u8 8)⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z4710 u56 56),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2161,(R Z5456 u22 22),Z2161,Z2161⟩,⟨Z2850,Z6381,Z2850,Z2850⟩⟩,⟨⟨(R u91 Z558 91),Z4098,(R (R Z7546 u44 44) u108 108),(R u91 Z558 91)⟩,⟨(R u91 Z1422 91),(R Z5038 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2374,Z5671,Z2374,Z2374⟩,⟨(R Z3076 u44 44),Z6674,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u16 Z726 16),(R Z4300 u56 56),Z7792,(R u16 Z726 16)⟩,⟨(R u27 Z1559 27),Z5146,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2573,(R Z5848 u56 56),Z2573,Z2573⟩,⟨Z3263,(R (R Z6863 u44 44) u108 108),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3570,(R Z7032 u70 70),(R u65 Z65 65)⟩,⟨(R u91 Z970 91),Z4552,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1860,Z5383,Z1860,Z1860⟩,⟨(R u37 Z2714 37),Z6154,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u65 Z441 65),Z3814,Z7279,(R u65 Z441 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4912,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2207,(R Z5482 u22 22),Z2207,Z2207⟩,⟨(R u121 Z2930 121),(R (R Z6542 u44 44) u108 108),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z628,Z4140,Z7695,Z628⟩,⟨(R Z1494 u85 85),Z5066,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2409,Z5725,Z2409,Z2409⟩,⟨(R u121 Z3137 121),(R Z6726 u70 70),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4344 u22 22),Z7837,(R Z774 u80 80)⟩,⟨(R u91 Z1597 91),(R Z5179 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2591,(R Z5871 u56 56),Z2591,Z2591⟩,⟨Z3320,Z6881,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3635,(R (R Z7088 u44 44) u108 108),(R u65 Z118 65)⟩,⟨Z1013,(R Z4608 u56 56),Z1013,Z1013⟩,⟨(R u37 Z1972 37),Z5409,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),Z6218,(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩⟩,⟨⟨Z489,Z3859,Z7349,Z489⟩,⟨Z1355,Z4949,Z1355,Z1355⟩,⟨(R u37 Z2294 37),(R Z5507 u22 22),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z2946,Z6585,Z2946,Z2946⟩⟩,⟨⟨Z670,(R Z4176 u56 56),Z7739,Z670⟩,⟨(R Z1521 u22 22),Z5087,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2438,Z5751,Z2438,Z2438⟩,⟨Z3180,Z6759,Z3180,Z3180⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4384,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1659,(R Z5209 u22 22),Z1659,Z1659⟩,⟨Z2642,Z5992,Z2642,Z2642⟩,⟨Z3375,(R (R Z6916 u70 70) u128 128),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3447,(R Z6986 u70 70),(R u65 Z20 65)⟩,⟨Z910,Z4460,Z910,Z910⟩,⟨Z1765,(R Z5320 u22 22),Z1765,Z1765⟩,⟨Z2677,(R Z6046 u70 70),Z2677,Z2677⟩⟩,⟨⟨(R u72 Z186 72),Z3718,(R Z7171 u128 128),(R u72 Z186 72)⟩,⟨(R (R Z1147 u70 70) u88 88),(R Z4678 u56 56),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2134,(R Z5432 u22 22),Z2134,Z2134⟩,⟨(R Z2829 u56 56),Z6282,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u27 Z520 27),Z4050,(R (R Z7515 u44 44) u108 108),(R u27 Z520 27)⟩,⟨Z1394,Z4999,Z1394,Z1394⟩,⟨(R Z2353 u38 38),Z5574,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2982 121),(R (R (R Z6650 u44 44) u108 108) u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z690,(R Z4254 u22 22),(R (R Z7777 u44 44) u108 108),Z690⟩,⟨Z1543,Z5126,Z1543,Z1543⟩,⟨Z2554,Z5796,Z2554,Z2554⟩,⟨Z3225,Z6835,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3524,(R (R (R Z7017 u44 44) u70 70) u108 108),(R u1 Z36 1)⟩,⟨Z931,Z4526,Z931,Z931⟩,⟨Z1821,Z5367,Z1821,Z1821⟩,⟨Z2693,(R (R Z6100 u70 70) u128 128),Z2693,Z2693⟩⟩,⟨⟨(R u72 Z334 72),Z3775,Z7253,(R u72 Z334 72)⟩,⟨(R u24 Z1206 24),(R Z4720 u56 56),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2165 u108 108),(R Z5462 u22 22),(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R Z2857 u103 103),(R Z6398 u128 128),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u16 Z576 16),Z4112,(R (R Z7550 u44 44) u108 108),(R u16 Z576 16)⟩,⟨(R u91 Z1426 91),(R Z5043 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2380 u102 102),Z5708,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R Z3100 u128 128),Z6694,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u16 Z733 16),(R Z4314 u22 22),(R (R Z7821 u44 44) u108 108),(R u16 Z733 16)⟩,⟨(R u27 Z1566 27),(R Z5153 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2579,Z5852,Z2579,Z2579⟩,⟨Z3270,(R (R Z6867 u44 44) u108 108),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3577,Z7037,(R Z87 u70 70)⟩,⟨(R u91 Z979 91),Z4568,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1880 37),Z5397,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 Z2729 101),(R Z6166 u128 128),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z462,Z3820,(R Z7289 u128 128),Z462⟩,⟨Z1307,(R Z4922 u22 22),Z1307,Z1307⟩,⟨(R Z2219 u108 108),(R (R Z5490 u22 22) u56 56),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2934 121),Z6550,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4148,(R (R Z7713 u44 44) u108 108),(R Z640 u5 5)⟩,⟨(R Z1499 u85 85),Z5074,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2415,Z5735,Z2415,Z2415⟩,⟨(R u121 Z3144 121),Z6737,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u16 Z781 16),(R Z4352 u22 22),(R Z7841 u128 128),(R u16 Z781 16)⟩,⟨(R u24 (R u16 Z1614 16) 24),(R Z5183 u56 56),(R u24 (R u16 Z1614 16) 24),(R u24 (R u16 Z1614 16) 24)⟩,⟨Z2600,Z5958,Z2600,Z2600⟩,⟨Z3326,(R (R (R Z6894 u44 44) u70 70) u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3642,Z7133,(R u65 Z129 65)⟩,⟨Z1030,Z4628,Z1030,Z1030⟩,⟨(R u104 (R u72 Z2055 72) 104),(R Z5413 u56 56),(R u104 (R u72 Z2055 72) 104),(R u104 (R u72 Z2055 72) 104)⟩,⟨Z2784,Z6228,Z2784,Z2784⟩⟩,⟨⟨Z497,Z3864,Z7359,Z497⟩,⟨(R u27 Z1377 27),(R Z4957 u22 22),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2310 101),Z5535,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2950 57),(R Z6598 u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u16 Z674 16),Z4184,(R (R Z7750 u44 44) u108 108),(R u16 Z674 16)⟩,⟨Z1527,(R Z5091 u22 22),Z1527,Z1527⟩,⟨(R u104 Z2463 104),Z5771,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3184,(R Z6763 u128 128),Z3184,Z3184⟩⟩,⟨⟨(R u1 Z840 1),Z4398,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5215 u22 22),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2647,Z6006,Z2647,Z2647⟩,⟨Z3382,(R (R (R Z6925 u44 44) u70 70) u108 108),Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3390,(R (R Z6931 u70 70) u128 128),(R u1 Z5 1)⟩,⟨(R u65 Z872 65),Z4412,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1734 u38 38),Z5261,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2656,Z6015,Z2656,Z2656⟩⟩,⟨⟨(R Z162 u8 8),Z3661,Z7141,(R Z162 u8 8)⟩,⟨(R Z1040 u88 88),Z4652,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u57 Z2070 57),(R Z5420 u22 22),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2794,Z6250,Z2794,Z2794⟩⟩,⟨⟨Z503,Z3875,(R (R Z7377 u44 44) u108 108),Z503⟩,⟨(R u91 Z1382 91),(R Z4963 u22 22),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2320 101),Z5545,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2955 57),(R (R Z6634 u44 44) u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z679,Z4198,Z7755,Z679⟩,⟨Z1532,(R Z5096 u22 22),Z1532,Z1532⟩,⟨(R u121 Z2516 121),Z5776,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3202,Z6777,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3488,(R Z6996 u70 70),(R u65 Z25 65)⟩,⟨Z918,Z4476,Z918,Z918⟩,⟨Z1787,(R Z5326 u22 22),Z1787,Z1787⟩,⟨Z2682,(R (R (R Z6073 u44 44) u70 70) u108 108),Z2682,Z2682⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3743,(R Z7187 u128 128),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u24 (R u21 Z1152 21) 24),Z4688,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R Z2140 u44 44),(R Z5443 u22 22),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2836,(R Z6292 u128 128),Z2836,Z2836⟩⟩,⟨⟨(R u91 Z544 91),Z4072,Z7528,(R u91 Z544 91)⟩,⟨(R u27 Z1399 27),(R Z5008 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2359,(R Z5604 u56 56),Z2359,Z2359⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6660,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z716,Z4272,Z7783,Z716⟩,⟨Z1548,Z5136,Z1548,Z1548⟩,⟨Z2563,Z5816,Z2563,Z2563⟩,⟨Z3252,Z6844,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3550,(R Z7023 u70 70),(R u1 Z41 1)⟩,⟨Z936,(R Z4538 u56 56),Z936,Z936⟩,⟨(R u104 Z1845 104),Z5375,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2698,(R (R Z6141 u44 44) u108 108),Z2698,Z2698⟩⟩,⟨⟨(R u1 Z408 1),Z3786,(R Z7264 u128 128),(R u1 Z408 1)⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),Z4732,(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨Z2170,(R (R Z5469 u22 22) u56 56),Z2170,Z2170⟩,⟨(R u104 Z2897 104),Z6513,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R Z612 u80 80),Z4126,(R Z7560 u128 128),(R Z612 u80 80)⟩,⟨Z1447,(R Z5053 u56 56),Z1447,Z1447⟩,⟨Z2389,(R Z5713 u56 56),Z2389,Z2389⟩,⟨(R u57 Z3110 57),(R Z6706 u128 128),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z765,(R Z4326 u22 22),(R (R (R Z7826 u44 44) u108 108) u128 128),Z765⟩,⟨(R u91 Z1584 91),Z5171,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2584,(R Z5859 u56 56),Z2584,Z2584⟩,⟨Z3280,Z6874,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3598,Z7050,(R u1 Z99 1)⟩,⟨(R u24 Z995 24),Z4584,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u101 Z1901 101),Z5402,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2748 u85 85),Z6196,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z478,Z3833,Z7314,Z478⟩,⟨Z1345,(R Z4937 u22 22),Z1345,Z1345⟩,⟨(R u37 Z2278 37),(R Z5497 u22 22),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2939 121),(R Z6566 u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z647,Z4160,Z7719,Z647⟩,⟨Z1506,Z5079,Z1506,Z1506⟩,⟨Z2427,Z5742,Z2427,Z2427⟩,⟨Z3160,Z6748,Z3160,Z3160⟩⟩,⟨⟨(R u16 Z790 16),(R Z4362 u22 22),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u24 (R u16 Z1626 16) 24),Z5190,(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,⟨Z2626,Z5966,Z2626,Z2626⟩,⟨Z3352,(R Z6908 u70 70),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3417,(R Z6954 u70 70),(R u1 Z10 1)⟩,⟨Z898,Z4424,Z898,Z898⟩,⟨Z1753,(R Z5294 u56 56),Z1753,Z1753⟩,⟨Z2663,Z6022,Z2663,Z2663⟩⟩,⟨⟨(R Z166 u8 8),Z3668,(R (R Z7155 u44 44) u108 108),(R Z166 u8 8)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z4662,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u121 Z2102 121),(R Z5425 u22 22),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2803 u102 102),(R (R Z6266 u44 44) u108 108),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z507,Z3880,(R (R Z7381 u44 44) u108 108),Z507⟩,⟨(R u91 Z1387 91),Z4970,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2335,Z5549,Z2335,Z2335⟩,⟨(R u121 Z2975 121),(R (R Z6639 u44 44) u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u16 Z683 16),Z4210,Z7759,(R u16 Z683 16)⟩,⟨Z1536,(R Z5101 u22 22),Z1536,Z1536⟩,⟨(R u121 Z2529 121),Z5782,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R Z3206 u128 128),Z6800,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3496,(R (R Z7000 u70 70) u128 128),(R u65 Z29 65)⟩,⟨Z923,(R Z4498 u56 56),Z923,Z923⟩,⟨Z1811,(R Z5336 u56 56),Z1811,Z1811⟩,⟨Z2686,(R Z6080 u70 70),Z2686,Z2686⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3749,Z7238,(R (R Z321 u5 5) u8 8)⟩,⟨Z1193,Z4700,Z1193,Z1193⟩,⟨Z2150,(R Z5451 u22 22),Z2150,Z2150⟩,⟨Z2843,Z6366,Z2843,Z2843⟩⟩,⟨⟨(R u91 Z554 91),Z4084,Z7533,(R u91 Z554 91)⟩,⟨(R u27 Z1403 27),(R Z5017 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2367,Z5653,Z2367,Z2367⟩,⟨Z3052,(R Z6670 u128 128),Z3052,Z3052⟩⟩,⟨⟨(R (R Z723 u70 70) u80 80),Z4290,Z7787,(R (R Z723 u70 70) u80 80)⟩,⟨Z1552,Z5142,Z1552,Z1552⟩,⟨Z2568,Z5841,Z2568,Z2568⟩,⟨(R Z3259 u128 128),Z6851,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3566,(R Z7027 u70 70),(R u1 Z45 1)⟩,⟨(R u27 Z954 27),Z4546,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1854,Z5379,Z1854,Z1854⟩,⟨(R u37 Z2708 37),Z6146,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z429,Z3810,(R (R Z7275 u44 44) u108 108),Z429⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4909,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2193 u44 44),(R Z5475 u22 22),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2917 57),Z6526,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z4132 u22 22),(R (R Z7690 u44 44) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1470,Z5061,Z1470,Z1470⟩,⟨Z2403,Z5718,Z2403,Z2403⟩,⟨(R u57 Z3124 57),(R Z6722 u70 70),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4336 u22 22),(R (R Z7830 u44 44) u108 108),(R Z771 u80 80)⟩,⟨(R u91 Z1591 91),Z5176,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2588,(R Z5865 u56 56),Z2588,Z2588⟩,⟨Z3317,Z6878,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,Z7064,(R u65 Z115 65)⟩,⟨(R u24 Z1006 24),Z4596,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u37 Z1969 37),Z5406,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R Z6208 u44 44) u108 108),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩⟩,⟨⟨Z485,Z3841,Z7344,Z485⟩,⟨Z1352,Z4946,Z1352,Z1352⟩,⟨(R u37 Z2287 37),(R (R Z5504 u22 22) u56 56),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2943 121),(R (R Z6575 u44 44) u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z666,Z4168,Z7736,Z666⟩,⟨Z1513,(R Z5084 u56 56),Z1513,Z1513⟩,⟨(R Z2433 u103 103),(R Z5748 u56 56),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3174,Z6755,Z3174,Z3174⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4376,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5197,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨Z2636,Z5985,Z2636,Z2636⟩,⟨Z3359,(R Z6913 u70 70),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3443,(R (R Z6958 u70 70) u128 128),(R u1 Z17 1)⟩,⟨(R Z906 u22 22),Z4446,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R Z1761 u102 102),(R Z5316 u22 22),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2674,(R Z6036 u70 70),Z2674,Z2674⟩⟩,⟨⟨Z175,Z3712,Z7168,Z175⟩,⟨(R (R (R Z1142 u70 70) u85 85) u88 88),Z4670,(R (R (R Z1142 u70 70) u85 85) u88 88),(R (R (R Z1142 u70 70) u85 85) u88 88)⟩,⟨Z2117,(R Z5429 u22 22),Z2117,Z2117⟩,⟨Z2824,Z6277,Z2824,Z2824⟩⟩,⟨⟨Z511,Z3890,(R Z7387 u128 128),Z511⟩,⟨(R u91 Z1391 91),(R Z4987 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2348,Z5569,Z2348,Z2348⟩,⟨(R u121 Z2979 121),(R (R Z6646 u44 44) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u16 Z687 16),Z4226,(R Z7765 u128 128),(R u16 Z687 16)⟩,⟨Z1540,Z5116,Z1540,Z1540⟩,⟨Z2547,Z5786,Z2547,Z2547⟩,⟨(R Z3210 u128 128),Z6830,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3517,(R Z7007 u70 70),(R u65 Z33 65)⟩,⟨Z927,Z4516,Z927,Z927⟩,⟨Z1815,Z5356,Z1815,Z1815⟩,⟨Z2690,(R Z6090 u70 70),Z2690,Z2690⟩⟩,⟨⟨(R Z326 u5 5),Z3756,Z7248,(R Z326 u5 5)⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z4712 u56 56),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2162,(R Z5457 u22 22),Z2162,Z2162⟩,⟨(R Z2853 u103 103),Z6390,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨Z565,Z4100,(R (R Z7547 u44 44) u108 108),Z565⟩,⟨(R u91 Z1423 91),Z5039,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2376 u102 102),Z5688,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R Z3077 u44 44),Z6678,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨(R u16 Z727 16),Z4304,(R (R Z7818 u44 44) u108 108),(R u16 Z727 16)⟩,⟨(R u27 Z1560 27),Z5147,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2574,(R Z5849 u56 56),Z2574,Z2574⟩,⟨Z3265,(R (R Z6864 u44 44) u108 108),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3572,(R (R Z7033 u70 70) u128 128),(R u65 Z69 65)⟩,⟨(R u91 Z971 91),Z4556,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u104 Z1863 104),(R Z5386 u56 56),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6156,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u65 Z450 65),Z3816,Z7280,(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4914,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2211,(R Z5487 u22 22),Z2211,Z2211⟩,⟨(R u121 Z2931 121),(R (R Z6543 u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z630,Z4142,(R Z7696 u128 128),Z630⟩,⟨(R Z1495 u85 85),(R Z5069 u56 56),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2411,Z5730,Z2411,Z2411⟩,⟨(R u121 Z3138 121),(R Z6727 u70 70),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4346 u22 22),Z7838,(R Z775 u80 80)⟩,⟨(R u91 Z1598 91),Z5180,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2592,Z5872,Z2592,Z2592⟩,⟨Z3321,(R Z6882 u128 128),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3637,Z7118,(R u65 Z125 65)⟩,⟨Z1018,Z4612,Z1018,Z1018⟩,⟨(R u37 Z1973 37),Z5410,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2780,Z6221,Z2780,Z2780⟩⟩,⟨⟨Z492,Z3860,(R (R Z7355 u44 44) u108 108),Z492⟩,⟨Z1356,(R Z4953 u22 22),Z1356,Z1356⟩,⟨(R u37 Z2296 37),(R Z5508 u22 22),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z2947 57),Z6586,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z671,Z4178,(R Z7740 u128 128),Z671⟩,⟨(R Z1522 u22 22),(R Z5088 u22 22),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u16 Z2439 16),Z5752,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3181,Z6760,Z3181,Z3181⟩⟩,⟨⟨Z830,Z4388,Z830,Z830⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5210 u22 22),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2644,(R (R Z6002 u44 44) u108 108),Z2644,Z2644⟩,⟨Z3376,(R Z6921 u70 70),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3449,(R Z6988 u70 70),(R u65 Z21 65)⟩,⟨Z911,Z4464,Z911,Z911⟩,⟨Z1771,(R Z5321 u22 22),Z1771,Z1771⟩,⟨Z2678,(R Z6062 u70 70),Z2678,Z2678⟩⟩,⟨⟨Z191,Z3719,Z7178,Z191⟩,⟨Z1148,(R Z4680 u56 56),Z1148,Z1148⟩,⟨Z2135,(R Z5433 u22 22),Z2135,Z2135⟩,⟨(R Z2830 u56 56),Z6283,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u27 Z522 27),Z4052,Z7522,(R u27 Z522 27)⟩,⟨(R u27 Z1395 27),Z5002,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2354 u38 38),Z5578,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R (R Z6651 u44 44) u108 108) u128 128),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z691,(R Z4256 u22 22),(R (R Z7778 u44 44) u108 108),Z691⟩,⟨Z1544,Z5127,Z1544,Z1544⟩,⟨Z2557,Z5800,Z2557,Z2557⟩,⟨Z3233,Z6837,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3525,(R (R (R Z7018 u44 44) u70 70) u108 108),(R u1 Z37 1)⟩,⟨Z932,Z4528,Z932,Z932⟩,⟨Z1822,(R Z5369 u56 56),Z1822,Z1822⟩,⟨Z2694,Z6102,Z2694,Z2694⟩⟩,⟨⟨(R Z352 u103 103),Z3776,Z7254,(R Z352 u103 103)⟩,⟨(R u24 (R (R Z1222 u8 8) u22 22) 24),Z4722,(R u24 (R (R Z1222 u8 8) u22 22) 24),(R u24 (R (R Z1222 u8 8) u22 22) 24)⟩,⟨(R Z2166 u108 108),(R Z5463 u22 22),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R Z2858 u103 103),Z6497,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u16 Z577 16),Z4116,(R (R (R Z7551 u44 44) u108 108) u128 128),(R u16 Z577 16)⟩,⟨(R u91 Z1427 91),Z5044,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2381 u102 102),Z5709,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z6698 u128 128),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R u16 Z734 16),(R Z4316 u22 22),(R (R (R Z7822 u44 44) u108 108) u128 128),(R u16 Z734 16)⟩,⟨(R u27 Z1570 27),Z5154,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2580,(R Z5853 u56 56),Z2580,Z2580⟩,⟨Z3271,(R (R (R Z6868 u44 44) u108 108) u128 128),Z3271,Z3271⟩⟩⟩,⟨⟨⟨Z88,Z3579,Z7039,Z88⟩,⟨(R u91 Z980 91),Z4572,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1885 37),Z5398,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2732 101),Z6177,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z463,Z3823,(R Z7291 u128 128),Z463⟩,⟨Z1329,Z4925,Z1329,Z1329⟩,⟨(R Z2220 u108 108),(R Z5492 u22 22),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2935 121),Z6554,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4150,(R (R Z7714 u44 44) u108 108),(R Z642 u5 5)⟩,⟨Z1500,Z5075,Z1500,Z1500⟩,⟨Z2418,Z5736,Z2418,Z2418⟩,⟨(R u121 Z3149 121),(R (R Z6741 u44 44) u108 108),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4354 u22 22) u56 56),(R Z7842 u128 128),(R u16 Z783 16)⟩,⟨(R u24 (R u16 Z1620 16) 24),Z5184,(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,⟨Z2616,Z5961,Z2616,Z2616⟩,⟨Z3327,(R (R Z6900 u70 70) u128 128),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3644,Z7134,(R u65 Z130 65)⟩,⟨Z1031,(R Z4636 u56 56),Z1031,Z1031⟩,⟨(R u104 (R u72 Z2056 72) 104),(R Z5414 u56 56),(R u104 (R u72 Z2056 72) 104),(R u104 (R u72 Z2056 72) 104)⟩,⟨Z2786,(R Z6230 u128 128),Z2786,Z2786⟩⟩,⟨⟨Z499,Z3866,(R Z7361 u128 128),Z499⟩,⟨(R u91 Z1378 91),(R Z4958 u22 22),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2311 101),(R Z5538 u56 56),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2951 57),(R (R Z6629 u44 44) u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u16 Z675 16),Z4186,(R (R Z7751 u44 44) u108 108),(R u16 Z675 16)⟩,⟨Z1528,(R Z5092 u22 22),Z1528,Z1528⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z5772,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,⟨Z3192,(R (R Z6772 u44 44) u108 108),Z3192,Z3192⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4400,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5216 u22 22),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2649,Z6009,Z2649,Z2649⟩,⟨Z3384,(R Z6926 u70 70),Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3403,(R Z6949 u70 70),(R u1 Z6 1)⟩,⟨(R Z878 u85 85),Z4416,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1735 u38 38),(R Z5264 u56 56),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2657,Z6016,Z2657,Z2657⟩⟩,⟨⟨(R Z163 u8 8),Z3663,(R (R Z7152 u44 44) u108 108),(R Z163 u8 8)⟩,⟨(R Z1041 u88 88),Z4656,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u121 Z2093 121),(R Z5421 u22 22),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2797,Z6254,Z2797,Z2797⟩⟩,⟨⟨Z504,Z3876,(R (R Z7378 u44 44) u108 108),Z504⟩,⟨(R u91 Z1383 91),(R Z4964 u22 22),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2322 101),Z5546,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2956 57),(R (R Z6636 u44 44) u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z680,Z4200,Z7756,Z680⟩,⟨Z1533,(R (R Z5098 u22 22) u56 56),Z1533,Z1533⟩,⟨(R u121 Z2519 121),Z5778,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3203,(R Z6778 u128 128),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3489,(R Z6997 u70 70),(R u65 Z26 65)⟩,⟨Z920,Z4480,Z920,Z920⟩,⟨Z1788,Z5329,Z1788,Z1788⟩,⟨Z2683,(R (R (R Z6074 u44 44) u70 70) u108 108),Z2683,Z2683⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3745,Z7205,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u24 Z1158 24),Z4690,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z2141 u44 44),(R Z5445 u22 22),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2837,Z6357,Z2837,Z2837⟩⟩,⟨⟨(R u91 Z546 91),Z4076,Z7529,(R u91 Z546 91)⟩,⟨(R u27 Z1400 27),Z5010,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2361,Z5616,Z2361,Z2361⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6665,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z4276,Z7784,(R (R Z718 u70 70) u80 80)⟩,⟨Z1549,Z5138,Z1549,Z1549⟩,⟨Z2564,(R Z5819 u56 56),Z2564,Z2564⟩,⟨Z3253,Z6846,Z3253,Z3253⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3551,(R Z7024 u70 70),(R u1 Z42 1)⟩,⟨(R u27 Z941 27),(R Z4540 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1848,Z5376,Z1848,Z1848⟩,⟨Z2699,(R (R Z6142 u44 44) u108 108),Z2699,Z2699⟩⟩,⟨⟨(R u1 Z411 1),Z3789,(R (R Z7272 u44 44) u108 108),(R u1 Z411 1)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),Z4904,(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56)⟩,⟨Z2181,(R Z5471 u22 22),Z2181,Z2181⟩,⟨(R (R Z2907 u88 88) u128 128),Z6517,(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4128,Z7564,(R (R Z613 u80 80) u108 108)⟩,⟨(R u21 Z1455 21),Z5054,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2392,Z5714,Z2392,Z2392⟩,⟨(R u57 Z3112 57),(R Z6710 u128 128),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z766,(R Z4328 u22 22),(R (R Z7827 u44 44) u108 108),Z766⟩,⟨(R u91 Z1585 91),Z5172,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2585,Z5862,Z2585,Z2585⟩,⟨Z3283,Z6875,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3602,(R Z7052 u128 128),(R u1 Z100 1)⟩,⟨(R u24 Z1001 24),Z4586,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u101 Z1902 101),Z5403,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2753,Z6200,Z2753,Z2753⟩⟩,⟨⟨Z480,Z3835,Z7317,Z480⟩,⟨Z1347,Z4941,Z1347,Z1347⟩,⟨(R u37 Z2281 37),(R Z5498 u22 22),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2940 121),(R Z6568 u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z648,Z4162,Z7721,Z648⟩,⟨Z1507,Z5081,Z1507,Z1507⟩,⟨(R Z2429 u103 103),(R Z5743 u56 56),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3169,Z6750,Z3169,Z3169⟩⟩,⟨⟨(R u16 Z793 16),(R Z4364 u22 22),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5191,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2627,Z5973,Z2627,Z2627⟩,⟨Z3353,(R (R (R Z6910 u44 44) u70 70) u108 108),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3425,(R Z6955 u70 70),(R u1 Z11 1)⟩,⟨Z903,Z4428,Z903,Z903⟩,⟨Z1754,(R Z5313 u22 22),Z1754,Z1754⟩,⟨Z2667,(R Z6026 u128 128),Z2667,Z2667⟩⟩,⟨⟨(R Z167 u8 8),Z3670,(R (R Z7156 u44 44) u108 108),(R Z167 u8 8)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z4664,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u121 Z2106 121),(R Z5426 u22 22),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2804 u102 102),(R (R Z6267 u44 44) u108 108),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z508,Z3881,(R (R (R Z7382 u44 44) u108 108) u128 128),Z508⟩,⟨(R u91 Z1388 91),Z4972,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2341,Z5550,Z2341,Z2341⟩,⟨(R u121 Z2976 121),(R (R Z6640 u44 44) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u16 Z684 16),Z4212,Z7760,(R u16 Z684 16)⟩,⟨Z1537,Z5108,Z1537,Z1537⟩,⟨(R u121 Z2532 121),(R Z5783 u56 56),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨(R Z3207 u128 128),Z6801,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3508,(R (R (R Z7002 u44 44) u70 70) u108 108),(R u65 Z30 65)⟩,⟨Z924,(R Z4500 u56 56),Z924,Z924⟩,⟨(R Z1812 u103 103),Z5337,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2687,(R Z6082 u70 70),Z2687,Z2687⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3750,(R (R Z7241 u44 44) u108 108),(R (R Z322 u5 5) u8 8)⟩,⟨Z1194,Z4704,Z1194,Z1194⟩,⟨Z2152,(R Z5452 u22 22),Z2152,Z2152⟩,⟨Z2845,(R (R Z6374 u44 44) u108 108),Z2845,Z2845⟩⟩,⟨⟨(R u91 Z555 91),Z4088,Z7537,(R u91 Z555 91)⟩,⟨(R u27 Z1404 27),Z5020,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2368,(R Z5659 u56 56),Z2368,Z2368⟩,⟨Z3074,(R Z6671 u128 128),Z3074,Z3074⟩⟩,⟨⟨Z724,Z4292,Z7788,Z724⟩,⟨(R u27 Z1554 27),(R Z5144 u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2570,(R Z5843 u56 56),Z2570,Z2570⟩,⟨(R Z3260 u128 128),Z6854,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3568,(R Z7029 u70 70),(R u65 Z63 65)⟩,⟨(R u91 Z964 91),Z4548,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u104 Z1856 104),Z5380,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6150,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u65 Z434 65),Z3811,(R (R Z7276 u44 44) u108 108),(R u65 Z434 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4910,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2195 u44 44),(R Z5479 u22 22),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z2926 57),Z6534,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z618,Z4134,Z7691,Z618⟩,⟨Z1477,Z5062,Z1477,Z1477⟩,⟨Z2404,Z5723,Z2404,Z2404⟩,⟨(R u121 Z3132 121),(R (R (R Z6724 u44 44) u70 70) u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4338 u22 22),(R (R (R Z7831 u44 44) u108 108) u128 128),(R Z772 u80 80)⟩,⟨(R u91 Z1592 91),Z5177,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2589,(R Z5869 u56 56),Z2589,Z2589⟩,⟨Z3318,Z6879,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,(R Z7067 u128 128),(R u65 Z116 65)⟩,⟨(R u24 Z1007 24),Z4600,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u37 Z1970 37),Z5407,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z6209,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩⟩,⟨⟨Z486,Z3854,(R (R Z7346 u44 44) u108 108),Z486⟩,⟨Z1353,Z4947,Z1353,Z1353⟩,⟨(R u37 Z2290 37),(R (R Z5505 u22 22) u56 56),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2944 121),(R (R Z6576 u44 44) u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z668,Z4172,Z7737,Z668⟩,⟨Z1516,Z5085,Z1516,Z1516⟩,⟨(R Z2434 u103 103),(R Z5749 u56 56),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3178,(R (R Z6757 u44 44) u108 108),Z3178,Z3178⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4380,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5198,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨Z2639,Z5986,Z2639,Z2639⟩,⟨Z3372,(R Z6914 u70 70),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3445,(R Z6982 u70 70),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z908 u22 22),Z4448,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1762,(R Z5317 u22 22),Z1762,Z1762⟩,⟨Z2675,(R Z6038 u70 70),Z2675,Z2675⟩⟩,⟨⟨(R u72 Z184 72),Z3713,(R Z7169 u128 128),(R u72 Z184 72)⟩,⟨(R (R (R Z1144 u70 70) u85 85) u88 88),Z4672,(R (R (R Z1144 u70 70) u85 85) u88 88),(R (R (R Z1144 u70 70) u85 85) u88 88)⟩,⟨Z2122,(R Z5430 u22 22),Z2122,Z2122⟩,⟨(R Z2827 u56 56),Z6278,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z512,Z3891,Z7392,Z512⟩,⟨(R u91 Z1392 91),Z4995,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2350 u38 38),Z5572,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2980 121),(R (R Z6648 u44 44) u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z688,(R Z4238 u56 56),(R Z7768 u128 128),Z688⟩,⟨Z1541,(R Z5123 u56 56),Z1541,Z1541⟩,⟨Z2551,Z5787,Z2551,Z2551⟩,⟨Z3211,(R (R Z6832 u44 44) u108 108),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3519,(R (R Z7008 u70 70) u128 128),(R u65 Z34 65)⟩,⟨Z929,Z4520,Z929,Z929⟩,⟨(R Z1817 u103 103),Z5363,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2691,(R Z6094 u70 70),Z2691,Z2691⟩⟩,⟨⟨(R u72 Z331 72),Z3757,(R (R Z7250 u44 44) u108 108),(R u72 Z331 72)⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z4714 u56 56),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2163,(R (R Z5460 u22 22) u56 56),Z2163,Z2163⟩,⟨(R Z2855 u103 103),Z6393,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4106 u56 56),(R (R Z7548 u44 44) u108 108),(R u16 Z566 16)⟩,⟨(R u91 Z1424 91),Z5040,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2377 u102 102),(R Z5689 u56 56),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3093,Z6682,Z3093,Z3093⟩⟩,⟨⟨(R u16 Z728 16),Z4308,(R (R Z7819 u44 44) u108 108),(R u16 Z728 16)⟩,⟨(R u27 Z1564 27),Z5151,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2577,Z5850,Z2577,Z2577⟩,⟨Z3267,(R (R Z6865 u44 44) u108 108),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3574,(R Z7034 u70 70),(R u65 Z70 65)⟩,⟨(R u91 Z973 91),Z4560,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1868 u108 108),Z5388,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6158,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z455,Z3817,(R Z7282 u128 128),Z455⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4915,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2214,(R Z5488 u22 22),Z2214,Z2214⟩,⟨(R u121 Z2932 121),(R (R Z6544 u44 44) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z634,Z4144,(R (R Z7698 u44 44) u108 108),Z634⟩,⟨Z1496,Z5072,Z1496,Z1496⟩,⟨Z2412,Z5732,Z2412,Z2412⟩,⟨(R u121 Z3142 121),(R (R Z6730 u70 70) u128 128),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u16 Z778 16),(R Z4348 u22 22),(R Z7839 u128 128),(R u16 Z778 16)⟩,⟨Z1603,Z5181,Z1603,Z1603⟩,⟨Z2593,Z5910,Z2593,Z2593⟩,⟨Z3322,(R Z6883 u128 128),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,(R (R Z7121 u44 44) u108 108),(R u65 Z126 65)⟩,⟨Z1019,Z4616,Z1019,Z1019⟩,⟨(R u37 Z1974 37),Z5411,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2781,Z6223,Z2781,Z2781⟩⟩,⟨⟨Z495,Z3861,Z7356,Z495⟩,⟨Z1357,(R Z4954 u22 22),Z1357,Z1357⟩,⟨(R u101 Z2304 101),Z5511,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2948 57),Z6590,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u16 Z672 16),Z4180,(R (R Z7748 u44 44) u108 108),(R u16 Z672 16)⟩,⟨(R Z1524 u22 22),(R Z5089 u22 22),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u16 Z2445 16),Z5760,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3182,Z6761,Z3182,Z3182⟩⟩,⟨⟨(R u1 Z833 1),Z4392,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5213 u22 22),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2645,(R (R Z6004 u44 44) u108 108),Z2645,Z2645⟩,⟨Z3378,(R Z6922 u70 70),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3469,(R Z6992 u70 70),(R u65 Z22 65)⟩,⟨Z913,Z4468,Z913,Z913⟩,⟨Z1773,(R (R Z5323 u22 22) u56 56),Z1773,Z1773⟩,⟨Z2679,(R Z6064 u70 70),Z2679,Z2679⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3721,(R (R Z7181 u44 44) u108 108),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u24 (R u21 Z1149 21) 24),Z4682,(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨Z2137,(R Z5440 u22 22),Z2137,Z2137⟩,⟨(R Z2831 u56 56),Z6285,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u27 Z531 27),Z4054,(R (R Z7524 u44 44) u108 108),(R u27 Z531 27)⟩,⟨(R u27 Z1396 27),Z5003,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2355 u38 38),(R Z5582 u56 56),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z6652 u44 44) u108 108) u128 128),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z703,Z4260,(R (R Z7779 u44 44) u108 108),Z703⟩,⟨Z1545,Z5131,Z1545,Z1545⟩,⟨Z2558,Z5801,Z2558,Z2558⟩,⟨Z3234,(R (R Z6841 u44 44) u108 108),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3545,(R (R (R Z7019 u44 44) u70 70) u108 108),(R u1 Z38 1)⟩,⟨Z933,Z4530,Z933,Z933⟩,⟨Z1828,Z5370,Z1828,Z1828⟩,⟨Z2695,Z6114,Z2695,Z2695⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z3780,(R Z7256 u128 128),(R u104 (R u72 Z386 72) 104)⟩,⟨(R (R u24 (R Z1223 u22 22) 24) u56 56),Z4724,(R (R u24 (R Z1223 u22 22) 24) u56 56),(R (R u24 (R Z1223 u22 22) 24) u56 56)⟩,⟨(R Z2167 u108 108),(R Z5465 u22 22),(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨Z2886,(R (R Z6505 u44 44) u108 108),Z2886,Z2886⟩⟩,⟨⟨(R u16 Z582 16),Z4120,Z7554,(R u16 Z582 16)⟩,⟨(R u91 Z1428 91),(R Z5047 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2382,Z5710,Z2382,Z2382⟩,⟨(R Z3102 u108 108),(R Z6700 u128 128),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z739,(R Z4320 u22 22),(R (R Z7823 u44 44) u108 108),Z739⟩,⟨(R u27 Z1571 27),Z5156,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2581,Z5854,Z2581,Z2581⟩,⟨Z3274,Z6870,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3589,Z7042,(R u1 Z89 1)⟩,⟨(R u91 Z982 91),(R Z4574 u56 56),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5399 u56 56),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u101 Z2734 101),Z6189,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z471,Z3824,(R Z7292 u128 128),Z471⟩,⟨Z1330,Z4926,Z1330,Z1330⟩,⟨(R Z2221 u108 108),(R Z5493 u22 22),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2936 121),Z6556,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4152,(R (R Z7715 u44 44) u108 108),(R Z643 u5 5)⟩,⟨Z1501,Z5076,Z1501,Z1501⟩,⟨Z2420,Z5737,Z2420,Z2420⟩,⟨(R u121 Z3150 121),Z6743,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4356 u22 22) u56 56),Z7843,(R u16 Z784 16)⟩,⟨(R u24 Z1621 24),(R Z5187 u56 56),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2618,Z5962,Z2618,Z2618⟩,⟨Z3339,(R Z6901 u70 70),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z139,Z3645,Z7135,Z139⟩,⟨(R Z1036 u88 88),Z4640,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u104 (R u72 Z2057 72) 104),Z5415,(R u104 (R u72 Z2057 72) 104),(R u104 (R u72 Z2057 72) 104)⟩,⟨Z2788,(R Z6231 u128 128),Z2788,Z2788⟩⟩,⟨⟨Z500,Z3868,(R (R Z7363 u44 44) u108 108),Z500⟩,⟨(R u91 Z1379 91),(R Z4959 u22 22),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2313 101),Z5540,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2952 57),(R (R Z6630 u44 44) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z676,Z4188,(R (R Z7752 u44 44) u108 108),Z676⟩,⟨Z1529,(R Z5093 u22 22),Z1529,Z1529⟩,⟨(R u57 Z2490 57),Z5773,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3193,Z6774,Z3193,Z3193⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4404,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5221 u22 22),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2650,Z6011,Z2650,Z2650⟩,⟨Z3385,(R Z6927 u70 70),Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3413,(R (R (R Z6952 u44 44) u70 70) u108 108),(R u1 Z7 1)⟩,⟨Z883,Z4418,Z883,Z883⟩,⟨(R Z1737 u38 38),Z5270,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2661,Z6018,Z2661,Z2661⟩⟩,⟨⟨(R Z164 u8 8),Z3665,(R (R Z7153 u44 44) u108 108),(R Z164 u8 8)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R Z4658 u56 56),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u121 Z2096 121),(R Z5423 u22 22),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2800 u102 102),Z6258,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z505,Z3877,(R (R Z7379 u44 44) u108 108),Z505⟩,⟨(R u91 Z1384 91),(R Z4965 u22 22),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2325,(R Z5547 u56 56),Z2325,Z2325⟩,⟨(R u121 Z2973 121),(R (R Z6637 u44 44) u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z681,Z4204,Z7757,Z681⟩,⟨Z1534,(R Z5099 u22 22),Z1534,Z1534⟩,⟨(R u121 Z2523 121),(R Z5779 u56 56),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3204,Z6795,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3491,(R Z6998 u70 70),(R u65 Z27 65)⟩,⟨Z921,Z4490,Z921,Z921⟩,⟨Z1789,Z5333,Z1789,Z1789⟩,⟨Z2684,(R (R (R Z6075 u44 44) u70 70) u108 108),Z2684,Z2684⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3746,(R (R Z7208 u44 44) u108 108),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u21 Z1160 21),Z4692,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z2143 u44 44),(R Z5448 u22 22),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨Z2839,Z6362,Z2839,Z2839⟩⟩,⟨⟨(R u91 Z548 91),Z4078,(R Z7530 u128 128),(R u91 Z548 91)⟩,⟨(R u27 Z1401 27),Z5011,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2362,(R Z5634 u56 56),Z2362,Z2362⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6666,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R Z719 u70 70) u80 80),Z4280,Z7785,(R (R Z719 u70 70) u80 80)⟩,⟨Z1550,Z5139,Z1550,Z1550⟩,⟨Z2565,Z5829,Z2565,Z2565⟩,⟨Z3257,(R Z6847 u128 128),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3563,(R Z7025 u70 70),(R u1 Z43 1)⟩,⟨(R u27 Z944 27),Z4542,(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R u104 Z1850 104),Z5377,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2700,(R (R Z6143 u44 44) u108 108),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z417 1),Z3792,(R (R Z7273 u44 44) u108 108),(R u1 Z417 1)⟩,⟨Z1254,Z4905,Z1254,Z1254⟩,⟨Z2185,(R Z5472 u22 22),Z2185,Z2185⟩,⟨(R u57 Z2915 57),Z6518,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4130 u22 22),(R Z7566 u128 128),(R (R Z614 u80 80) u108 108)⟩,⟨(R u21 Z1461 21),Z5055,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2394,Z5715,Z2394,Z2394⟩,⟨(R u57 Z3118 57),(R Z6717 u70 70),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z768,(R Z4330 u22 22),(R (R Z7828 u44 44) u108 108),Z768⟩,⟨(R u91 Z1586 91),(R Z5174 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2586,(R Z5863 u56 56),Z2586,Z2586⟩,⟨(R Z3288 u56 56),Z6876,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3603,Z7057,(R u1 Z101 1)⟩,⟨(R u24 Z1002 24),Z4588,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u101 Z1903 101),(R Z5404 u56 56),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2758,(R (R Z6206 u44 44) u108 108),Z2758,Z2758⟩⟩,⟨⟨Z481,Z3839,(R Z7319 u128 128),Z481⟩,⟨Z1350,Z4942,Z1350,Z1350⟩,⟨(R u37 Z2284 37),(R Z5501 u22 22),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2941 121),(R (R Z6573 u44 44) u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z660,Z4164,(R (R Z7734 u44 44) u108 108),Z660⟩,⟨Z1510,Z5082,Z1510,Z1510⟩,⟨(R Z2430 u103 103),Z5745,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3172,Z6753,Z3172,Z3172⟩⟩,⟨⟨(R u16 Z796 16),(R Z4366 u22 22),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5192,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2630,Z5974,Z2630,Z2630⟩,⟨Z3355,(R Z6911 u70 70),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3427,(R Z6956 u70 70),(R u1 Z15 1)⟩,⟨(R Z904 u22 22),Z4432,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R Z1759 u102 102),(R Z5314 u22 22),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2670 u56 56),(R Z6028 u128 128),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R u72 Z172 72),Z3707,(R (R (R Z7157 u44 44) u108 108) u128 128),(R u72 Z172 72)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4666,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u121 Z2109 121),(R (R Z5427 u22 22) u56 56),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2805 u102 102),(R (R Z6268 u44 44) u108 108),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z509,Z3883,Z7384,Z509⟩,⟨(R u91 Z1389 91),Z4978,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2342,(R Z5562 u56 56),Z2342,Z2342⟩,⟨(R u121 Z2977 121),(R (R Z6642 u44 44) u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u16 Z685 16),Z4216,Z7763,(R u16 Z685 16)⟩,⟨Z1538,(R Z5111 u56 56),Z1538,Z1538⟩,⟨Z2537,(R Z5784 u56 56),Z2537,Z2537⟩,⟨(R Z3208 u128 128),Z6803,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3509,(R Z7003 u70 70),(R u65 Z31 65)⟩,⟨Z925,Z4504,Z925,Z925⟩,⟨(R Z1813 u103 103),Z5338,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2688,(R Z6086 u70 70),Z2688,Z2688⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3752,Z7242,(R (R Z323 u5 5) u8 8)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4708,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨Z2160,(R Z5454 u22 22),Z2160,Z2160⟩,⟨Z2847,Z6377,Z2847,Z2847⟩⟩,⟨⟨(R u91 Z557 91),Z4094,(R Z7538 u128 128),(R u91 Z557 91)⟩,⟨(R u91 Z1421 91),(R Z5025 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2371,Z5662,Z2371,Z2371⟩,⟨(R Z3075 u44 44),(R Z6672 u128 128),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u16 Z725 16),Z4296,Z7791,(R u16 Z725 16)⟩,⟨(R u27 Z1558 27),Z5145,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2571,(R Z5847 u56 56),Z2571,Z2571⟩,⟨(R Z3262 u128 128),(R Z6855 u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3569,(R Z7031 u70 70),(R u65 Z64 65)⟩,⟨(R u91 Z967 91),Z4550,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u104 Z1857 104),Z5381,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u37 Z2712 37),Z6152,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u65 Z437 65),Z3813,(R (R (R Z7277 u44 44) u108 108) u128 128),(R u65 Z437 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4911,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2196,(R Z5481 u22 22),Z2196,Z2196⟩,⟨(R u57 Z2929 57),(R (R Z6541 u44 44) u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z621,Z4136,Z7693,Z621⟩,⟨Z1483,Z5065,Z1483,Z1483⟩,⟨Z2406,Z5724,Z2406,Z2406⟩,⟨(R u121 Z3136 121),(R Z6725 u70 70),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4342 u22 22),(R (R (R Z7832 u44 44) u108 108) u128 128),(R Z773 u80 80)⟩,⟨(R u91 Z1596 91),Z5178,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2590,(R Z5870 u56 56),Z2590,Z2590⟩,⟨Z3319,(R Z6880 u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3633,Z7085,(R u65 Z117 65)⟩,⟨(R u24 Z1008 24),Z4604,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u37 Z1971 37),(R Z5408 u56 56),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6217,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z488,Z3858,Z7347,Z488⟩,⟨Z1354,(R Z4948 u56 56),Z1354,Z1354⟩,⟨(R u37 Z2291 37),(R Z5506 u22 22),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2945 121),Z6582,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z669,(R Z4174 u56 56),Z7738,Z669⟩,⟨Z1519,Z5086,Z1519,Z1519⟩,⟨Z2435,Z5750,Z2435,Z2435⟩,⟨Z3179,Z6758,Z3179,Z3179⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4382,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z5208 u22 22),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨Z2641,Z5990,Z2641,Z2641⟩,⟨Z3373,(R Z6915 u70 70),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3446,(R (R (R Z6985 u44 44) u70 70) u108 108),(R u65 Z19 65)⟩,⟨(R Z909 u22 22),(R Z4456 u56 56),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R Z1763 u102 102),(R Z5318 u22 22),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2676,(R Z6040 u70 70),Z2676,Z2676⟩⟩,⟨⟨(R u72 Z185 72),Z3716,Z7170,(R u72 Z185 72)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u88 88),Z4676,(R (R (R Z1145 u70 70) u85 85) u88 88),(R (R (R Z1145 u70 70) u85 85) u88 88)⟩,⟨Z2126,(R Z5431 u22 22),Z2126,Z2126⟩,⟨(R Z2828 u56 56),Z6281,(R Z2828 u56 56),(R Z2828 u56 56)⟩⟩,⟨⟨(R u27 Z518 27),(R Z3915 u22 22),Z7513,(R u27 Z518 27)⟩,⟨(R u91 Z1393 91),(R Z4998 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2351 u38 38),(R Z5573 u56 56),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2981 121),(R (R (R Z6649 u44 44) u108 108) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z689,(R Z4240 u56 56),(R (R Z7776 u44 44) u108 108),Z689⟩,⟨Z1542,Z5125,Z1542,Z1542⟩,⟨Z2553,Z5788,Z2553,Z2553⟩,⟨Z3219,Z6833,Z3219,Z3219⟩⟩⟩,⟨⟨⟨Z35,Z3521,(R (R (R Z7016 u44 44) u70 70) u108 108),Z35⟩,⟨Z930,Z4524,Z930,Z930⟩,⟨Z1818,Z5366,Z1818,Z1818⟩,⟨Z2692,(R (R Z6098 u70 70) u128 128),Z2692,Z2692⟩⟩,⟨⟨(R u72 Z332 72),Z3763,Z7251,(R u72 Z332 72)⟩,⟨(R Z1199 u88 88),(R Z4716 u56 56),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2164 u108 108),(R Z5461 u22 22),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R Z2856 u103 103),Z6394,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4108 u56 56),(R (R Z7549 u44 44) u108 108),(R u16 Z570 16)⟩,⟨(R u91 Z1425 91),Z5041,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2379 u102 102),Z5690,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6690,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u16 Z731 16),Z4312,(R (R Z7820 u44 44) u108 108),(R u16 Z731 16)⟩,⟨(R u27 Z1565 27),Z5152,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2578,Z5851,Z2578,Z2578⟩,⟨Z3268,(R (R Z6866 u44 44) u108 108),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3575,(R (R Z7036 u70 70) u128 128),(R u65 Z71 65)⟩,⟨(R u91 Z977 91),Z4564,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1879 37),Z5389,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6162,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z459,Z3818,(R Z7286 u128 128),Z459⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4917 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2217 u108 108),(R Z5489 u22 22),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2933 121),Z6546,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4146,(R (R Z7712 u44 44) u108 108),(R Z639 u5 5)⟩,⟨(R Z1498 u85 85),(R Z5073 u22 22),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2414,(R Z5734 u56 56),Z2414,Z2414⟩,⟨(R u121 Z3143 121),Z6731,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u16 Z780 16),(R Z4350 u22 22),Z7840,(R u16 Z780 16)⟩,⟨Z1606,Z5182,Z1606,Z1606⟩,⟨Z2594,(R Z5954 u70 70),Z2594,Z2594⟩,⟨Z3324,(R Z6885 u70 70),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3641,(R (R Z7130 u44 44) u108 108),(R u65 Z127 65)⟩,⟨Z1029,Z4620,Z1029,Z1029⟩,⟨(R u104 Z2054 104),(R Z5412 u56 56),(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨Z2783,Z6226,Z2783,Z2783⟩⟩,⟨⟨Z496,Z3862,Z7358,Z496⟩,⟨Z1358,(R Z4955 u22 22),Z1358,Z1358⟩,⟨(R u101 Z2307 101),Z5532,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2949 57),Z6594,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u16 Z673 16),Z4182,(R (R Z7749 u44 44) u108 108),(R u16 Z673 16)⟩,⟨(R Z1526 u22 22),(R Z5090 u22 22),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u16 Z2451 16),Z5767,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3183,Z6762,Z3183,Z3183⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4396,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5214 u22 22),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2646,Z6005,Z2646,Z2646⟩,⟨Z3380,(R Z6923 u70 70),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3470,(R (R (R Z6994 u44 44) u70 70) u108 108),(R u65 Z23 65)⟩,⟨Z914,Z4470,Z914,Z914⟩,⟨Z1775,(R Z5324 u22 22),Z1775,Z1775⟩,⟨Z2680,(R Z6066 u70 70),Z2680,Z2680⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3724,Z7182,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u24 (R u21 Z1150 21) 24),Z4684,(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R Z2138 u44 44),(R Z5441 u22 22),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2833,Z6286,Z2833,Z2833⟩⟩,⟨⟨Z534,Z4060,Z7525,Z534⟩,⟨(R u27 Z1397 27),Z5004,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2356,Z5591,Z2356,Z2356⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6657,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z704,Z4264,(R (R Z7780 u44 44) u108 108),Z704⟩,⟨Z1546,(R Z5134 u56 56),Z1546,Z1546⟩,⟨Z2560,Z5805,Z2560,Z2560⟩,⟨Z3237,Z6842,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3546,(R (R (R Z7020 u44 44) u70 70) u108 108),(R u1 Z39 1)⟩,⟨Z934,Z4532,Z934,Z934⟩,⟨Z1834,Z5371,Z1834,Z1834⟩,⟨Z2696,Z6130,Z2696,Z2696⟩⟩,⟨⟨(R (R (R u72 (R Z400 u70 70) 72) u80 80) u88 88),Z3783,(R (R Z7258 u44 44) u108 108),(R (R (R u72 (R Z400 u70 70) 72) u80 80) u88 88)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),Z4726,(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56)⟩,⟨Z2168,(R Z5466 u22 22),Z2168,Z2168⟩,⟨(R u104 Z2888 104),Z6509,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z593,Z4122,Z7555,Z593⟩,⟨(R u91 Z1429 91),(R Z5051 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2386,Z5711,Z2386,Z2386⟩,⟨(R (R Z3103 u108 108) u128 128),Z6702,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨Z761,(R Z4322 u22 22),(R (R Z7824 u44 44) u108 108),Z761⟩,⟨(R u27 Z1572 27),Z5159,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2582,(R Z5857 u56 56),Z2582,Z2582⟩,⟨Z3276,Z6871,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3591,(R (R Z7046 u44 44) u108 108),(R u1 Z90 1)⟩,⟨Z985,(R Z4576 u56 56),Z985,Z985⟩,⟨(R u101 Z1898 101),Z5400,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2738 101),Z6190,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z472,Z3825,Z7310,Z472⟩,⟨Z1331,Z4927,Z1331,Z1331⟩,⟨Z2222,(R Z5494 u22 22),Z2222,Z2222⟩,⟨(R u121 Z2937 121),Z6562,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z644 u5 5),Z4154,(R (R Z7716 u44 44) u108 108),(R Z644 u5 5)⟩,⟨Z1503,Z5077,Z1503,Z1503⟩,⟨Z2421,(R Z5739 u56 56),Z2421,Z2421⟩,⟨Z3155,Z6744,Z3155,Z3155⟩⟩,⟨⟨(R u16 Z787 16),(R Z4358 u22 22),(R Z7851 u128 128),(R u16 Z787 16)⟩,⟨(R u16 Z1622 16),(R Z5188 u56 56),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2621,Z5964,Z2621,Z2621⟩,⟨Z3341,(R Z6906 u70 70),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z141,Z3649,(R Z7136 u128 128),Z141⟩,⟨(R Z1037 u88 88),Z4644,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u104 (R (R Z2058 u102 102) u103 103) 104),Z5416,(R u104 (R (R Z2058 u102 102) u103 103) 104),(R u104 (R (R Z2058 u102 102) u103 103) 104)⟩,⟨Z2790,Z6237,Z2790,Z2790⟩⟩,⟨⟨Z501,Z3873,Z7364,Z501⟩,⟨(R u91 Z1380 91),(R Z4960 u22 22),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2316 101),Z5541,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2953 57),(R (R Z6631 u44 44) u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z677,Z4192,(R (R (R Z7753 u44 44) u108 108) u128 128),Z677⟩,⟨Z1530,(R Z5094 u22 22),Z1530,Z1530⟩,⟨(R u57 Z2493 57),Z5774,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3194,Z6775,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z859 65),(R Z4408 u56 56),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1712,Z5251,Z1712,Z1712⟩,⟨Z2651,Z6013,Z2651,Z2651⟩,⟨Z3386,(R Z6928 u70 70),Z3386,Z3386⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40641 ok40641)
