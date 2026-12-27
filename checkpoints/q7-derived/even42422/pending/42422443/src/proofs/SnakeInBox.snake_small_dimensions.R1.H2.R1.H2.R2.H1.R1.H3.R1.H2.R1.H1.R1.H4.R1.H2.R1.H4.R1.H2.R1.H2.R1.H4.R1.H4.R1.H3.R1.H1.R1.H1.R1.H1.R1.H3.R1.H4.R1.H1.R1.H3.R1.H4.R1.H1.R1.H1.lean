import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s34766 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375481) (lf 9445777877827245113356) (lf 57349)) (node (lf 1369129474381430824) (lf 1117019164512288870) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14698569883) (lf 9297969747952281223198) (lf 14698569883) (lf 14698569883)) (node (lf 2023655) (lf 135799081664524) (lf 2023655) (lf 2023655))) (node (node (lf 112161729912970) (lf 954870333587488792) (lf 1044943972181000240) (lf 112161729912970)) (node (lf 1126004372998078618) (lf 109963243552820) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8657838161) (lf 9372080988917983051816) (lf 8657838161) (lf 8657838161)) (node (lf 141304358756543) (lf 127555362160688) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 33537051025421) (lf 1134999473396146216) (lf 1153042459476590660) (lf 33537051025421)) (node (lf 1459212463387459588) (lf 6862945483724127797272) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 128108608430249) (lf 9371954891426951331886) (lf 128108608430249) (lf 128108608430249)) (node (lf 3260685) (lf 1112518865231642718) (lf 3260685) (lf 3260685))) (node (node (lf 15503515811) (lf 1008913531800387648) (lf 15503515811) (lf 15503515811)) (node (lf 184724396580942) (lf 864786790262095900) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507192058031) (lf 1117010368754810966) (lf 132507192058031) (lf 132507192058031)) (node (lf 3293509) (lf 8781713103371979554824) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1335435) (lf 3539327) (lf 84667764539418) (lf 1335435)) (node (lf 16443187381) (lf 109961364504600) (lf 16443187381) (lf 16443187381)) (node (lf 12839492374438441811996) (lf 9298194927933650157598) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8389615723) (lf 990868891822161932) (lf 8389615723) (lf 8389615723))) (node (node (lf 12147957907) (lf 13423370268) (lf 1062971565098647600) (lf 12147957907)) (node (lf 68723839311917) (lf 1144019868133081152) (lf 68723839311917) (lf 68723839311917)) (node (lf 59930430971973) (lf 900825490133614636) (lf 59930430971973) (lf 59930430971973)) (node (lf 70926889590881) (lf 120958292295740) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 14966579351) (lf 131954482970668) (lf 1153030364848586822) (lf 14966579351)) (node (lf 8486466157489704943750) (lf 9150422813661565763608) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449976939) (lf 1144024268595511348) (lf 7449976939) (lf 7449976939)) (node (lf 3293467) (lf 693629112627183624) (lf 3293467) (lf 3293467))) (node (node (lf 12416524425) (lf 125357748936804) (lf 12416524425) (lf 12416524425)) (node (lf 6241820741) (lf 954865381221548060) (lf 6241820741) (lf 6241820741)) (node (lf 132507124990184) (lf 1144050658216755320) (lf 132507124990184) (lf 132507124990184)) (node (lf 3244369) (lf 76971183046668) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11208302727) (lf 95667175841838) (lf 1044919782925271066) (lf 11208302727)) (node (lf 2023591) (lf 837756401773658142) (lf 2023591) (lf 2023591)) (node (lf 69825364451359) (lf 7822257249148155150376) (lf 69825364451359) (lf 69825364451359)) (node (lf 68727732019293) (lf 135800021188634) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10268893319) (lf 109961767116830) (lf 990900775847247932) (lf 10268893319)) (node (lf 8523341871) (lf 1117010364996714582) (lf 8523341871) (lf 8523341871)) (node (lf 1892455) (lf 9371909854331165917228) (lf 1892455) (lf 1892455)) (node (lf 141304224751857) (lf 140749501890628) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 123158188507280) (lf 1116999921649516590) (lf 1062970465587003472) (lf 123158188507280)) (node (lf 1794253) (lf 8486529178191163850776) (lf 1794253) (lf 1794253)) (node (lf 1639378441399517228) (lf 8265105217603160948794) (lf 1639378441399517228) (lf 1639378441399517228)) (node (lf 3178801) (lf 1044909887320358920) (lf 3178801) (lf 3178801))) (node (node (lf 7315267629) (lf 1135023667417153620) (lf 7315267629) (lf 7315267629)) (node (lf 122609976533143) (lf 1026938369496236060) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056403) (lf 9150621013826612281444) (lf 2056403) (lf 2056403)) (node (lf 3342687) (lf 891789696731480076) (lf 3342687) (lf 3342687)))) (node (node (node (lf 756688309946753158) (lf 16107307147) (lf 122052099407920) (lf 756688309946753158)) (node (lf 16711622837) (lf 837764098355052588) (lf 16711622837) (lf 16711622837)) (node (lf 9371954918371161194702) (lf 8265096200508301541416) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304224653533) (lf 16576446512) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1515673) (lf 878297596123529256) (lf 990900775847247940) (lf 1515673)) (node (lf 70922862567473) (lf 837753097467166744) (lf 70922862567473) (lf 70922862567473)) (node (lf 9076870068535266164902) (lf 8486313017503677579310) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162371) (lf 127555362160720) (lf 3162371) (lf 3162371))) (node (node (lf 15369412777) (lf 109964250529850) (lf 9445732885811436437596) (lf 15369412777)) (node (lf 129757137707148) (lf 864783491727163420) (lf 129757137707148) (lf 129757137707148)) (node (lf 139104127393965) (lf 1117002671636545600) (lf 139104127393965) (lf 139104127393965)) (node (lf 3522871) (lf 891787498379329544) (lf 3522871) (lf 3522871))) (node (node (lf 909359) (lf 1117015862219309152) (lf 909359) (lf 909359)) (node (lf 1549304248956272724) (lf 138554572242972) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16980582645) (lf 98415418048520) (lf 16980582645) (lf 16980582645)) (node (lf 3244397) (lf 999876089399083020) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 155655) (lf 3473785) (lf 84666422263834) (lf 155655)) (node (lf 483379) (lf 136355549569144) (lf 483379) (lf 483379)) (node (lf 68725987057755) (lf 131954818400286) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658034745) (lf 98415686483980) (lf 8658034745) (lf 8658034745))) (node (node (lf 148439304617990) (lf 1035935126880305176) (lf 120952453726256) (lf 148439304617990)) (node (lf 35738222026781) (lf 864793392700719162) (lf 35738222026781) (lf 35738222026781)) (node (lf 17248821471) (lf 8412499018511429255212) (lf 17248821471) (lf 17248821471)) (node (lf 9445881521099734106334) (lf 130853897093168) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1279072875734867994) (lf 878297596391964716) (lf 1153043558988234820) (lf 1279072875734867994)) (node (lf 12027664488512300269574) (lf 9150341748868272947224) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136904835899593) (lf 1117024660661141550) (lf 136904835899593) (lf 136904835899593)) (node (lf 3211535) (lf 1153049056546455603) (lf 3211535) (lf 3211535))) (node (node (lf 8486285992611741450374) (lf 131954281373760) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 184724396580942) (lf 1135002771930857500) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203773452495) (lf 1135030264822464608) (lf 140203773452495) (lf 140203773452495)) (node (lf 3227975) (lf 693631312992616460) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597603) (lf 86870747275294) (lf 891797393312874522) (lf 1597603)) (node (lf 1515699) (lf 95667175669788) (lf 1515699) (lf 1515699)) (node (lf 139103322218701) (lf 8264916056523206393896) (lf 139103322218701) (lf 139103322218701)) (node (lf 17114833147) (lf 1112516660705427468) (lf 17114833147) (lf 17114833147))) (node (node (lf 12080840850) (lf 123154631229468) (lf 1071986461069115440) (lf 12080840850)) (node (lf 68723570810909) (lf 125357748519012) (lf 68723570810909) (lf 68723570810909)) (node (lf 13134604257418583777378) (lf 9150449846254446313516) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 14167680482238421467200) (lf 135805658841148) (lf 14167680482238421467200) (lf 14167680482238421467200))) (node (node (lf 12953313433) (lf 1144021519279570988) (lf 8781641079862801956934) (lf 12953313433)) (node (lf 127556839325832) (lf 131954818351128) (lf 127556839325832) (lf 127556839325832)) (node (lf 909419) (lf 1135039059573309492) (lf 909419) (lf 909419)) (node (lf 3440927) (lf 8117261021547782684680) (lf 3440927) (lf 3440927))) (node (node (lf 1044936279962468488) (lf 136352864755832) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16443482325) (lf 1135009369000722460) (lf 16443482325) (lf 16443482325)) (node (lf 958563) (lf 9150593983432754987092) (lf 958563) (lf 958563)) (node (lf 3195219) (lf 1062926485121531916) (lf 3195219) (lf 3195219)))) (node (node (node (lf 891803995751907463) (lf 107214867136570) (lf 8191345245313766752282) (lf 891803995751907463)) (node (lf 3825639465) (lf 131951999713310) (lf 3825639465) (lf 3825639465)) (node (lf 105785658228184424664121374) (lf 9371783751342576058408) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889361469) (lf 135800021352474) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 10671546503) (lf 1008893187278503966) (lf 122052099571772) (lf 10671546503)) (node (lf 12953575583) (lf 1135030261064368224) (lf 12953575583) (lf 12953575583)) (node (lf 108203214782563847118798886) (lf 9150593961442522431532) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304224686273) (lf 108859637760070) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 811043) (lf 837768496066019380) (lf 1062971565098647632) (lf 811043)) (node (lf 1794255) (lf 9298194924635115274264) (lf 1794255) (lf 1794255)) (node (lf 132507057873069) (lf 9298167921729048674362) (lf 132507057873069) (lf 132507057873069)) (node (lf 3326257) (lf 74771354583048) (lf 3326257) (lf 3326257))) (node (node (lf 33538393350157) (lf 1035945575126450262) (lf 33538393350157) (lf 33538393350157)) (node (lf 1108007568553853078) (lf 1035951066443415580) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1728691) (lf 1135043461646352504) (lf 1728691) (lf 1728691)) (node (lf 3391845) (lf 1044912086343778316) (lf 3391845) (lf 3391845)))) (node (node (node (lf 900812294652559497) (lf 138548129915004) (lf 140746078781488) (lf 900812294652559497)) (node (lf 12416524441) (lf 1008900884195442732) (lf 12416524441) (lf 12416524441)) (node (lf 9371954918370892693662) (lf 8486511172588747358248) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 1153060609606975708) (lf 5369126960) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 50029859676187) (lf 864783491928686632) (lf 1071965570347876420) (lf 50029859676187)) (node (lf 11806492703664705568816) (lf 1026904284635299864) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 57731273498665) (lf 1080966176827719726) (lf 57731273498665) (lf 57731273498665)) (node (lf 3326211) (lf 129750358917200) (lf 3326211) (lf 3326211))) (node (node (lf 125356406538402) (lf 1026922978950807610) (lf 9445804943405474496604) (lf 125356406538402)) (node (lf 7449747535) (lf 1035920280117379100) (lf 7449747535) (lf 7449747535)) (node (lf 9298240007368015970476) (lf 8486511185782886891584) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3522875) (lf 990866690986868744) (lf 3522875) (lf 3522875))) (node (node (lf 130854635823270) (lf 1144037459983581280) (lf 130854635823270) (lf 130854635823270)) (node (lf 6241869907) (lf 1144052852273938460) (lf 6241869907) (lf 6241869907)) (node (lf 16980549861) (lf 74774777298952) (lf 16980549861) (lf 16980549861)) (node (lf 3162479) (lf 1152998479011381260) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 548883) (lf 3375485) (lf 990876586591256602) (lf 548883)) (node (lf 1532083) (lf 139654084452478) (lf 1532083) (lf 1532083)) (node (lf 68725987057749) (lf 8412724190796216795166) (lf 68725987057749) (lf 68725987057749)) (node (lf 141303956185273) (lf 891811141905858572) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 9731932296) (lf 86870746972188) (lf 130849266335792) (lf 9731932296)) (node (lf 68723570860085) (lf 131953878761530) (lf 68723570860085) (lf 68723570860085)) (node (lf 7181475939) (lf 900818893063749676) (lf 7181475939) (lf 7181475939)) (node (lf 9408965512754617893054) (lf 140754065293360) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 4228112411) (lf 878307491996762156) (lf 1071986461069115460) (lf 4228112411)) (node (lf 127008023060679) (lf 7896017195049270280216) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789159081) (lf 1080966177230372916) (lf 132506789159081) (lf 132506789159081)) (node (lf 3326223) (lf 630578718649188360) (lf 3326223) (lf 3326223))) (node (node (lf 57728186064937) (lf 1135012668542779456) (lf 57728186064937) (lf 57728186064937)) (node (lf 102157552558725185994768402) (lf 963869282075574300) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8855513644349823500462) (lf 1117018065336205412) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3162443) (lf 8191048000041778364428) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630618117) (lf 13087408156) (lf 1062934181703090202) (lf 4630618117)) (node (lf 2023609) (lf 13422952476) (lf 2023609) (lf 2023609)) (node (lf 1135030266232520908) (lf 8264925063722461151272) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 17114816747) (lf 1112518859728715788) (lf 17114816747) (lf 17114816747))) (node (node (lf 14228553880) (lf 136348770959388) (lf 5369266236) (lf 14228553880)) (node (lf 4362592315) (lf 138551888052348) (lf 4362592315) (lf 4362592315)) (node (lf 130307766132963) (lf 1008916279237279788) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304359002353) (lf 5369266227) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 15101075615) (lf 878307492130979886) (lf 8781650087062056714310) (lf 15101075615)) (node (lf 745551) (lf 8265096191712208519192) (lf 745551) (lf 745551)) (node (lf 16846266603) (lf 9298023806540972556346) (lf 16846266603) (lf 16846266603)) (node (lf 3424553) (lf 8781343808202534502408) (lf 3424553) (lf 3424553))) (node (node (lf 1342104577880981538) (lf 139651399639166) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 6376054855) (lf 1116998268757737500) (lf 6376054855) (lf 6376054855)) (node (lf 2056437) (lf 9150621011627589025888) (lf 2056437) (lf 2056437)) (node (lf 3195229) (lf 891789696731414540) (lf 3195229) (lf 3195229)))) (node (node (node (lf 1188972292462395396) (lf 13423370384) (lf 9445723842328297963546) (lf 1188972292462395396)) (node (lf 4362543129) (lf 109962438246440) (lf 4362543129) (lf 4362543129)) (node (lf 140202833862871) (lf 9298023796645367906344) (lf 140202833862871) (lf 140202833862871)) (node (lf 114852675792889672658419772) (lf 1112511164086730778) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1253401) (lf 1116999920575774750) (lf 140746078945340) (lf 1253401)) (node (lf 17114325179) (lf 136355549151352) (lf 17114325179) (lf 17114325179)) (node (lf 131407277777095) (lf 9150611975841031946284) (lf 131407277777095) (lf 131407277777095)) (node (lf 141303956119745) (lf 1112516664597741638) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 11611218083) (lf 131953476067380) (lf 1071984262045827152) (lf 11611218083)) (node (lf 1925315) (lf 963857187447488540) (lf 1925315) (lf 1925315)) (node (lf 132507057823949) (lf 1117024661466447930) (lf 132507057823949) (lf 132507057823949)) (node (lf 3473717) (lf 999873890375663624) (lf 3473717) (lf 3473717))) (node (node (lf 15906218125) (lf 1144031962425442390) (lf 15906218125) (lf 15906218125)) (node (lf 5839167513) (lf 1144037459110920220) (lf 5839167513) (lf 5839167513)) (node (lf 8121131109) (lf 806221308240166920) (lf 8121131109) (lf 8121131109)) (node (lf 3359079) (lf 891789697402585100) (lf 3359079) (lf 3359079)))) (node (node (node (lf 147336437276676) (lf 83572212072472) (lf 122052099473456) (lf 147336437276676)) (node (lf 1531963) (lf 1144008873016803372) (lf 1531963) (lf 1531963)) (node (lf 53332690051153) (lf 9371954888128416448552) (lf 53332690051153) (lf 53332690051153)) (node (lf 2089087) (lf 120952453488688) (lf 2089087) (lf 2089087))) (node (node (lf 10404368998033204142098) (lf 1008913530189774888) (lf 127550328799300) (lf 10404368998033204142098)) (node (lf 1597507) (lf 6198817661073102192664) (lf 1597507) (lf 1597507)) (node (lf 132506789404901) (lf 1008916279371497518) (lf 132506789404901) (lf 132506789404901)) (node (lf 3178761) (lf 140746078945331) (lf 3178761) (lf 3178761))) (node (node (lf 3154452519) (lf 1135014320964337722) (lf 9445804944504986124382) (lf 3154452519)) (node (lf 647239) (lf 837764092583575580) (lf 647239) (lf 647239)) (node (lf 69826438291503) (lf 9371954901322555981888) (lf 69826438291503) (lf 69826438291503)) (node (lf 3408193) (lf 1071931485487497224) (lf 3408193) (lf 3408193))) (node (node (lf 26941189365801) (lf 131956697751652) (lf 26941189365801) (lf 26941189365801)) (node (lf 8255135771) (lf 7895981169550786134046) (lf 8255135771) (lf 8255135771)) (node (lf 16443416757) (lf 1062947927477813256) (lf 16443416757) (lf 16443416757)) (node (lf 3342703) (lf 8781641047976964751372) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 1071941381091885082) (lf 1204359)) (node (lf 11363716799950966136882) (lf 1144050657881211000) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12839492374438441861204) (lf 9298167906335885885470) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1121531563521933496) (lf 98415686582284) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1728659) (lf 102263909990428) (lf 1062970465587003440) (lf 1728659)) (node (lf 35738221977645) (lf 1008911879311720512) (lf 35738221977645) (lf 35738221977645)) (node (lf 8634112179769926238370) (lf 7084387488397454164012) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023841345) (lf 12013142076) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 10551960982613777399830) (lf 1026915282369413164) (lf 999907975236288582) (lf 10551960982613777399830)) (node (lf 8486466157489772093634) (lf 7896044216647034552344) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8855486620552901755048) (lf 1080969475765305396) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3490073) (lf 8190984947447971807240) (lf 3490073) (lf 3490073))) (node (node (lf 10920940896786848227336) (lf 116561655914580) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 8043744303020015894674) (lf 1116991671687872540) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192107241) (lf 1117019164847833190) (lf 132507192107241) (lf 132507192107241)) (node (lf 3293515) (lf 9445426597056309575692) (lf 3293515) (lf 3293515)))) (node (node (node (lf 188423) (lf 107213659177000) (lf 8191246166121964421146) (lf 188423)) (node (lf 1564839) (lf 16107307036) (lf 1564839) (lf 1564839)) (node (lf 69825498701915) (lf 8486313014205142695976) (lf 69825498701915) (lf 69825498701915)) (node (lf 16846119099) (lf 1153057303689166860) (lf 16846119099) (lf 16846119099))) (node (node (lf 2080563207) (lf 139647305891868) (lf 129749620391996) (lf 2080563207)) (node (lf 4228341807) (lf 1135023663994601556) (lf 4228341807) (lf 4228341807)) (node (lf 15906709733) (lf 1117002670294368300) (lf 15906709733) (lf 15906709733)) (node (lf 141304358969569) (lf 122057803939908) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 15101075601) (lf 131953073414190) (lf 9445795924111591833670) (lf 15101075601)) (node (lf 876635) (lf 8412724187497681911832) (lf 876635) (lf 876635)) (node (lf 68726792478821) (lf 1135017069743407162) (lf 68726792478821) (lf 68726792478821)) (node (lf 3195179) (lf 891787497708060680) (lf 3195179) (lf 3195179))) (node (node (lf 1342130966965370914) (lf 1026937272601968724) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 52232641372183) (lf 136352864600092) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056439) (lf 9298276029010826690656) (lf 2056439) (lf 2056439)) (node (lf 3342685) (lf 1044912086343712780) (lf 3342685) (lf 3342685)))) (node (node (node (lf 92919001391241) (lf 123154967126112) (lf 4563894320) (lf 92919001391241)) (node (lf 8120639513) (lf 1134999474738790440) (lf 8120639513) (lf 8120639513)) (node (lf 140202699612375) (lf 131954818482216) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304224768221) (lf 4026949680) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 1253527) (lf 1144021518340046878) (lf 1071977664975962172) (lf 1253527)) (node (lf 9371810785588751483038) (lf 1144050654458658936) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 131407143297191) (lf 9298276000423524368428) (lf 131407143297191) (lf 131407143297191)) (node (lf 9482770506747171569856) (lf 122052099571763) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 15369347235) (lf 1144021519816441908) (lf 1153052355081388112) (lf 15369347235)) (node (lf 8634058124478226382986) (lf 1134993975837704220) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 132507057627309) (lf 1008916280579457088) (lf 132507057627309) (lf 132507057627309)) (node (lf 3408183) (lf 74772159954952) (lf 3408183) (lf 3408183))) (node (node (lf 7449485359) (lf 1035951072684589152) (lf 7449485359) (lf 7449485359)) (node (lf 8120967253) (lf 131956831207452) (lf 8120967253) (lf 8120967253)) (node (lf 8389566517) (lf 98415417884680) (lf 8389566517) (lf 8389566517)) (node (lf 3539303) (lf 8707754992490189996044) (lf 3539303) (lf 3539303)))) (node (node (node (lf 112711552868493) (lf 878296495538143256) (lf 140746078847024) (lf 112711552868493)) (node (lf 94905178124558541550665754) (lf 1116988374764159022) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 70925010329681) (lf 9150620980841263448104) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304358985967) (lf 122052099334192) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 981871590588432522) (lf 131954482937896) (lf 999920069864292420) (lf 981871590588432522)) (node (lf 1630403) (lf 8412426949922274918424) (lf 1630403) (lf 1630403)) (node (lf 132506789404873) (lf 8486511175887282241582) (lf 132506789404873) (lf 132506789404873)) (node (lf 3326217) (lf 1112511168515915868) (lf 3326217) (lf 3326217))) (node (node (lf 11745435815) (lf 109964250579008) (lf 11745435815) (lf 11745435815)) (node (lf 14966972615) (lf 131952938418204) (lf 14966972615) (lf 14966972615)) (node (lf 13503584176538181550126) (lf 1144046259633373248) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3178821) (lf 8707863076682223829000) (lf 3178821) (lf 3178821))) (node (node (lf 11215908654132681343016) (lf 1135032463510175844) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14832853147) (lf 8264952079822667284510) (lf 14832853147) (lf 14832853147)) (node (lf 974951) (lf 806229005090111500) (lf 974951) (lf 974951)) (node (lf 3424627) (lf 8781650055176219508748) (lf 3424627) (lf 3424627)))))) (node (node (node (node (node (lf 155653) (lf 3408249) (lf 8781713105571002810380) (lf 155653)) (node (lf 1369129474381414440) (lf 1135033563021803622) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 16846119067) (lf 8264979101420431556638) (lf 16846119067) (lf 16846119067)) (node (lf 2023639) (lf 98415686418444) (lf 2023639) (lf 2023639))) (node (node (lf 3154370567) (lf 963877532842246168) (lf 1062958370958917680) (lf 3154370567)) (node (lf 137451504287898) (lf 1008905282241953844) (lf 137451504287898) (lf 137451504287898)) (node (lf 12987084341976450695248) (lf 6862972516317008347180) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 140204578824415) (lf 129754385449008) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 51129237069837) (lf 1135014319756378152) (lf 1044957166320730180) (lf 51129237069837)) (node (lf 1459221259480481796) (lf 8264898033328603856920) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136905372803301) (lf 8486529190285791756334) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293453) (lf 1153057309192093790) (lf 3293453) (lf 3293453))) (node (node (lf 11745419399) (lf 1026926277485690944) (lf 11745419399) (lf 11745419399)) (node (lf 184724396580942) (lf 109962840096796) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203907735759) (lf 1144031966519083094) (lf 140203907735759) (lf 140203907735759)) (node (lf 3342661) (lf 9445795890026731372552) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597579) (lf 3211649) (lf 990876586591354906) (lf 1597579)) (node (lf 2007221) (lf 131951597060120) (lf 2007221) (lf 2007221)) (node (lf 123709890978005) (lf 9298275992726942973982) (lf 123709890978005) (lf 123709890978005)) (node (lf 8389615675) (lf 1112510063635562508) (lf 8389615675) (lf 8389615675))) (node (node (lf 14295441555) (lf 116561319460892) (lf 1071978764487606320) (lf 14295441555)) (node (lf 68723839311901) (lf 116561655496788) (lf 68723839311901) (lf 68723839311901)) (node (lf 64328477483077) (lf 8265006130714777223212) (lf 64328477483077) (lf 64328477483077)) (node (lf 70926889590849) (lf 135804450734140) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 14966841503) (lf 1116999921515298860) (lf 8191345269503022563398) (lf 14966841503)) (node (lf 128106595147913) (lf 9297996766251510611992) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315742819) (lf 9298167918430513791028) (lf 7315742819) (lf 7315742819)) (node (lf 3375389) (lf 693629113432489992) (lf 3375389) (lf 3375389))) (node (node (lf 15637881001) (lf 126457260564582) (lf 15637881001) (lf 15637881001)) (node (lf 7852433477) (lf 1008908577555300380) (lf 7852433477) (lf 7852433477)) (node (lf 140753663541484) (lf 1144052857240010876) (lf 140753663541484) (lf 140753663541484)) (node (lf 3260753) (lf 990868890009862156) (lf 3260753) (lf 3260753)))) (node (node (node (lf 13355786375) (lf 107214061830190) (lf 1062934181703188506) (lf 13355786375)) (node (lf 9076653869361316282518) (lf 954849992085504030) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825364418591) (lf 8264979106917989695528) (lf 69825364418591) (lf 69825364418591)) (node (lf 68727732019261) (lf 98416625942554) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14429659287) (lf 109964250300446) (lf 1044943972181000252) (lf 14429659287)) (node (lf 8523341855) (lf 1144031962760986710) (lf 8523341855) (lf 8523341855)) (node (lf 57731273482311) (lf 8412724198492798189612) (lf 57731273482311) (lf 57731273482311)) (node (lf 141304224751841) (lf 140754065293380) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1008911880251703440) (lf 1135002772938129454) (lf 1071977664975962192) (lf 1008911880251703440)) (node (lf 1925325) (lf 9150611964845915668504) (lf 1925325) (lf 1925325)) (node (lf 13429788191944845590572) (lf 8412724206189379584058) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3211569) (lf 1062924286098276360) (lf 3211569) (lf 3211569))) (node (node (lf 4094009357) (lf 1008923973604081750) (lf 4094009357) (lf 4094009357)) (node (lf 1108007568553951430) (lf 1135024762163740700) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056371) (lf 1117024664285020260) (lf 2056371) (lf 2056371)) (node (lf 3440993) (lf 76971183210508) (lf 3440993) (lf 3440993)))) (node (node (node (lf 900803498022609030) (lf 16107724944) (lf 127550328635440) (lf 900803498022609030)) (node (lf 12953526441) (lf 864785696119324716) (lf 12953526441) (lf 12953526441)) (node (lf 8265145767599913156766) (lf 9150539916047970631720) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 139104664527069) (lf 108856349188144) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12416393353) (lf 878300894658461736) (lf 999907975236206660) (lf 12416393353)) (node (lf 11806208975238779568176) (lf 109961363554328) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 9076870067985174806694) (lf 900822191732899886) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227907) (lf 135805256138832) (lf 3227907) (lf 3227907))) (node (node (lf 15369412781) (lf 954865384912748602) (lf 8707908158857985982556) (lf 15369412781)) (node (lf 1695823) (lf 109962437394460) (lf 1695823) (lf 1695823)) (node (lf 9298240007368016167116) (lf 1135017070146060352) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3359035) (lf 8560181037701221892104) (lf 3359035) (lf 3359035))) (node (node (lf 7449468967) (lf 1117015865977405536) (lf 7449468967) (lf 7449468967)) (node (lf 1549291054145634328) (lf 139654083887132) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16712114405) (lf 891811141637423112) (lf 16712114405) (lf 16712114405)) (node (lf 3260781) (lf 1044912086343876620) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 286727) (lf 3539321) (lf 84666959134746) (lf 286727)) (node (lf 417827) (lf 138554572365948) (lf 417827) (lf 417827)) (node (lf 53332555816989) (lf 1144024267119116318) (lf 53332555816989) (lf 53332555816989)) (node (lf 113643749955258445950943288) (lf 76973800456204) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 148439304618014) (lf 131954482806808) (lf 122052099571760) (lf 148439304618014)) (node (lf 68723839311931) (lf 109963646206010) (lf 68723839311931) (lf 68723839311931)) (node (lf 17248821469) (lf 9150368781461153497132) (lf 17248821469) (lf 17248821469)) (node (lf 9445881521099734106302) (lf 140746078707760) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1279072875734867980) (lf 810742500255236140) (lf 1062977062656868420) (lf 1279072875734867980)) (node (lf 12027736546106338197510) (lf 1080958478769815576) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136904835899561) (lf 7084387492795500675124) (lf 136904835899561) (lf 136904835899561)) (node (lf 3244303) (lf 1153049056546578536) (lf 3244303) (lf 3244303))) (node (node (lf 1384489) (lf 131954483134528) (lf 1384489) (lf 1384489)) (node (lf 22549364817) (lf 837768490630152220) (lf 22549364817) (lf 22549364817)) (node (lf 140203773452463) (lf 1144037464077221984) (lf 140203773452463) (lf 140203773452463)) (node (lf 3260743) (lf 7305604284502109274124) (lf 3260743) (lf 3260743)))) (node (node (node (lf 873787397950750854) (lf 83572548526104) (lf 84667764604954) (lf 873787397950750854)) (node (lf 1564857) (lf 98965710602268) (lf 1564857) (lf 1564857)) (node (lf 9298167940976811344076) (lf 8412490009113151242280) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16980599019) (lf 1062926485121556492) (lf 16980599019) (lf 16980599019))) (node (node (lf 14228324498) (lf 123158389325852) (lf 1153051255569743920) (lf 14228324498)) (node (lf 68723570745373) (lf 126457260146790) (lf 68723570745373) (lf 68723570745373)) (node (lf 13134568226422340206660) (lf 9298023798844391161900) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 14167680482238421270592) (lf 140746078781491) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 15100797081) (lf 837765197531136046) (lf 9445723866517553774662) (lf 15100797081)) (node (lf 127556839325832) (lf 1117002668952191000) (lf 127556839325832) (lf 127556839325832)) (node (lf 1007723) (lf 9298276004821570879540) (lf 1007723) (lf 1007723)) (node (lf 3490079) (lf 8191047997842755108872) (lf 3490079) (lf 3490079))) (node (node (lf 3959808045) (lf 136352865214584) (lf 3959808045) (lf 3959808045)) (node (lf 134155184283858) (lf 109964048203804) (lf 134155184283858) (lf 134155184283858)) (node (lf 1007715) (lf 9150593984532266614870) (lf 1007715) (lf 1007715)) (node (lf 3227993) (lf 1071933684510490636) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1122313) (lf 105562781081664) (lf 8560280126788628873242) (lf 1122313)) (node (lf 3825639449) (lf 1116979578671136798) (lf 3825639449) (lf 3825639449)) (node (lf 123710025195735) (lf 8265006128515753967656) (lf 123710025195735) (lf 123710025195735)) (node (lf 68727329366109) (lf 98416626106394) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429708439) (lf 1008913529518686238) (lf 127550328799292) (lf 14429708439)) (node (lf 17114341567) (lf 1144037460319125600) (lf 17114341567) (lf 17114341567)) (node (lf 108203214755541699262988326) (lf 9298167914032467279916) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141304224555201) (lf 135802974240838) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1368227) (lf 878307492533633076) (lf 1071978764487606352) (lf 1368227)) (node (lf 1925327) (lf 1135039057694261272) (lf 1925327) (lf 1925327)) (node (lf 130307900350637) (lf 9371954898024021098554) (lf 130307900350637) (lf 130307900350637)) (node (lf 3375413) (lf 891787497708158984) (lf 3375413) (lf 3375413))) (node (node (lf 59927477755949) (lf 131955758227542) (lf 59927477755949) (lf 59927477755949)) (node (lf 9076798001593970114710) (lf 131956428505116) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9224480056518695862450) (lf 1144050660901109880) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 3424613) (lf 1062926485121695756) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1155211) (lf 138551552508028) (lf 108856349327408) (lf 1155211)) (node (lf 16711622825) (lf 131952939237420) (lf 16711622825) (lf 16711622825)) (node (lf 9371950412022486253726) (lf 1080987067146305576) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 1153060609606910172) (lf 12013142064) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 50031738724379) (lf 878307491728326696) (lf 1153030364848504900) (lf 50031738724379)) (node (lf 17248559295) (lf 1035911484024258584) (lf 17248559295) (lf 17248559295)) (node (lf 66527500754985) (lf 9150422825756193669166) (lf 66527500754985) (lf 66527500754985)) (node (lf 3514795) (lf 135805524607056) (lf 3514795) (lf 3514795))) (node (node (lf 125356406571170) (lf 131954483085370) (lf 8707908159957497610334) (lf 125356406571170)) (node (lf 663631) (lf 131952669949980) (lf 663631) (lf 663631)) (node (lf 9298226494919463764140) (lf 1080987068756918336) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3178813) (lf 999873890375827464) (lf 3178813) (lf 3178813))) (node (node (lf 15973343398) (lf 1144037463741677664) (lf 15973343398) (lf 15973343398)) (node (lf 8255152219) (lf 7822176178857304195102) (lf 8255152219) (lf 8255152219)) (node (lf 16980549845) (lf 1112510063367127048) (lf 16980549845) (lf 16980549845)) (node (lf 3211631) (lf 8191345237617185357836) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 548899) (lf 3391869) (lf 999883785980215322) (lf 548899)) (node (lf 1466531) (lf 1135043454868357240) (lf 1466531) (lf 1466531)) (node (lf 53332555767837) (lf 8486511167091189219358) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153058410315284712) (lf 891789700019830796) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 5570224147) (lf 92368305192988) (lf 140746078945328) (lf 5570224147)) (node (lf 33539064438813) (lf 1116994971833925690) (lf 33539064438813) (lf 33539064438813)) (node (lf 15504023779) (lf 8264952087519248678956) (lf 15504023779) (lf 15504023779)) (node (lf 2105473) (lf 16576446524) (lf 2105473) (lf 2105473))) (node (node (lf 6375596059) (lf 109962706640940) (lf 1153051255569743940) (lf 6375596059)) (node (lf 118210990497927) (lf 8412526029114077249560) (lf 118210990497927) (lf 118210990497927)) (node (lf 136904835670185) (lf 9150422829054728552500) (lf 136904835670185) (lf 136904835670185)) (node (lf 3375385) (lf 630578719186059272) (lf 3375385) (lf 3375385))) (node (node (lf 57727649128457) (lf 1135014321366990912) (lf 57727649128457) (lf 57727649128457)) (node (lf 14430150867) (lf 1008905279020367900) (lf 14430150867) (lf 14430150867)) (node (lf 9372026984762365821102) (lf 1135032463845720164) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 3195211) (lf 8559982881516640485388) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1105927) (lf 86871083409438) (lf 1071941381092048922) (lf 1105927)) (node (lf 1564851) (lf 116557896908828) (lf 1564851) (lf 1564851)) (node (lf 1135028616763703500) (lf 9150368779262130241576) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 17114816731) (lf 1071933684510515212) (lf 17114816731) (lf 17114816731))) (node (node (lf 1237015) (lf 136352529055772) (lf 120952453627964) (lf 1237015)) (node (lf 4362592303) (lf 139651399680126) (lf 4362592303) (lf 4362592303)) (node (lf 15638241507) (lf 1026930677746794540) (lf 15638241507) (lf 15638241507)) (node (lf 141304359002337) (lf 12013142084) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 12953264273) (lf 109964250431534) (lf 9445732873716808532038) (lf 12953264273)) (node (lf 876623) (lf 9150539907251877609496) (lf 876623) (lf 876623)) (node (lf 16040943843) (lf 1008916280176803898) (lf 16040943843) (lf 16040943843)) (node (lf 3457321) (lf 9445426594857286320136) (lf 3457321) (lf 3457321))) (node (node (lf 1342130966160048162) (lf 139651400097918) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 5839052823) (lf 1135012667535654940) (lf 5839052823) (lf 5839052823)) (node (lf 2007267) (lf 1117024664016584800) (lf 2007267) (lf 2007267)) (node (lf 3244381) (lf 76971183144972) (lf 3244381) (lf 3244381)))) (node (node (node (lf 1188972293469052934) (lf 116557897359444) (lf 8781650062872800903194) (lf 1188972293469052934)) (node (lf 8120705081) (lf 1008898685172187176) (lf 8120705081) (lf 8120705081)) (node (lf 123710025162911) (lf 9371810772940340330536) (lf 123710025162911) (lf 123710025162911)) (node (lf 114852675792889672658288700) (lf 1112516661644951578) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1677910025) (lf 1134993976845107230) (lf 999920069864292412) (lf 1677910025)) (node (lf 12819226783) (lf 138554572406908) (lf 12819226783) (lf 12819226783)) (node (lf 131407277777063) (lf 1117024660526923820) (lf 131407277777063) (lf 131407277777063)) (node (lf 141303419248833) (lf 120952453726259) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 12148088995) (lf 131954483036212) (lf 1153049056546455632) (lf 12148088995)) (node (lf 1925339) (lf 1008893184392282140) (lf 1925339) (lf 1925339)) (node (lf 132507057823917) (lf 1135039059975962682) (lf 132507057823917) (lf 132507057823917)) (node (lf 3506485) (lf 1062924286098374664) (lf 3506485) (lf 3506485))) (node (node (lf 15839109260) (lf 1144031966183538774) (lf 15839109260) (lf 15839109260)) (node (lf 8120967255) (lf 1035953265466703900) (lf 8120967255) (lf 8120967255)) (node (lf 8121131061) (lf 806229004821676040) (lf 8121131061) (lf 8121131061)) (node (lf 3408231) (lf 8117459182130410602508) (lf 3408231) (lf 3408231)))) (node (node (node (lf 147337511018500) (lf 107212584484888) (lf 127550328700976) (lf 147337511018500)) (node (lf 4094124059) (lf 109962840899630) (lf 4094124059) (lf 4094124059)) (node (lf 70925010329693) (lf 1080989266169593896) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023726687) (lf 120958292295728) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 10404369013426366930962) (lf 1026913083346157608) (lf 129749620490308) (lf 10404369013426366930962)) (node (lf 565315) (lf 6641539518842936737816) (lf 565315) (lf 565315)) (node (lf 136904835916005) (lf 131954818531374) (lf 136904835916005) (lf 136904835916005)) (node (lf 3211529) (lf 140749501890640) (lf 3211529) (lf 3211529))) (node (node (lf 6912548903) (lf 1144016569262653498) (lf 9445795942803289505896) (lf 6912548903)) (node (lf 7449862223) (lf 864785690750451740) (lf 7449862223) (lf 7449862223)) (node (lf 13503584176538450182222) (lf 1080989267780206656) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3440961) (lf 1152996279988125704) (lf 3440961) (lf 3440961))) (node (node (lf 35737416622125) (lf 1117018061242564708) (lf 35737416622125) (lf 35737416622125)) (node (lf 14967087323) (lf 8264916051025648255006) (lf 14967087323) (lf 14967087323)) (node (lf 9298276040562678857908) (lf 1071931485487259656) (lf 9298276040562678857908) (lf 9298276040562678857908)) (node (lf 3482023) (lf 9445723834631716569100) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1153006175592513562) (lf 1335431)) (node (lf 11363716799950966136882) (lf 1144052853146370172) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12839366271999406669852) (lf 9371954882630858309662) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1153058410315186360) (lf 76973800554508) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10403111059) (lf 105562444922908) (lf 1071977664975962160) (lf 10403111059)) (node (lf 35738221977629) (lf 131954281414720) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876069) (lf 900822191598682156) (lf 1876069) (lf 1876069)) (node (lf 70927023808609) (lf 7986610236) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 10671579287) (lf 1026927928967725100) (lf 1044943972181082182) (lf 10671579287)) (node (lf 7896134315035445444742) (lf 8264979098121896673304) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9150634525732254580904) (lf 9298023803242437673012) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3162395) (lf 8559919828922833928200) (lf 3162395) (lf 3162395))) (node (node (lf 11342766217) (lf 117661167542358) (lf 11342766217) (lf 11342766217)) (node (lf 1744981) (lf 1135006070465789980) (lf 1744981) (lf 1744981)) (node (lf 141303419363565) (lf 136355549610104) (lf 141303419363565) (lf 141303419363565)) (node (lf 3342667) (lf 76969840869388) (lf 3342667) (lf 3342667)))) (node (node (node (lf 319495) (lf 94567664803884) (lf 8781541976481743814682) (lf 319495)) (node (lf 1564823) (lf 136349106503708) (lf 1564823) (lf 1564823)) (node (lf 69825498701911) (lf 9150395800859894513704) (lf 69825498701911) (lf 69825498701911)) (node (lf 9372081034554964132026) (lf 84665818284058) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 5838725143) (lf 139651063988252) (lf 130849266237500) (lf 5838725143)) (node (lf 4228341791) (lf 1144030863249358932) (lf 4228341791) (lf 4228341791)) (node (lf 16443580645) (lf 1135017068803883052) (lf 16443580645) (lf 16443580645)) (node (lf 141304358969537) (lf 129754385449028) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 105563720712336) (lf 131953072824366) (lf 9445804931310846591046) (lf 105563720712336)) (node (lf 1486246157188972610) (lf 8486511163792654336024) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 68726792429613) (lf 1144024268998164538) (lf 68726792429613) (lf 68726792429613)) (node (lf 3244331) (lf 74772159791112) (lf 3244331) (lf 3244331))) (node (node (lf 1417261) (lf 1035944475614822484) (lf 1417261) (lf 1417261)) (node (lf 122609976631495) (lf 138551887888412) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023651) (lf 9372063005305799114848) (lf 2023651) (lf 2023651)) (node (lf 3162463) (lf 1062926485121630220) (lf 3162463) (lf 3162463)))) (node (node (node (lf 110511187435657) (lf 123158389719136) (lf 108856349261872) (lf 110511187435657)) (node (lf 12953526453) (lf 1144006673993547816) (lf 12953526453) (lf 12953526453)) (node (lf 140202699612319) (lf 1117002670025932840) (lf 140202699612319) (lf 140202699612319)) (node (lf 139105067180253) (lf 12012978224) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10268893321) (lf 774711504212951080) (lf 1062971565098647612) (lf 10268893321)) (node (lf 1581121) (lf 1144052853481914492) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266394310) (lf 9372062976718496792620) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 9482770506746634698944) (lf 122057803939920) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 15369412771) (lf 864793392365174842) (lf 8560289170271767347292) (lf 15369412771)) (node (lf 15906611405) (lf 1144001175226662940) (lf 15906611405) (lf 15906611405)) (node (lf 139104127590605) (lf 1026930679088971840) (lf 139104127590605) (lf 139104127590605)) (node (lf 3424567) (lf 999873890375729160) (lf 3424567) (lf 3424567))) (node (node (lf 3288719399) (lf 131956428857440) (lf 3288719399) (lf 3288719399)) (node (lf 6510256153) (lf 1117019159478976540) (lf 6510256153) (lf 6510256153)) (node (lf 7852564565) (lf 74774777036808) (lf 7852564565) (lf 7852564565)) (node (lf 3228009) (lf 8781541968785162420236) (lf 3228009) (lf 3228009)))) (node (node (node (lf 94567664820362) (lf 878304192119652376) (lf 108857020432432) (lf 94567664820362)) (node (lf 138001528610971) (lf 1144009972528431150) (lf 138001528610971) (lf 138001528610971)) (node (lf 6510321745) (lf 1117024660258488360) (lf 6510321745) (lf 6510321745)) (node (lf 141304358985951) (lf 122057803939888) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 981886983952621706) (lf 1116985074618228776) (lf 1044956066809086020) (lf 981886983952621706)) (node (lf 1728707) (lf 8486213926217247342616) (lf 1728707) (lf 1728707)) (node (lf 132506789404841) (lf 1080987067548958766) (lf 132506789404841) (lf 132506789404841)) (node (lf 3178765) (lf 1112518865097424988) (lf 3178765) (lf 3178765))) (node (node (lf 11342766215) (lf 954870336271843392) (lf 11342766215) (lf 11342766215)) (node (lf 16040714439) (lf 1116987273641295900) (lf 16040714439) (lf 16040714439)) (node (lf 140203907735787) (lf 1144030867007455316) (lf 140203907735787) (lf 140203907735787)) (node (lf 3195205) (lf 8781650052977196253192) (lf 3195205) (lf 3195205))) (node (node (lf 11215908654132681343016) (lf 1144039659006836836) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14967070931) (lf 8412526032412612132894) (lf 14967070931) (lf 14967070931)) (node (lf 974935) (lf 1112473779751305228) (lf 974935) (lf 974935)) (node (lf 3473779) (lf 9445732841830971326476) (lf 3473779) (lf 3473779)))))) (node (node (node (node (node (lf 286725) (lf 3424633) (lf 9445795892225754628108) (lf 286725)) (node (lf 1466419) (lf 1144040762276560998) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675162) (lf 8412553054010376405022) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2039929) (lf 135799081762828) (lf 2039929) (lf 2039929))) (node (node (lf 148437157003270) (lf 1008913529116033048) (lf 1071965570347876400) (lf 148437157003270)) (node (lf 35738222026805) (lf 131953476108340) (lf 35738222026805) (lf 35738222026805)) (node (lf 141302345490653) (lf 900815594528817196) (lf 141302345490653) (lf 141302345490653)) (node (lf 140204578824383) (lf 135805524607024) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 51131384569883) (lf 1144021519011135528) (lf 1062971565098647620) (lf 51131384569883)) (node (lf 1630279) (lf 8486258962213521129496) (lf 1630279) (lf 1630279)) (node (lf 132506789388489) (lf 9150620984139798331438) (lf 132506789388489) (lf 132506789388489)) (node (lf 3326221) (lf 1062977067421630568) (lf 3326221) (lf 3326221))) (node (node (lf 15503581351) (lf 1026927930309902400) (lf 15503581351) (lf 15503581351)) (node (lf 22549241934) (lf 1008901980485435420) (lf 22549241934) (lf 22549241934)) (node (lf 140203907735727) (lf 131956429357152) (lf 140203907735727) (lf 140203907735727)) (node (lf 3162439) (lf 9445804897225986129928) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335443) (lf 3277185) (lf 1044919782925107226) (lf 1335443)) (node (lf 516153) (lf 92368640737308) (lf 516153) (lf 516153)) (node (lf 139103322218715) (lf 6420241649148895789096) (lf 139103322218715) (lf 139103322218715)) (node (lf 8523833435) (lf 1112511163147206668) (lf 8523833435) (lf 8523833435))) (node (node (lf 14295670931) (lf 117657073008668) (lf 1153043558988234800) (lf 14295670931)) (node (lf 33538661785629) (lf 117661167124566) (lf 33538661785629) (lf 33538661785629)) (node (lf 64328745918533) (lf 8486367059599694495788) (lf 64328745918533) (lf 64328745918533)) (node (lf 70926889394241) (lf 122052099407923) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 999903581552459926) (lf 1135001673426501676) (lf 8560280150977884684358) (lf 999903581552459926)) (node (lf 15570903238) (lf 963880281621315608) (lf 15570903238) (lf 15570903238)) (node (lf 8255283307) (lf 9150620987438333214772) (lf 8255283307) (lf 8255283307)) (node (lf 3490077) (lf 693629113969360904) (lf 3490077) (lf 3490077))) (node (node (lf 15637749897) (lf 16107765899) (lf 15637749897) (lf 15637749897)) (node (lf 64327672045637) (lf 131953878056988) (lf 64327672045637) (lf 64327672045637)) (node (lf 140753663541480) (lf 8265105231896812109908) (lf 140753663541480) (lf 140753663541480)) (node (lf 3293521) (lf 999876089398820876) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13355901063) (lf 98965711314996) (lf 1071941381092147226) (lf 13355901063)) (node (lf 1515577) (lf 963857191340261406) (lf 1515577) (lf 1515577)) (node (lf 105785658228184424664186958) (lf 9150422822457658785832) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70926889492573) (lf 84670381785114) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10671546515) (lf 954849991749959710) (lf 1071965570347876412) (lf 10671546515)) (node (lf 12953575611) (lf 131956428898400) (lf 12953575611) (lf 12953575611)) (node (lf 61029942616135) (lf 8486511174787770613804) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304224751809) (lf 108857020432435) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 123158188458128) (lf 1135014320159031342) (lf 1153042459476590672) (lf 123158188458128)) (node (lf 1679499) (lf 9298185917435860516888) (lf 1679499) (lf 1679499)) (node (lf 1639378441399468076) (lf 8486511182484352008250) (lf 1639378441399468076) (lf 1639378441399468076)) (node (lf 3260721) (lf 1071931485487235080) (lf 3260721) (lf 3260721))) (node (node (lf 7315365933) (lf 1008923977362178134) (lf 7315365933) (lf 7315365933)) (node (lf 1108007568553951382) (lf 1144031961552699420) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1859795) (lf 1117024664419237990) (lf 1859795) (lf 1859795)) (node (lf 3514795) (lf 990868890010025996) (lf 3514795) (lf 3514795)))) (node (node (node (lf 900812294115631238) (lf 136349106659448) (lf 129749620326448) (lf 900812294115631238)) (node (lf 12953526425) (lf 109962706681900) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918371161194654) (lf 8265105207707556298792) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9445872513900345131228) (lf 108863664209968) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12416393353) (lf 837761894164414504) (lf 1044943972181000260) (lf 12416393353)) (node (lf 96718788228421268288241712) (lf 963853888912588824) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1908841) (lf 7896044228741662457902) (lf 1908841) (lf 1908841)) (node (lf 3252619) (lf 129749620490291) (lf 3252619) (lf 3252619))) (node (node (lf 98967590600866) (lf 954870335869190202) (lf 8781713149551467921500) (lf 98967590600866)) (node (lf 5436465223) (lf 1008898681950502940) (lf 5436465223) (lf 5436465223)) (node (lf 9298240007368016167084) (lf 1144024269400817728) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3440955) (lf 8707754990291166740488) (lf 3440955) (lf 3440955))) (node (node (lf 7449600047) (lf 1135030260728823904) (lf 7449600047) (lf 7449600047)) (node (lf 1794139) (lf 1135043453861691420) (lf 1794139) (lf 1794139)) (node (lf 16712114389) (lf 74772159815688) (lf 16712114389) (lf 16712114389)) (node (lf 3309933) (lf 1062926485121794060) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 548871) (lf 3187075) (lf 891797393312710682) (lf 548871)) (node (lf 417811) (lf 138554572824700) (lf 417811) (lf 417811)) (node (lf 68725718605909) (lf 9150539910550412492830) (lf 68725718605909) (lf 68725718605909)) (node (lf 141303956283625) (lf 135799081828364) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1216014783430770694) (lf 1116999920173121560) (lf 127550328799280) (lf 1216014783430770694)) (node (lf 33539064504365) (lf 954865385248292922) (lf 33539064504365) (lf 33539064504365)) (node (lf 140752589668572) (lf 6862999537914772619308) (lf 140752589668572) (lf 140752589668572)) (node (lf 9445881521099733975230) (lf 140749501890608) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1302559) (lf 837764098019508268) (lf 1071984262045827140) (lf 1302559)) (node (lf 98531217821735768159698950) (lf 6862972505321892069400) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905372803273) (lf 900822192135553076) (lf 136905372803273) (lf 136905372803273)) (node (lf 3260687) (lf 1153057309863182440) (lf 3260687) (lf 3260687))) (node (node (lf 26940786663433) (lf 1116998270033264704) (lf 26940786663433) (lf 26940786663433)) (node (lf 5839167571) (lf 864790088797028380) (lf 5839167571) (lf 5839167571)) (node (lf 9372026984762366017742) (lf 1035953272043389028) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3293511) (lf 693631313797922828) (lf 3293511) (lf 3293511)))) (node (node (node (lf 872488965) (lf 107212585435160) (lf 990876586591420442) (lf 872488965)) (node (lf 1515687) (lf 102264245534748) (lf 1515687) (lf 1515687)) (node (lf 1008927827197329612) (lf 6641611585233067819048) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 16980599003) (lf 1062947927746248716) (lf 16980599003) (lf 16980599003))) (node (node (lf 116560313385106) (lf 125353654517788) (lf 1153052355081388080) (lf 116560313385106)) (node (lf 95509714830349899919622172) (lf 16107765904) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 13134604255219359170628) (lf 9371810775139363586092) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 14167680481138641207360) (lf 108863664209988) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 12953313425) (lf 878304193596047406) (lf 8560289158177139441734) (lf 12953313425)) (node (lf 15570903176) (lf 1144024266716463128) (lf 15570903176) (lf 15570903176)) (node (lf 16040960235) (lf 8265006138411358617658) (lf 16040960235) (lf 16040960235)) (node (lf 3375401) (lf 8559982879317617229832) (lf 3375401) (lf 3375401))) (node (node (lf 7181033517) (lf 138551888011388) (lf 7181033517) (lf 7181033517)) (node (lf 1761367) (lf 1008911876090232860) (lf 1761367) (lf 1761367)) (node (lf 111830139851395718072385586) (lf 9298185957018279116896) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3277145) (lf 1152998479011119116) (lf 3277145) (lf 3277145)))) (node (node (node (lf 22541666164741) (lf 107215269789760) (lf 8707854079378573721626) (lf 22541666164741)) (node (lf 8120639541) (lf 1134993977180651550) (lf 8120639541) (lf 8120639541)) (node (lf 140202833862875) (lf 1080969474959999016) (lf 140202833862875) (lf 140202833862875)) (node (lf 68726792364093) (lf 135800021450778) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429642887) (lf 131954482855966) (lf 129749620490300) (lf 14429642887)) (node (lf 12819325103) (lf 131956697333860) (lf 12819325103) (lf 12819325103)) (node (lf 131407277777123) (lf 9371954890327439704108) (lf 131407277777123) (lf 131407277777123)) (node (lf 141303956250849) (lf 1112510067527876678) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 1859747) (lf 109964250480692) (lf 1153043558988234832) (lf 1859747)) (node (lf 1695883) (lf 810734797835190300) (lf 1695883) (lf 1695883)) (node (lf 139104127639725) (lf 9150611983537613340730) (lf 139104127639725) (lf 139104127639725)) (node (lf 3391797) (lf 74772159889416) (lf 3391797) (lf 3391797))) (node (node (lf 59926672416781) (lf 1117010368419266646) (lf 59926672416781) (lf 59926672416781)) (node (lf 6510272597) (lf 1117015860944044060) (lf 6510272597) (lf 6510272597)) (node (lf 2007157) (lf 1144052859924365436) (lf 2007157) (lf 2007157)) (node (lf 3457381) (lf 1071933684510654476) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1269899) (lf 139647641542782) (lf 5369266224) (lf 1269899)) (node (lf 16711622809) (lf 1116987275252531244) (lf 16711622809) (lf 16711622809)) (node (lf 1843297) (lf 9150593959243499175976) (lf 1843297) (lf 1843297)) (node (lf 1139548161054703836) (lf 7986610224) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 50031738740763) (lf 109964250382376) (lf 120952453726276) (lf 50031738740763)) (node (lf 17248559289) (lf 1116976278524887064) (lf 17248559289) (lf 17248559289)) (node (lf 66527500738601) (lf 900825490267832366) (lf 66527500738601) (lf 66527500738601)) (node (lf 3547567) (lf 130849266335795) (lf 3547567) (lf 3547567))) (node (node (lf 125356406571176) (lf 1116999922454822970) (lf 8781713150650979549278) (lf 125356406571176)) (node (lf 6375989319) (lf 1116985074618007580) (lf 6375989319) (lf 6375989319)) (node (lf 9298240007367613317292) (lf 9150593972437638709312) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3350935) (lf 1044909887320621064) (lf 3350935) (lf 3350935))) (node (node (lf 15973466287) (lf 1035953271707844708) (lf 15973466287) (lf 15973466287)) (node (lf 6241869851) (lf 8264898036627138740254) (lf 6241869851) (lf 6241869851)) (node (lf 16980549813) (lf 1044933528968298504) (lf 16980549813) (lf 16980549813)) (node (lf 3285391) (lf 8560280119092047478796) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 9518817198302440767492) (lf 3416479) (lf 1044919782925008922) (lf 9518817198302440767492)) (node (lf 1466515) (lf 1135043458626453624) (lf 1466515) (lf 1466515)) (node (lf 68725987057693) (lf 1080987066475216926) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445854497302812360888) (lf 1112497969007476748) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1237139) (lf 94567328481308) (lf 999920069864292400) (lf 1237139)) (node (lf 68723570860077) (lf 1135009370343440442) (lf 68723570860077) (lf 68723570860077)) (node (lf 15772475619) (lf 1080962878158569516) (lf 15772475619) (lf 15772475619)) (node (lf 70927023841401) (lf 135802974158908) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 6375596055) (lf 109964250415148) (lf 1153052355081388100) (lf 6375596055)) (node (lf 127007083520135) (lf 8486313005409049673752) (lf 127007083520135) (lf 127007083520135)) (node (lf 9150666052579048063176) (lf 9297996781644673400884) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3424537) (lf 630578719991365640) (lf 3424537) (lf 3424537))) (node (node (lf 10920940896786848227366) (lf 1144019867797536832) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 14698586323) (lf 1035926877187244060) (lf 14698586323) (lf 14698586323)) (node (lf 9372026984762097385646) (lf 1144039663100477540) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 3244363) (lf 8707556834106585333772) (lf 3244363) (lf 3244363)))) (node (node (node (lf 73735) (lf 107212988088350) (lf 1153006175592677402) (lf 73735)) (node (lf 1466535) (lf 117657408552988) (lf 1466535) (lf 1466535)) (node (lf 1135030266232471756) (lf 6862999535715749363752) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 17114816699) (lf 1112519959240359948) (lf 17114816699) (lf 17114816699))) (node (node (lf 2080579607) (lf 138547794247708) (lf 122052099473468) (lf 2080579607)) (node (lf 4362592287) (lf 1008922874427998292) (lf 4362592287) (lf 4362592287)) (node (lf 15906676963) (lf 1035937877001551916) (lf 15906676963) (lf 15906676963)) (node (lf 141304359002305) (lf 7986610244) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 15100747921) (lf 1008913530592428078) (lf 9445777909713082318918) (lf 15100747921)) (node (lf 745539) (lf 8265105198911463276568) (lf 745539) (lf 745539)) (node (lf 16846282987) (lf 131954818629690) (lf 16846282987) (lf 16846282987)) (node (lf 3522857) (lf 74770817613832) (lf 3522857) (lf 3522857))) (node (node (lf 1342130966965370924) (lf 963886881576763476) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 52232641470535) (lf 1144019866924613660) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007251) (lf 1135039062526099552) (lf 2007251) (lf 2007251)) (node (lf 3277149) (lf 990868890009960460) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1188972293469052932) (lf 116561319952468) (lf 8707908122574102265882) (lf 1188972293469052932)) (node (lf 3825541145) (lf 131952670801960) (lf 3825541145) (lf 3825541145)) (node (lf 140202833862863) (lf 1026930677478359080) (lf 140202833862863) (lf 140202833862863)) (node (lf 114852565098911132447113276) (lf 1062934181702950938) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3825410057) (lf 1135014319085289502) (lf 1044956066809086012) (lf 3825410057)) (node (lf 17114325167) (lf 139654084034686) (lf 17114325167) (lf 17114325167)) (node (lf 128108608413863) (lf 1135039059036438572) (lf 128108608413863) (lf 128108608413863)) (node (lf 9482770506747171700960) (lf 120958292295760) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 15369314467) (lf 1116999922052169780) (lf 1071986461069115472) (lf 15369314467)) (node (lf 1794187) (lf 1026907583170199580) (lf 1794187) (lf 1794187)) (node (lf 139104396091597) (lf 9298276008120105762874) (lf 139104396091597) (lf 139104396091597)) (node (lf 3522869) (lf 1071931485487333384) (lf 3522869) (lf 3522869))) (node (node (lf 1433647) (lf 1026943869671735392) (lf 1433647) (lf 1433647)) (node (lf 6510272537) (lf 131956696973340) (lf 6510272537) (lf 6510272537)) (node (lf 8389566565) (lf 1112473779482869768) (lf 8389566565) (lf 8389566565)) (node (lf 3424615) (lf 8191246158425383026700) (lf 3424615) (lf 3424615)))) (node (node (node (lf 147337511141389) (lf 711652313336627224) (lf 129749620391984) (lf 147337511141389)) (node (lf 4228341787) (lf 1008901983707070510) (lf 4228341787) (lf 4228341787)) (node (lf 6510338129) (lf 9298185926231953539112) (lf 6510338129) (lf 6510338129)) (node (lf 115457138711704186634747966) (lf 120954265763888) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10404369013426501148690) (lf 1026927928699289640) (lf 130849266335812) (lf 10404369013426501148690)) (node (lf 581699) (lf 6862900447727854010392) (lf 581699) (lf 581699)) (node (lf 128108608659625) (lf 1117002670428586030) (lf 128108608659625) (lf 128108608659625)) (node (lf 3227913) (lf 140746079264848) (lf 3227913) (lf 3227913))) (node (node (lf 6912598055) (lf 1144021520219095098) (lf 9445804950002544263272) (lf 6912598055)) (node (lf 778319) (lf 109962705862684) (lf 778319) (lf 778319)) (node (lf 13503516619794991923246) (lf 1117024661869101120) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3522881) (lf 8707854069482969071624) (lf 3522881) (lf 3522881))) (node (node (lf 35737416622121) (lf 1117018065000661092) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832853203) (lf 9371720695450234617886) (lf 14832853203) (lf 14832853203)) (node (lf 991351) (lf 1071955126732570632) (lf 991351) (lf 991351)) (node (lf 3359091) (lf 8560289126291302236172) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1597575) (lf 3408255) (lf 84666959233050) (lf 1597575)) (node (lf 1387172460663054386) (lf 1144052856904466556) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 12839492374438441861148) (lf 9150611968144450551838) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2056315) (lf 135799081926668) (lf 2056315) (lf 2056315))) (node (node (lf 14161207443) (lf 107215269134364) (lf 1153042459476590640) (lf 14161207443)) (node (lf 68723839311925) (lf 1116998270368809024) (lf 68723839311925) (lf 68723839311925)) (node (lf 57731139264581) (lf 1080966176693501996) (lf 57731139264581) (lf 57731139264581)) (node (lf 70927023808577) (lf 16576544828) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 12819095707) (lf 1035935128222482476) (lf 1062958370958999622) (lf 12819095707)) (node (lf 8486430125394151096454) (lf 8412553050711841521688) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150666052578913616040) (lf 1008916279774150708) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3195163) (lf 8707493781512778776584) (lf 3195163) (lf 3195163))) (node (node (lf 15637749927) (lf 123158725681248) (lf 15637749927) (lf 15637749927)) (node (lf 5704933445) (lf 864793387331960860) (lf 5704933445) (lf 5704933445)) (node (lf 141303419363561) (lf 138554572865660) (lf 141303419363561) (lf 141303419363561)) (node (lf 3178833) (lf 76970377740300) (lf 3178833) (lf 3178833)))) (node (node (node (lf 581639) (lf 107213927612460) (lf 990876586591518746) (lf 581639)) (node (lf 2023615) (lf 138548129792028) (lf 2023615) (lf 2023615)) (node (lf 53332690001951) (lf 9297969753449839362088) (lf 53332690001951) (lf 53332690001951)) (node (lf 2072701) (lf 98416625844250) (lf 2072701) (lf 2072701))) (node (node (lf 10268893331) (lf 864777999202385950) (lf 140746078847036) (lf 10268893331)) (node (lf 8523341883) (lf 1008923973939626070) (lf 8523341883) (lf 8523341883)) (node (lf 16443613413) (lf 1144024268058640428) (lf 16443613413) (lf 16443613413)) (node (lf 141304358904033) (lf 130849266237491) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 123155906756752) (lf 131954482987054) (lf 999920069864292432) (lf 123155906756752)) (node (lf 1695949) (lf 1080987066072563736) (lf 1695949) (lf 1695949)) (node (lf 1639378441399517284) (lf 8486457139288823463994) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3309867) (lf 990866690986606600) (lf 3309867) (lf 3309867))) (node (node (lf 4094042157) (lf 131955624009812) (lf 4094042157) (lf 4094042157)) (node (lf 122609976631447) (lf 139651399532572) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023635) (lf 9372081019704308629600) (lf 2023635) (lf 2023635)) (node (lf 3277151) (lf 1071933684510588940) (lf 3277151) (lf 3277151)))) (node (node (node (lf 110512261177481) (lf 125353990381668) (lf 5369200688) (lf 110512261177481)) (node (lf 12416622761) (lf 783720902826508332) (lf 12416622761) (lf 12416622761)) (node (lf 140202699579599) (lf 1144024267790204968) (lf 140202699579599) (lf 140202699579599)) (node (lf 141304224719085) (lf 16576380976) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10268893321) (lf 878296496611885096) (lf 1153051255569743932) (lf 10268893321)) (node (lf 35738356260913) (lf 711652306021744664) (lf 35738356260913) (lf 35738356260913)) (node (lf 9076870068535266394278) (lf 9372080991117006307372) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 9482770504547611443392) (lf 122053777408080) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 12148121769) (lf 878307492936286266) (lf 8707863122861712195676) (lf 12148121769)) (node (lf 14832738445) (lf 810740295393411100) (lf 14832738445) (lf 14832738445)) (node (lf 139104127590573) (lf 1035937878343729216) (lf 139104127590573) (lf 139104127590573)) (node (lf 3473719) (lf 1062924286098440200) (lf 3473719) (lf 3473719))) (node (node (lf 7449485359) (lf 131956428505155) (lf 7449485359) (lf 7449485359)) (node (lf 8120868889) (lf 1135033558256893980) (lf 8120868889) (lf 8120868889)) (node (lf 7852564533) (lf 135798813229064) (lf 7852564533) (lf 7852564533)) (node (lf 3178861) (lf 9445624755439914237964) (lf 3178861) (lf 3178861)))) (node (node (node (lf 112159850864778) (lf 878307490654584856) (lf 990900775847247920) (lf 112159850864778)) (node (lf 104466155454618) (lf 837768496401563700) (lf 104466155454618) (lf 104466155454618)) (node (lf 8657838173) (lf 9298275998224501112872) (lf 8657838173) (lf 8657838173)) (node (lf 141304358887647) (lf 122053777408048) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 981886983751221386) (lf 1116999921246863400) (lf 1062970465587003460) (lf 981886983751221386)) (node (lf 1859779) (lf 9297870665461944008728) (lf 1859779) (lf 1859779)) (node (lf 136904835915977) (lf 9150593962542034059310) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195149) (lf 1153057309057876060) (lf 3195149) (lf 3195149))) (node (node (lf 15503532199) (lf 963877535526600768) (lf 15503532199) (lf 15503532199)) (node (lf 16040845519) (lf 1135001672419213340) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735783) (lf 1008923977697722454) (lf 140203907735783) (lf 140203907735783)) (node (lf 3227973) (lf 8707908112678497615880) (lf 3227973) (lf 3227973))) (node (node (lf 1369121227842879528) (lf 1144039662764933220) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16846151899) (lf 8486313008707584557086) (lf 16846151899) (lf 16846151899)) (node (lf 2040055) (lf 98415686320140) (lf 2040055) (lf 2040055)) (node (lf 3539315) (lf 8707908114877520871436) (lf 3539315) (lf 3539315)))))) (node (node (node (node (node (lf 548869) (lf 3449251) (lf 9445804899425009385484) (lf 548869)) (node (lf 434227) (lf 136355549110392) (lf 434227) (lf 434227)) (node (lf 1810525) (lf 9150422816960100646942) (lf 1810525) (lf 1810525)) (node (lf 8658034793) (lf 76970377764876) (lf 8658034793) (lf 8658034793))) (node (node (lf 148439304486918) (lf 1026904287253135384) (lf 1153030364848504880) (lf 148439304486918)) (node (lf 35738222026797) (lf 1135006071808557108) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101321437) (lf 8264925065921484406828) (lf 15101321437) (lf 15101321437)) (node (lf 140203773386943) (lf 130849266098224) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 51131384569869) (lf 783720902490964012) (lf 1071978764487606340) (lf 51131384569869)) (node (lf 56630687948871) (lf 1080956279746527256) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506789388457) (lf 9298194936729743179822) (lf 132506789388457) (lf 132506789388457)) (node (lf 3162383) (lf 1112518865902731368) (lf 3162383) (lf 3162383))) (node (node (lf 15503515783) (lf 1035935129564659776) (lf 15503515783) (lf 15503515783)) (node (lf 184724396580942) (lf 1116988373152940060) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507191861423) (lf 1117015866312949856) (lf 132507191861423) (lf 132507191861423)) (node (lf 3211591) (lf 693631311650439180) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597587) (lf 3309953) (lf 1071941381091983386) (lf 1597587)) (node (lf 93696104730989123072213014) (lf 94567664025628) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103322218709) (lf 7084324435803647606824) (lf 139103322218709) (lf 139103322218709)) (node (lf 8523833403) (lf 1044933529236733964) (lf 8523833403) (lf 8523833403))) (node (node (lf 14295670937) (lf 117660831105052) (lf 1153049056546455600) (lf 14295670937)) (node (lf 68723570810925) (lf 123158725263456) (lf 68723570810925) (lf 68723570810925)) (node (lf 107598678076773038304280644) (lf 1080969475228434476) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 70926620958785) (lf 130853897093180) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 10671562897) (lf 1144008872681259052) (lf 8707854103567829532742) (lf 10671562897)) (node (lf 13490503816) (lf 1008916277895102488) (lf 13490503816) (lf 13490503816)) (node (lf 893035) (lf 1117024661063794740) (lf 893035) (lf 893035)) (node (lf 3522845) (lf 693629114774667272) (lf 3522845) (lf 3522845))) (node (node (lf 128105521160329) (lf 16107765955) (lf 128105521160329) (lf 128105521160329)) (node (lf 14832804051) (lf 1116994970222805020) (lf 14832804051) (lf 14832804051)) (node (lf 140753663525096) (lf 9150548947436481200212) (lf 140753663525096) (lf 140753663525096)) (node (lf 3342673) (lf 1044912086343614476) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13356032135) (lf 102264246198330) (lf 1153006175592775706) (lf 13356032135)) (node (lf 4362543157) (lf 1008893187614048286) (lf 4362543157) (lf 4362543157)) (node (lf 105784551419033653416149022) (lf 9297996775047603634216) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926889492541) (lf 135800021286938) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14429642899) (lf 963857191004717086) (lf 120952453726268) (lf 14429642899)) (node (lf 12953575599) (lf 1117015862554853472) (lf 12953575599) (lf 12953575599)) (node (lf 57731273252903) (lf 1080987067414741036) (lf 57731273252903) (lf 57731273252903)) (node (lf 141304224686305) (lf 108863664291910) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 319523) (lf 1144009972192886830) (lf 1044957166320730192) (lf 319523)) (node (lf 1695939) (lf 9150620972045170425880) (lf 1695939) (lf 1695939)) (node (lf 139104396091627) (lf 9150593969139103825978) (lf 139104396091627) (lf 139104396091627)) (node (lf 3309873) (lf 1152996279987863560) (lf 3309873) (lf 3309873))) (node (node (lf 7315234829) (lf 1026938372113596502) (lf 7315234829) (lf 7315234829)) (node (lf 1108003719927611542) (lf 1026943867054456860) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1859763) (lf 9298276032309361573990) (lf 1859763) (lf 1859763)) (node (lf 3375461) (lf 999876089398984716) (lf 3375461) (lf 3375461)))) (node (node (node (lf 900812294652502150) (lf 136352529252472) (lf 130849266171952) (lf 900812294652502150)) (node (lf 16711688377) (lf 963864887921655852) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918371161129118) (lf 9150548923247225389096) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 1153060609606975724) (lf 135802974158896) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 32437673631771) (lf 864783496760524840) (lf 1062958370958917700) (lf 32437673631771)) (node (lf 11806492703664705601592) (lf 1008889885857382424) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 66527500755045) (lf 8264979110216524578862) (lf 66527500755045) (lf 66527500755045)) (node (lf 3318163) (lf 129754385449040) (lf 3318163) (lf 3318163))) (node (node (lf 125355869667490) (lf 1008913531397734458) (lf 9445795936206219739228) (lf 125355869667490)) (node (lf 6376005711) (lf 1026913080728420380) (lf 6376005711) (lf 6376005711)) (node (lf 8855504637150434525356) (lf 8412724209487914467392) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3506491) (lf 9445624753240890982408) (lf 3506491) (lf 3506491))) (node (node (lf 12752117926) (lf 1135030264486920288) (lf 12752117926) (lf 12752117926)) (node (lf 6376104027) (lf 1144050653250650140) (lf 6376104027) (lf 6376104027)) (node (lf 16712114357) (lf 98415418146824) (lf 16712114357) (lf 16712114357)) (node (lf 3342701) (lf 1071933684510752780) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 286739) (lf 3219847) (lf 84667764441114) (lf 286739)) (node (lf 1482931) (lf 139654083993726) (lf 1482931) (lf 1482931)) (node (lf 68725718605853) (lf 8265105202209998159902) (lf 68725718605853) (lf 68725718605853)) (node (lf 136905641238713) (lf 891789696731340812) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 9731940489) (lf 1135014318682636312) (lf 129749620490288) (lf 9731940489)) (node (lf 33539064504349) (lf 1008908580776837178) (lf 33539064504349) (lf 33539064504349)) (node (lf 6913040483) (lf 7084360466799689891884) (lf 6913040483) (lf 6913040483)) (node (lf 9445881518900173848766) (lf 140746079264816) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 2080595991) (lf 864785695783780396) (lf 1153049056546455620) (lf 2080595991)) (node (lf 127007486189767) (lf 6862999526919656341528) (lf 127007486189767) (lf 127007486189767)) (node (lf 136905372803241) (lf 8264979113515059462196) (lf 136905372803241) (lf 136905372803241)) (node (lf 3293455) (lf 630578717843881992) (lf 3293455) (lf 3293455))) (node (node (lf 57727649128487) (lf 1116999922857476160) (lf 57727649128487) (lf 57727649128487)) (node (lf 6107619411) (lf 109963242799132) (lf 6107619411) (lf 6107619411)) (node (lf 9372026984762366017710) (lf 131956697792612) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3342663) (lf 8117261023746805940236) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630585349) (lf 9664815132) (lf 1044919782925172762) (lf 4630585349)) (node (lf 1515671) (lf 105562780467228) (lf 1515671) (lf 1515671)) (node (lf 1135030266232520916) (lf 7084333443002902364200) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16980598971) (lf 1062926485860220940) (lf 16980598971) (lf 16980598971))) (node (node (lf 14228553874) (lf 16107724828) (lf 108856349327420) (lf 14228553874)) (node (lf 1564735) (lf 136352864796792) (lf 1564735) (lf 1564735)) (node (lf 13134604257418583777348) (lf 963880282963492908) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 141304359002361) (lf 135802974158916) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 15100797073) (lf 864786795295408174) (lf 8707863110767084290118) (lf 15100797073)) (node (lf 647235) (lf 7896161310237346398232) (lf 647235) (lf 647235)) (node (lf 15906726115) (lf 1080969476167958586) (lf 15906726115) (lf 15906726115)) (node (lf 3408169) (lf 8707556831907562078216) (lf 3408169) (lf 3408169))) (node (node (lf 7181131821) (lf 138551888470140) (lf 7181131821) (lf 7181131821)) (node (lf 5839151175) (lf 131954280759324) (lf 5839151175) (lf 5839151175)) (node (lf 2023669) (lf 1080990369439334496) (lf 2023669) (lf 2023669)) (node (lf 3178845) (lf 76970377838604) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1188963496369373188) (lf 13422952587) (lf 8781641055673546145818) (lf 1188963496369373188)) (node (lf 4362543145) (lf 1144001176435408926) (lf 4362543145) (lf 4362543145)) (node (lf 123710025195679) (lf 9150449844055423057960) (lf 123710025195679) (lf 123710025195679)) (node (lf 114852675792889672658419804) (lf 1112510064575086618) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 7895918115861830975622) (lf 1116979578335592478) (lf 130849266335804) (lf 7895918115861830975622)) (node (lf 12819325087) (lf 131956831551590) (lf 12819325087) (lf 12819325087)) (node (lf 128108608643271) (lf 8486529189186280128556) (lf 128108608643271) (lf 128108608643271)) (node (lf 141303956250817) (lf 1112511167039520838) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 15235080355) (lf 1026919680415924276) (lf 1062977062656868432) (lf 15235080355)) (node (lf 1794243) (lf 837756396002066460) (lf 1794243) (lf 1794243)) (node (lf 139104396091621) (lf 9150620990736868098106) (lf 139104396091621) (lf 139104396091621)) (node (lf 3424565) (lf 990866690986704904) (lf 3424565) (lf 3424565))) (node (node (lf 59927477723149) (lf 1135024766928781398) (lf 59927477723149) (lf 59927477723149)) (node (lf 8120885333) (lf 1135030259721961500) (lf 8120885333) (lf 8120885333)) (node (lf 8389599349) (lf 12013461552) (lf 8389599349) (lf 8389599349)) (node (lf 3539301) (lf 1152998479011282956) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1155085) (lf 139651064135806) (lf 120952453627952) (lf 1155085)) (node (lf 9150449853405299277976) (lf 1135001673762045996) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6510338141) (lf 9298167911833444024360) (lf 6510338141) (lf 6510338141)) (node (lf 1153060609204256988) (lf 16576544816) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10404224882845128286226) (lf 963877533915988008) (lf 122052099571780) (lf 10404224882845128286226)) (node (lf 140750441922744) (lf 1134990677302804504) (lf 140750441922744) (lf 140750441922744)) (node (lf 1621361843598311464) (lf 1080969475362652206) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3383707) (lf 130853897093200) (lf 3383707) (lf 3383707))) (node (node (lf 1368103) (lf 1135009370007896122) (lf 9445795937305731367006) (lf 1368103)) (node (lf 7449731143) (lf 1134999473395925020) (lf 7449731143) (lf 7449731143)) (node (lf 1957999) (lf 9298167925027583557696) (lf 1957999) (lf 1957999)) (node (lf 3375425) (lf 1062924286098538504) (lf 3375425) (lf 3375425))) (node (node (lf 130854635823270) (lf 131956697292900) (lf 130854635823270) (lf 130854635823270)) (node (lf 6376087579) (lf 9150341752166807830558) (lf 6376087579) (lf 6376087579)) (node (lf 16443547861) (lf 1112516660436992008) (lf 16443547861) (lf 16443547861)) (node (lf 3309935) (lf 8707854071681992327180) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1138823) (lf 3539325) (lf 1062934181702926362) (lf 1138823)) (node (lf 1482805) (lf 1144050654123114616) (lf 1482805) (lf 1482805)) (node (lf 68725718556701) (lf 9150593953745941037086) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153058410315284664) (lf 76971183071244) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1269907) (lf 107214463729692) (lf 1044956066809086000) (lf 1269907)) (node (lf 68723570860061) (lf 109964048859200) (lf 68723570860061) (lf 68723570860061)) (node (lf 15504007331) (lf 9297969755648862617644) (lf 15504007331) (lf 15504007331)) (node (lf 70927023841377) (lf 5369200691) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 6375858207) (lf 1008913530458210348) (lf 990900775847329862) (lf 6375858207)) (node (lf 127008023044231) (lf 9297969744653746339864) (lf 127008023044231) (lf 127008023044231)) (node (lf 9150666052579048063144) (lf 8265006135112823734324) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3473689) (lf 8117197971152999383048) (lf 3473689) (lf 3473689))) (node (node (lf 10920940896786378440712) (lf 1144021520621748288) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 14430134419) (lf 131953475354652) (lf 14430134419) (lf 14430134419)) (node (lf 9372022478413690945710) (lf 131956832010342) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3260747) (lf 8781343810401557757964) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4764803079) (lf 92368641548328) (lf 891797393983979546) (lf 4764803079)) (node (lf 1466519) (lf 123154966773788) (lf 1466519) (lf 1466519)) (node (lf 1826911) (lf 7084360464600666636328) (lf 1826911) (lf 1826911)) (node (lf 16846250171) (lf 1153019920293822476) (lf 16846250171) (lf 16846250171))) (node (node (lf 5838675991) (lf 138551552344092) (lf 127550328700988) (lf 5838675991)) (node (lf 8523358271) (lf 131955623592020) (lf 8523358271) (lf 8523358271)) (node (lf 134706081112293) (lf 131954818514988) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304358969585) (lf 16576544836) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 15101075609) (lf 1026916381881040942) (lf 8781713137456840015942) (lf 15101075609)) (node (lf 876611) (lf 9150548914451132366872) (lf 876611) (lf 876611)) (node (lf 1941613) (lf 1117002671233892410) (lf 1941613) (lf 1941613)) (node (lf 3162411) (lf 74771354484744) (lf 3162411) (lf 3162411))) (node (node (lf 1342130966965354530) (lf 1008922877850550356) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 47834326425623) (lf 116561655005212) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007219) (lf 1144046261780856928) (lf 2007219) (lf 2007219)) (node (lf 3293533) (lf 999876089398919180) (lf 3293533) (lf 3293533)))) (node (node (node (lf 110510650499207) (lf 117660831580246) (lf 9445795899922336022554) (lf 110510650499207)) (node (lf 8120639529) (lf 1116985076229275688) (lf 8120639529) (lf 8120639529)) (node (lf 140202833862815) (lf 1035937876733116456) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224768237) (lf 1062934182441615386) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1261038683667218440) (lf 1144001176099864606) (lf 1062970465587003452) (lf 1261038683667218440)) (node (lf 17114325151) (lf 1135043455203901560) (lf 17114325151) (lf 17114325151)) (node (lf 131407143526599) (lf 1144046258291195948) (lf 131407143526599) (lf 131407143526599)) (node (lf 9482770506747171700928) (lf 120954265763920) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 12148121763) (lf 1135014320561684532) (lf 1153051255569743952) (lf 12148121763)) (node (lf 1925259) (lf 1116979577059786780) (lf 1925259) (lf 1925259)) (node (lf 139104396091565) (lf 963880284305670208) (lf 139104396091565) (lf 139104396091565)) (node (lf 3359031) (lf 891787497708224520) (lf 3359031) (lf 3359031))) (node (node (lf 401455) (lf 1026943873429831776) (lf 401455) (lf 401455)) (node (lf 8120885273) (lf 1117018059967332380) (lf 8120885273) (lf 8120885273)) (node (lf 8389566549) (lf 74770213634056) (lf 8389566549) (lf 8389566549)) (node (lf 3457383) (lf 8560181039900245147660) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1206988891270258692) (lf 878294296514854936) (lf 130849266237488) (lf 1206988891270258692)) (node (lf 8254873627) (lf 131953073455150) (lf 8254873627) (lf 8254873627)) (node (lf 8657838175) (lf 1080990365681238056) (lf 8657838175) (lf 8657838175)) (node (lf 115457138711704186634616894) (lf 135804450734128) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 837756402512576650) (lf 1035935127954047016) (lf 140746078945348) (lf 837756402512576650)) (node (lf 680003) (lf 8264852997332330070040) (lf 680003) (lf 680003)) (node (lf 136905372803303) (lf 1144024268192858158) (lf 136905372803303) (lf 136905372803303)) (node (lf 3293449) (lf 140754065293392) (lf 3293449) (lf 3293449))) (node (node (lf 11342766243) (lf 109964048818240) (lf 9445804952201567518828) (lf 11342766243)) (node (lf 909391) (lf 1008900880973791260) (lf 909391) (lf 909391)) (node (lf 13503584176538449985582) (lf 1135039060378615872) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3547567) (lf 8781641045777941495816) (lf 3547567) (lf 3547567))) (node (node (lf 35737416605737) (lf 1135032459752079460) (lf 35737416605737) (lf 35737416605737)) (node (lf 16846135515) (lf 6862999530218191224862) (lf 16846135515) (lf 16846135515)) (node (lf 1040503) (lf 1153057303420731400) (lf 1040503) (lf 1040503)) (node (lf 3391859) (lf 8707863078881247084556) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1204363) (lf 3441023) (lf 891797393312808986) (lf 1204363)) (node (lf 1515701) (lf 83572547616792) (lf 1515701) (lf 1515701)) (node (lf 12839492372788973043740) (lf 9150620975343705309214) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8523849851) (lf 990868890009886732) (lf 8523849851) (lf 8523849851))) (node (node (lf 14161240211) (lf 13422911516) (lf 1044957166320730160) (lf 14161240211)) (node (lf 35738221912093) (lf 1135012668878323776) (lf 35738221912093) (lf 35738221912093)) (node (lf 59930162520133) (lf 9297996777246626889772) (lf 59930162520133) (lf 59930162520133)) (node (lf 70927023611969) (lf 120952453562419) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 14966579355) (lf 131952939196460) (lf 1071965570347958342) (lf 14966579355)) (node (lf 8486466154191170060422) (lf 8486340027006813945880) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925227) (lf 1135017069340753972) (lf 1925227) (lf 1925227)) (node (lf 3277083) (lf 8781280757807751200776) (lf 3277083) (lf 3277083))) (node (node (lf 128104447402121) (lf 125357748478052) (lf 128104447402121) (lf 128104447402121)) (node (lf 51132995625029) (lf 109963645501468) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303419347177) (lf 139654084493438) (lf 141303419347177) (lf 141303419347177)) (node (lf 3211601) (lf 891789696731316236) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10134560903) (lf 95667176431662) (lf 999883785980477466) (lf 10134560903)) (node (lf 1368215) (lf 774706006990356510) (lf 1368215) (lf 1368215)) (node (lf 69825498701855) (lf 7084387486198430908456) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889607277) (lf 84670381686810) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 10671562903) (lf 878307491057238046) (lf 108857020432444) (lf 10671562903)) (node (lf 4228243487) (lf 131955757809750) (lf 4228243487) (lf 4228243487)) (node (lf 1099008067021611234) (lf 8265105209906579554348) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 141304358904001) (lf 130853897093188) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 123158188507288) (lf 1116988374428614702) (lf 1044956066809086032) (lf 123158188507288)) (node (lf 1679555) (lf 9150593950447406153752) (lf 1679555) (lf 1679555)) (node (lf 1639370194860933164) (lf 9150539925943575281722) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3326251) (lf 999873890375565320) (lf 3326251) (lf 3326251))) (node (node (lf 3288702989) (lf 1117009268907638868) (lf 3288702989) (lf 3288702989)) (node (lf 118211661586583) (lf 1008923970718318620) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056419) (lf 1080990369707769956) (lf 2056419) (lf 2056419)) (node (lf 3318163) (lf 1152998479011217420) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110512261243017) (lf 126456924602470) (lf 120952453562416) (lf 110512261243017)) (node (lf 12416622745) (lf 810742500590780460) (lf 12416622745) (lf 12416622745)) (node (lf 140202699579551) (lf 7896161319033439420456) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224719069) (lf 12013043760) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1253513) (lf 783718703467708456) (lf 108857020432452) (lf 1253513)) (node (lf 35738222010417) (lf 756688302966538264) (lf 35738222010417) (lf 35738222010417)) (node (lf 9076843046387410583718) (lf 900818893197967406) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 9482761497348356702400) (lf 135804584968272) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 15369347241) (lf 109963646165050) (lf 8781650099156684619868) (lf 15369347241)) (node (lf 15906480269) (lf 837761893560287260) (lf 15906480269) (lf 15906480269)) (node (lf 130307497500845) (lf 131954818678848) (lf 130307497500845) (lf 130307497500845)) (node (lf 3506487) (lf 1071931485487398920) (lf 3506487) (lf 3506487))) (node (node (lf 385063) (lf 131956429316192) (lf 385063) (lf 385063)) (node (lf 8120967193) (lf 136355548954652) (lf 8120967193) (lf 8120967193)) (node (lf 7852433461) (lf 135798813327368) (lf 7852433461) (lf 7852433461)) (node (lf 3195245) (lf 990868890010124300) (lf 3195245) (lf 3195245)))) (node (node (node (lf 918828891648401546) (lf 109964250251288) (lf 999907975236206640) (lf 918828891648401546)) (node (lf 137451705688242) (lf 864790094165835828) (lf 137451705688242) (lf 137451705688242)) (node (lf 70925010313297) (lf 9372062974519473537064) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304358887615) (lf 135804584968240) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 8043618172539877081226) (lf 1134999474403246120) (lf 1071977664975962180) (lf 8043618172539877081226)) (node (lf 1459221260487139394) (lf 6641584554839210524696) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 136904835915945) (lf 9298167915131978907694) (lf 136904835915945) (lf 136904835915945)) (node (lf 3244301) (lf 1112516666208354398) (lf 3244301) (lf 3244301))) (node (node (lf 11745419427) (lf 1008911878976176192) (lf 11745419427) (lf 11745419427)) (node (lf 130856783569094) (lf 837765192095219740) (lf 130856783569094) (lf 130856783569094)) (node (lf 132507192058063) (lf 131955758268502) (lf 132507192058063) (lf 132507192058063)) (node (lf 3260741) (lf 9445777875628221857800) (lf 3260741) (lf 3260741))) (node (node (lf 1369129474381430828) (lf 131956831969382) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14967070875) (lf 9150395795362336374814) (lf 14967070875) (lf 14967070875)) (node (lf 2089207) (lf 76973800292364) (lf 2089207) (lf 2089207)) (node (lf 3252619) (lf 8781695091172493295628) (lf 3252619) (lf 3252619)))))))
set_option maxRecDepth 524288 in
private def p34766 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c5444886bb07be22c2448c89111520d54036834d08ce22e421f906104e6404a40dc8b50d2648a492c826724651d8e2fe861684f3082431182bb01ce09e4391c76310361c8c08451cf8bfa473a37ac7ff0de948a691488b08c3717f4133850d0c3549d62fe861aa45f40247c38107202122569178899052a2252917c29705562432417d21b10d2211c917885910d20d541a28431105e105414b905ea45f486c423806d026220bc419829701ce4022215c39b085520669178818a4e71504938c70924cf203c3ef51a78bfa469a902d2050435497e13691a6a4b322a434b88b8a3d7143c43a4e8f8412039c13c4e8b841209e24c6c76f1183206c40c489b92fe263243ac5fd04d61852414c3ef022603c238ac06d203601ac7d6925f0e2a0d5492c834d00da406c4148113214a119c3aa889904e641a2414c7151182499a38ad2671d1e01b480d806b1f5a3a2c00f8715213a226c0978135027202ac414887523d622f244dc113090e429238ad26700da406c0358fad020604bc09a813910e2226c44880b504a20ad41748773100e024438a804b01ad47ae1cd909320f209441b5803123d60c04384877b901e1dea462d1dd0605230692c88c9118201ac0488e9100b6424c43a847b07be0f541ed909d119e231c46285e50c2e0e9c309822f06460f1a937c06b012123064609259a4b2499a936c2f324c700c49318070a39f144c8e7526b819649a2933d267105d49a61c983c6a4cf01b480d806b24be3eb2932c2f300e6498e18092618e0a1db43c1525980da406c0358fad24b2497e0809068a4b304347478e8b025a049c438889b04a2497c407870924b247ae043808b007600e48f5525f80d63eb437e925d80e200c483c525b8f121ffc385427d859e09f292cc36b2125495e3dd880d0f3949560e3925386e200f403a9195a32a021a3bac7750eee205a928c06b00ba02423a7c8070e9d493e40d8762a49b0b4c0f344fb89f64912925c06d23e549262f680aea48f212c432869d10d949160be84dea4871dc4171523b858e48ea920c4b10b95251e2fe8946a47f044c881494784d6251a285c5fd0a16185291ec5fd128d474e10482bb01ce17d412c80b523a548ee0bc81e6a4731704334523785aa16424edc9db140e1a9c4c452138bd2484a91ac26324670b2c1774a0f93b61a6c507519f832a089c8cf872ca3a7046411391d30e5148a645486a11169250e351894291ff23fc35188e68eab0b4491446ed8dda1d5210dc207043548c62ff86290d1148be40d88009417282c3518988a45b21a4351884a8e671fcc399522b845a079a914c06d230b08448c2522780d6074c0109216a44b155c33552238ee620164038804a44317a4334521f8a0a169a90ec58503d5486e036920b8422482a90cc55d02d1485e2a98168a42b155c33352138a9e199a4f2c74d100525fe90989e50d4625fa909c6a10d4e2642908c5ed0cd1483e2f686290cd148363768774a4170b1413e47d78fe61f5a904c5fd0bc6481c11686148feb17f42f382610c291bbe37787f50b59481e24984dea40b1dc43a6c8150e99480e31a868ca403468410e47578dde1d5c11347318ee6201c39847d190361f42389c227233e1c4a4b9c1850b0213824a3c5e10c29249e4a38927035625ca2e1c5c304851c5e39987f30e2d47fe31485ca8e33033c12146eb8dd61c628c3c211230d47f610885ff0c6a172a50bc06b0042074c0b34a139426285c34c898ca3f71a9450951f9838e47de293854083db18a434541eb83d608e40f651f587f203e2337c11d023603f4108827f0b72090a335c66f0b6219aa61bcb61186e0a3c61f51f3842218bc14151f18c06030c1c983c4a3df084413e51e78bfa479a8f6c5eb0cd947ae15982e9044e467c3b74c5f8bfa317a8f4c6010302125c26e51e784d6179430c51e59aea372434c8dcaa3c7025c07c51e18bde12fa134c269035101f6035807c80ff01ac0e8835f00fd477e8df91c123bb1f843bec7ff0ef9476e13181a923b308e417751d786ba01f28eac2670c35474e403875a863b0be418e51d18bfa473e135861a98cf12846e14b37966e08ec3474c6584c609a40a14c638b6217041d54b378bfe0f142e08688966709ac30c4b3196622ccc59b83cd167d3186136861a98bf09b430c4b35966a319c63683cd18c52cd659a8c65079e318259ac3d307b2317a598cb2f166a0f3c5984b2f87a60f6459751cd8bc6184a8e5c0cb08be0b5c1e285c10d19472603991c783fa471637e880f0e85470e4068736a3830bcc250802f06051b9603986ff0dca1df418151bf894214fa8dec70123771fb43da473d872a172a373c6e70e7946e606f80a8a36f0fec2e551b58cc6172a39cc80f0e7146ce01e91b183ba02228d7c089231f463c39c51ad87fe0d628d5c03700a146a629481d90365469e2f08616a34b20543fb4785901a1e128d1c5270a7d4686113874b233f206c3ab519d8e6e203437d519b807a02228ccc1a500c9462e16b86292315465e19981b2a32b1bec8c9c80d0e0d037606e82428e37203438d51918e3a463e4078708a31b1f943df8702882310442eb8652a31717fc22b86b30d194626300817d0485461e16891858c6a0a028c1c5ff0b1646060c284e29b8b37142748c7aa2ff05f426e4219848e081c14c8218a2fb030c1e2517b891e13228bcc1510055) (ReplayFast.packedGroup 6 0x203c3c35341867a0d2421647ef8f7e1fba99fc6730aed4cf606f8144a64f037c993533b807a0bd437987090f0e013c028808701120c2405b82bf02e24caa99cc6f30e12013c043933781a24cd6086813ca65f00fc9975333838e01ca998c08f0e6d4cbe0208242a65b037c5735327a64e02aa995d299009e09548cf532986fa0fcc2438462a64f00640305325a3ba14fa37cc76d0df14c8e326841ca64300dc94c51a5844e16b48d28758a63f068c121531d87ea172a98dc00f01e51b9601886e4a58f4b1c1b6836f22954c6693f858c834f069c12153178dce1c823b0c2270eee1d8296dc6db25b61b7238ec80f0e394c5601280ac8dfb203c37e4ea19d423a8c121531385f60d6297fc02d25fd4aa685986452179412603692a88f6b1ed43f6877e9f2341247f581051f214126080810720914c46319868ca61f19342a04c8198fa31bc34d8c80a38b47140ff530d83a63352985c5bf0a6a137c2cb43c78c0616d41e3530995422a6434d8a9c85030844140530784e63272982c5cb24fe0bf41ac432f86e20cba958d2b325611f5640387d48e931db43a45303828204f413282eea6030e4c2e552ff832646aa3fbc7f70b594bf61398f26a5f709cc82352f98036059a97bc01b02c91cae3e2872aa5eb09cc81f52f380621284372432f865e0dac85f52f18716106c977c7b10f3d1f7e3ef880f0f3d4b2636d92c90b254a9e0188055a54e01ca029c0550002014a976c10725a70e8493648c5a37e1284462526b866600c48df918d00ed1c1e301926a8e0b05e40f4427f842209fa197c7070c7a0cbc1b5911d0e0a191c9699121090a0d74975c3f3086149a63019268a4ff14d429985ca865f1c1c197836b0e0940e632491268e0b44743269116865f1c1c382927f25a618f419783671faa44bc323913309164bac1fc9039086a0e6c93190e2a5d718f4218527f8c7a1f961f9927e8e0b0d043f292d3258a1c1c31e83671faa44bc8718647006201cc89987050eda1e0c245832f06020e6c21747e586824b14383836306660dac88e8fd121be191c018912125da0ddc039911f0e064a5c3df811f0fca40dc8df810125d6446a976c6472242437c0188487068218f41b1833300e61c0c3df87e5237e446c1bb911f252e19f42ce812d0db54bae2ce8a38a5d30dac969c37522311d1e3df874725a54b9e0c58168a5b3087c12152c7a262447c1b99118a2630da41b391308e0f0dac38390bea573075c04247e383821502383c36b258e4b641b58333223a15041ba87e322321fb43da87070e6e01f488b83310682437c8eb9037020a478e1d0841ea3af01ac08f91e28e6f01ac8eb470786660dac88e85410fba203439b870725b2023c7b0803525714b9606880aaa5730dd488c806b0666075c95c81b5010a40dc138810d07fe03ea94bc489252d4b661b592d8a5c71a1c23352e181ca068403452df8cfa164a96ec1d316f14b6e2f0866ca5b344747e8929f0062437a96bc62f04fd4b5617e85caa5a7075c0ff447388e61072968c26305dd4ae619992b8a59f470c3ee52cd81c6090a965c0df00c540e67ea810120714b260ea82db03fd4b1e0e5911ca58b072c0e48fd8a5871db438252c181be02aa95fc10100e94af639b880d0e811ec640787b0a577180c1e352b984e606d295bc3f308cd4ace1f9867d25654ad61f992b3890a119a958c48706ba0fcc233842d08621a0c957c5eb0ccd4ab6036809723e94aae240838aa553025c1ff80f8a54f1c143b687a707154a960168072a5470e2c10192a1a5061e9294fc333251d4a761a0833d2537180c2ff84608c1f183c2e55299805a014238fc7ed0e3d4a5e33e8466a52b079c2cb529384da0182948c343067a1674268858ca51f4a1c039528d8c9a073c0838541231a01d2945c2eb05da090a944c215042600aa943d18d0a814a1623d8feaa39300b40c991c8a2b711ec8ad52838f7e1d1a8b0d283250a11d423d9160a50b4a0c8a2846f22994a0e23b848108fa44f2940c1a701c6019a916c17322f511a63df87e488cb11a41a48464a4070d2c1a984628af7160c2bd8358a3f7031c1e24a1b8bfe0b44901468d8bfe1a32509c62f0ccd282e04b802a84fb084413e499582263e924c8ca131416264434a899494171a743518a1a93c3282c503497f8e0e203437848bd917a226e44d897f23f62782469c22f0456049245ec8bd025e233e9168864917b22f446986a3119d49fe2438430a4fb00d493dc0730dfa203c379804ea4f30dac93bc07324b31c143b687a7070948be38285270eda1e6e3cd833aa4530bcc0188383060222463bd879e8c2f0d541a2806d00d6185c8048f871122070c218846d090e404c807900b06ce22e6018807311530e0c417c7050eda1e9a30bc34506aa01ac45484330862206c00f848709161c5441788b91cba418408983a9245a20cc432812b0c2e098405448b9903601b403581011bfa3e94139811311720a8c469827d12dd22e603688bd04fa256a417c06b11520d141aa8431090e206c097882f02023e9408988bd0546234a417c34506aa10c409a812f09161c5424384331036007c72e9061022602a41d488bd11a61a8c46782610c2d206e1aa834500d620bc09c843110362244454c8a9020a040c7cd48a99f46040482f489180da01ac917481ba43620bc0968133027222a443888991036)) (q (ReplayFast.packedGroup 6 0x1914320864b091e0adc12782e7031a064c3b987d50eda1e5c3ac84cb095a0bdc1cf83e901260edc1c853b1a19e41740ee81eb14514ebe82e81c121994eb639f879aa75700247d993a9837601ea9b4c0091f664334863933106ba3d3482e81dd274a1c243879267274e14842a0853f0baa4da29d3c1bb01014e9601a91b0a7370d4c2c65375820601d29abc14d26e94cae3f687d2a5934e3481052b98df601d2935c59708ca0c3626083ad061903c69cd90d080134cac86390cd26ae0cc41ba90c9038e4174935810d023e408408180750df6464c38d80f100124ae2935c3752192071c935938f00e949ae1998377219e0dd4864905d038e0d8c38184692506150431e864521a21224403867d27460d4c96490210b3a040c865926b21614e5e018936387420c029abd0cd038e4d5c9cb9362a733052c0155397a656433437d90c7272e040c810852727314e5e2939396a6af43340e3936320ba43340e6870308d247dc866852726ad4e8e1ff8806a6af4cac8639357219a1914868939b20ba1bec8c992c30f36003441253a18cfa1b6a9cdc3e507ce201c8645357a656431c86690cf0a424d5c086939b20ba07340ee807300ea022c0038709273f499c3c8939d881e15029cbc10d272e4e64810539b821a148437d93992042040c9cb5399823e43241f3875d05e642c29cbc71b07da4e5c0785357a19a433c290932b218e3a5c74d905d039a07749ab807300ea00040038089271e1c2486483e70f214d5e0ee81cd0a421c0c37d935708d24a0c3f791930a8207f40ff92d70aea022404586450c8205cc15a824f0cee00e43ac881ea72f00443ae5395898a0c2a3c6c7ef0f194e4e01a804ea723037c0a1538f82064124810538d812e03e29c5c02d00e14e2624583631d323a741b88375217e432426883f30cfa1184948858d07761f9432f927ea697037c030532ba6964cac19990cd06ea43249b183f3090e1c0c37f84690efa150431e842f073642c49c3c03106014e161d8922ca7070dec9c0c4d10b214dfe00981b2a6fb3d349bdc035010d4de60e692a481c303640708242a6ef0dec18d53758966133424c5373806a07840445371806a02229b7c0fb20414da63f7928303fe07f42bb82b7049e1a6430f82e70eea194a995d34b26c64cac086905d0df64d9e8c9935ea6574d2c9b3934b26c64cac864905d269643349ab90cf03ae4da29b6d02126d7025c0555369a1923a74044919b011600cc01a90bf02263d341bd902123ea47ec18d832321622034865532ba6964cac9b3c7090dfa4d8e039803121614cae9a5905d090e0fcc9959363011200040398703250607fc16d936581be04fa9b1c1d720b94d86039800101114cae0378f4d01224a940a087030df60b6c941919303fe4cac0ee8467219e0b2c33e9302a6bf075c045535d8a4e4d6e0eb81b4a6b3069403353578df6464c38187ef0a42077496b808901161104006875ca6ab18d4168827ea6570df41bc90cf217e4c2e0ee919aa5e7044c4148009010d4b8e01280a8a5af1484963c1dd0aed4ace24383f306fa119a94bc4d10639497e0d9800b011948b601e8308a2f700d437d9193011144c6044800b03652cde8c98b2f83ae466a413c035104b075c0444815805a4caa337c06d0cdd204e2dc930a901f0d941c2480d85e64bca403c37d252d1ffe1be92e28ffb17e491647fb8bfe2cda3fcc3df165d1fde2fc917a899717e426544c98bf21322180c2f306010bfe17982fe86070bcc181460b8bea182a33bc5f70ced19d62fb8674861b0bd4186430b85ea0c2a3f9c4e71b350876103821c86130bd418447cb84224b5a3e2d2c706ca44c23bbc37d25651da63bb87688e6b1ddc39a47278eee1c9a3cbc8070f2d1d6640387588edb201c3e540158eda005239fc76d0e7d1c463b687108723203c1c84791901e1e42392c7c50e491f363f987cc8fdb20543fb47e9902a204a3e4c8150f911efe3df88268fb71fb441247ad8fda1eb2371c7ff0dc51eee3ff87da8f571ffc3d547898ffe1e223aec80d0eb91b8640686e08f5320343f44799901a1eea2d6c7fd0b591e5e3fc85ac8f2b1fec2d643918f520e4219dc79706751e4e3ca833a8f231e4c19d475f8f320cea3aec7910675089e3af82268eb71d7411347598eb6089a374c759044d005637480148dc71b8c00a46e18dc200528cdc371233549162fe925e8c371b3c30d52098c02491227dc60109f547ee1cb91fa83db17fc0f6450b84d6142a4b9c60112e513ce2799208a40f180490352358d7e48d28fac06d23e9472e2ff91ca98c317f463051cd8bfa47328eac5fd23a92cce2fe8b3281f701b407d40f780da03da07ec06d01f903fe03680fe86430be4190431985f20c62344c5ff0d110a0e10882828d2317fc348468b8bfe1a2a07cc06d01f10e6617d8398810301ac040407b80d601ea30cc5fd0c3118562fe86148c2717f4309468f8bfe1a3a26fc60109bd4606300918089c7180427144db8c02136a10cc5dd043145fe300917e89bb180426e44e18c02138218fc2f9063d0c6e17c831a89330bf424c517d8c0645f21e1c60307850f2e30183ca878b180c1e243c98c060f229a9c39b08591ef63f687bca6a3090c070934f843e02a29a6c77b0de54d2e0e390cca6930dec1ac53478ce6372a98ec3f726394d163038ad0a6870ec419d83090f26) (q (ReplayFast.packedGroup 6 0xaa865d19b21961c2274ccfb320ba42c49f58e99217d4b2605485f10155433e2458430a1933ecc858803120ba432486383a127e5432e01886fd0ef601c4180810307364db2864d0b11d320c9274ed26106053a660048fb320ba00c474d8e991d3a037c86490cf06f614b417c835b015602c400f802504460d6498e84d7096a1262864c2f920ba00c486590c9219f0e6c9f950c9a19e0ddc004905d03ae0d6c74c8e9d015602c400f8099012e088c810934706b20fcc98e90c9096a044c964808b03764fd638486fd00e54d1e29893038a5e172a964c35b2605432e867837720ba075c1a483792192432c1cd83010ef2464c964808aa197432486590cf00120d6c21684330162122c32d821f21a249d434485a50c0e4d1a9f9c3010f064b0c9ed53eb80624f760eb93dd23354f9e18581d509821642964c10d02264b229f0c7890f654e7e1d88308a36b0d6c1ac84310a6246d29c7d31d0b9614c41ac53898b3214b425c93e0a6fb14a43c853038ace15ac33085a49e9b17141e24e9ba7123ecc98190c71d3642fc9f5905d012242c47a68035005a28c40819021012e4df4384870b0ef61bd4972c301009e0e6c972537d820640847a6803500124e949be90cf271e14b41bd859909a243242c88375273d4f961ba93709d373a6c86353218df2062c9904e9ba7ca13941b88f4d005a3a5c74d90b107420c043bc877b23262cbc99d53818a5a0dec2cc9380a7970dd49e55303a7d64f9c7d9809126063d329f8c14d099e12629f7c2610ec54fb604c8398a7d73d349c490cb006a3ecc01690b120ba02449a6819303ae29cc528839b02f209a40d4825d01614fa60128166a7cf3ecc82e90bf1e9a4f7e0eb93df23354f967a690cb20ba4bfc59b86f0a7c70c2c92d919aa7c34d5c9e953899f6642c41798f4d005a4e2486383a125a60c0408187790f0640848c992c300e64df49c7938d21920f941ba875d035a4dc29c4cf4d1f660c9c19680912607417401a800903ae4f7c9d280850112433c086836306ea14b42cc84d10b1a1644864938905aa121c98153df805a4f7638486fd27b706fc039537d821a047c9be837521914f6632d85caa7af10042e553d58fa61f2425453d386b6158c989c6630cb64c7498985caa7a3059c01280aaa79f0b343e553cd8a521d729e5c113010d4dce8c99372a7930ff42e553c78dfa01da9e2c1a100c14f0e32e85caa7830d6c9dfc6610ac544c638186fb0dce464c89853bd965e1c2437e8074a7771bec03b46918dbe1b743148690a7730b4431a8690a48312dc92053b7892613723cac4a90f9a1e529d7d19726e14eae3578668a6e70ddc9b947d7867a0d2c2b3475b8fae1d6a9d4c39307894e961bb93a4a74f14b42cc8566a69b064c028934d06014a4607280dca19b0f040674a4d87ce4e9a3f0d2c300e11ef618087850ef11e2e22387bd0f151e5e3c386fd00e1024e2f58668801343340048fb301260ccc1b18797218e29340478f4d06ee0dc41ba90cf217e43249d790b123be432c26893a90fc24e748688489256204b494853a9805e1df49b15291a73a1504868863d0cfa167436d4a4da0ba075c86680091f664ea40498375219229340868371217e0ddc86790b10f2e431c199807d25221f748c991c30366002c0425291a73a46fc86890cb0cfa4a42526c09306ea43241bb90cf00123ecc3cb90c7066643349d4807d0682201c9c690d10cd64084322905d273a1f748e1935d275629329d6c1a500c14eae0738a3ca5631674403867d27351e5e049836300123ecc0358e991d3a0d743cb8377219e4ac4097837106ea42fc86482f907e61f9421683590bd614d493f86670726497e33e84608f2f024c0048fb306ee0dd486786412191032606280c900551cfe8c980868127024c3cb93ab219a04340048fb30a4e42c417987910e121cfc047937c8e7f00247d98093021a1e5c9d590cd0a4e42c4179879b0e7e1e4438493a920ba075c92f53ab87da0f9c810811f21911e5e0048fb3218e4cc47a690b1005e433401a835d012604343cb81bb256204bc043905d0e124da43bd936f87ca10b41cd83008f2f00247d980f186ba0202049d3ad068242c417990cd0f2e024c0048fb30a4e4dbc7a6808f275641740eb80f126ba06cc138800b01f640841f687910eba1c243ee80df011a4e7409e811321a2122486440f1a3861b9c3ee875f273a03c29dac01900c54dbe866879720ba00d40e0936ea7670b6c09f53ada7664eb47a653b380123ecc9d8c08f00f94eb60048fb30f2e433401a808103764dbc82e53a788de106a8d6c37d23594e7e0ea8088a6df4dfc3b683e507da09c49b7539d8c8a15023cbc09300123ecc86690c726620d747a68641219200d482e93a70f2e4dfe0eb93690e1202229b4c7390a4e075c9bf8790a563002439b8fb28f2f0d749d380350f2d46be9a683028f2f0f941f7902101f609c43b6c1d7235e4d72320c37d25610fa63ae87dc876f4eb40d943918f5e106a049d0cd219e4da429080091f6641749d78093276242c4179939f0e124e947a6807d06820e4481080fb04e24d748e186e70fba4e743af439185e63a6474e83ed0eba1f7406f8541237e04ec32290cb21a2069417682eb05ef4cbc030409383ba433429080091f663a5c74d808f1e9a4e94384870f24ce4a0c3f785410a7e07fc0fe85750aee) (ReplayFast.packedGroup 6 0x3e0c02986f10de61bf40178071200a04d4a5283f307f245bc979905680a7062c02955058cc6197c06f8f8321ba062c06880530de61bf4889802f0e6e40140399503839242aaa27c45705ae1a3a2fad2bb289e0f1212cc5f504b202d43ac5501878a1fe28d7ca8515360a145484c9f838607147ca4c9988ea0e0a64bc4d103ce1642647c1c7038a3e6a646cc8d1956325c1428c9e991b323464c8291191d3236145829d1919030601791af29fd02f606080bd005553fe017804ea9fb00c403954fb86d60222a7cc15d0be553de3ce8384a5e71c6c8c9837525e553d62508302a78f166ca4b44b189624c72598d3f316621c2400193c69d3300c474c54f3807a5262a78c0c7005553be30085ff0b2d299e5348a6707a629b26bec03501092c9e3f4881c964b2c946be8b2707a62caa6bec3d707aa361a592cd7d164a0f7c6c054ed86d6022a046c03d06e2023269cc2a9051e34e2a75c47529d30d9c1c454e786d60e12a72c8910709538e44882fea9c30d4c1a0859b0ac5508e2e99422a69b1bb440b4bd989d62f62932d24f1021464601892649b570d4c1a48da98c0217fc2c64da7806a01426d2c02f26992d3e5ac8b4d05222d3a598d3f3232220a23fccb310ff236941ea83d11b5136966d383db1b551fe61ee87f907ae3692a1dc0b10156083ca1d54dfa65e019aa6ec1a50121536e62c8d8f09da366aa6cc52106d21d72a6bc521251951a6a348386a9ab07342a054d3821a118aa68c79f0709533e1d08418a99b0d9ca6494cb8f3e5312a64c3e706ce1e42a63c6ff0dfa1df43cf830107060e6c236842e886b00f4185442f885e0d0421a54c588f60e0aa5bc6fd232652dc03854c38ce61122943d28700ed5306326841ea97f1ed420f54bd86021ed420d54bb805a00d49b880872532013c15f80b503e205c440a54b98e061c3c03994b78002021a374c527036d0e7e01b8308821f00bc17983ed0f3e1e743d0877b0f22464c37a83010a461494043804f00a20e941cf87ed021e044412a81710dd152d623d83a1070652ce4488300a963040ca57c03100e152b69778386a95705cc2748196a95305940b385030fe915b62898b328acb15941a1856c8e630ffc07d417f80564a240bf824285d31cc4174462b8c5618b41ac42c1858219d2a53c1d9036909de191804304ed52961ae842c8dcb0bcc37246658c521acc33254a38c4e3a2aa50c5d7082e194aa4fc61f0ce9527614e821a83db1ac416a858503d9526e34c8d99856e0b9a6c8c5b10b6a11441e2823b0d1936362be868e98b70ad41734c578aaa10a43354c559b1a316c62b84e718a936366c884ed09d636326c8cd9909d236428e0d1c123be1df419987a1070952661b5838528d60222a4bc52d0ad15256314868c88e70f9c239549382260fbca1f8086a9230fcc1be8358a91f0da41c2548d8692165aa45c47f0701480e3ae87dd0a8111861a5920308c20b5c3455489828e05d40d954878dea4b92399c7330ea1506ea0d938ca90b0d4c2b3548387f210b2a40c353085951fe242925ea8fb51ac1c1547ba8c60e0aa3cc3f901f9497e1be925ea8ef0fb420d5475867646ec20c5473823e4e32a38c5fd0a2d4c0e2b685670c564c0a371c6e30dfd51be330848b08620d4c2b1546d8f3e0e0a39fc73f0f39519e1b59467070551ae38887a6a8d31d743ce54678f3a464c9bd54658f3a0e02a31c6f90f4d46ae8d5830aa8c31e243d0545f8fbe203a8c6d18d00e55176016882f901e20bc039545b87da1e428d5c4e9235551668c98740a8af1214218545583ae464c8e191b128a7002ca14545189aa090aa27c3790639231617988c4a89b464ca1b544b8032019aa24c1c1006a4d740eb94478dce1c3c0425363805e4d8aa22c1c106e21db2a21c77b060151062968592a87f1c443cd543d8342066c8bc943b812a090aa1cc1c128294df61b7937ca85f149c0e0942ea86f00f41b88086a5cb00bc972543587a20c02a19c1d727e550c62938790a85f1d743ee853ea85b0774045542b83ae06c2a14c527038206caa13c1d7284b149c0d9529781fa4a5c07c51b186ee46c2a11c24d0c1550860f0919aa83f10c421685eb0c56172aa0ec63505a21a2aa0dc2cf01f950662ba87ef0e1d505e086938ca69f032c1e441a7833e069a1c8c71b0721038e071934ea82b149c8df541387de50461b9875ca81f0e642e543b987724692a06c00b2351502e1cb92baa813025c07e540786b203f431b827ea7171bcc37e938aa80b0ef41cc5403813250061dd8398a7ff056c015539586de4e52931c2f524c54ff600d816889e3164c27885969d370be474d53fb808e090a9fcc2cf04fd4fde036835b0a5a16641be91ad05fa4f4a9fac5210a7d4fbe29691ad80da46b29b6c43301fa4a5e16787caa16300c42508e999d3a01c213bc37b252d0026004905d1d3109d613a8277234941761af902183a2020274dc52d26913a6674d80df1d313ece33091a69d333a6c74c81a51d363a64810905d1f6642c400450cb8bce4fba864c0fd025e42fe218811d0f9542c625c81d700ce42c400d80430062059c85f81bb218f4fd48cd50219f663a6c74c905d216200c419193dd217d3a6674d80df1f6642c417990c91d3641740eb8e99218e432c85f82f90086019c9b690210206498e1d09262a7e70dd4089808aa6db01b404b80a902a6)))) (q (q (ReplayFast.packedGroup 6 0x52b24fdc35d290527de868906913e6417486e49f383ae0dac1c294990f3e002c39c942893df043495649e586ea021a2cac1d7232e20922c7c5950696163a4ead5ab13ca508a4e3c09701ed267e17c80472731260e1b6939e8ca7188c32949698bba086a49bc2a10a76194248cc355069a04a423348ad8ba213b4443c2570c1521760c58166857349bc4e382b9123227cc456898312d227dc35187150b9e221c42e8357068a14dc2b189d5126e07d44cf49d583d648742b789fb056e187ca4f8b270ca125a64b4855713dd25a64f782b912d2217403594dd0b4d25a64f78557142d246615c90cb10ba01ac010816929ba567a479d1a70ac522b615c88ad11e627cc13387630bca24624a7c50f02d1246600f80ae91e7246442e48ad85722174865891913e5221e15c885d11e6260c90d8139026622b44b489d5110e0a3c4a790cb2b2d23ce15c91e7129e432c0ae89f32b6223ca8f3c28523cd56c603581d313de155c4fb828b0d4625a438a959103ea24daad7c2cd03cd267e4cf88f28adb17942b6559787be27ca4cfd251133d0ae615c926f8042059cacb926f10b9565e42e805d133d0ae615c89c780d6074a4dcc5d904350ae64f7869310ba166c0f58937137227cc4e389690572260c48cc139026627541ef888685730ae429b877513ee155c48c477584a6173c145862305ce1dd432849c793e621740368755243647bc14191f30db208ec2e081350912221c1e283d7138d26e642e806b0122167c36680211372565c59981689373275401085e7137205a2ad6c50f23a156ae2e9821aa4971b1413391a6a3cf0a744b4924b13ed24660d589189373267c02f888707be0f6c4f991e7137156a62f08612ab2301b4ac855a78c463a2aad2c2d50d1d568e34c86778c3e19daad0c2cd0b25567e01090cb23a205a24a4c95b12920a744b7531ba3861c6c0da81b106724c6aacec6530fd2200aaa7c3772a9d566ea3593f29287121c09f493f93c2264490e892f128624fa507c6270ced281e5078a06a71700b401a938b00a156662f395968eb300e401d8758a75f1bec8c987030dce4eba174c24f05d20652acbc2610c314f9e1b893e6ab2b199c2df84beab271ad42335591859a47baac7c1bf03ae2094045800b01ce06c29dec1bf2779231e21d843f118d563617c82fb2a2d216e42d88590055562e066831324d1562635791a68d77099c35d9232aafb179462f55718d02048c2335395a4b64e523e0c7110f814c5e1f682732a8a4c5ca535367a1e60dac9b38fcb20ea56241c2879f0f3a1bf48c981d726c14d9e879836b26ce55c49988f5ca867022ca2c81fea6cf43cc87e958926ce3f2c23d83870f3e1bf403a810721714d9e87e93672866444c2d390f32ae23d74abe827721ce11fc1c3879d23262cbc83a5433a1e655f4a62879d232655c47ae93b1286604349af9074a8670d048c9903120ea201ca199104a6cf43f4ab88f5d27620d049c690f320ea043408f910529d24d9c3ce5589ab123f2c0dd95712b0a3d72ac4c1bf20e95616047807aaafb1684ac2957cab0f07f412781feab0b55c47ae95838646010c0d2958181be019aabed0f3222255f4873557f8392041c03a557d86d200f483a81dd011255ee8c9879d101d55e6031851100c11c861b5803503261c82abbc02d2aeb01cc37e879f291d55c683a803521e60dac412957121e555ceab78824aae30dacab7d19329ed54261ba9508aadb0dac412556b904a51640fe55698b9649fc17e9490aacf0d442cb42ad85c20ab2a53c529294d551e01b9547101d55963648144aa9f553c044556380860192ab0c79d23265082aafc03d27294bbe324948b25de1072aaec0970151556e1a8802aaab3025c9c6840123ea555e9649555875602aaaa9c78f0e225082aa8c69f1ac1553e38787ef0aed5536021831caa97124c26d554986d600d41c29547a8c60142390c38528c64a62156c64905590cd60df8fca80230cd400883372a8a09cc39086e7036d5516139810501e5550e04d811b01f155060cd814b02c954fe04a80db015954f68de8074aa7712f425a85caa9d311c4a74553986d20d9c883548586825212a9bc24d043954d610482bb0ec1132e0b984caaa67052c9a844cb891e132a8d5c02f0f3e1e743d0877b0f0a1bd48d58302aa630da41c3522d86e248b28efc52723bd53d6296835b29224c441ac481f903e19daa72d4e529e954be25c835f03a24e9a9f3c03d23261e149f38088aa5b149c0e2827306761d7c38f86e701e6003c37454d3805e0c02916c785232600f49168087075a534aa95c3db29fd5226a4487f68a8f0d6c1a9854708650c2e01b830aaa5307340395527839a4a7a3dac3010f6a1062a92c4b90ac9548e20e87e18fc21ee2a90c77d05fd4fee02293faaa3f4bcc37d438989020e22a8ec27f01f9546e4548070a6930be49a45519806a0dac9bd897f29fd469624791a4aa2f030c95d551586d60e1c3a387a480a717b42f585e900a65434057547b806a0daca3d804ea4f700d4016927aaa2728ec1ec8a36aa230c2ca308384aa1f02b4a86c02502d1542e1438a7e80a717ac2f680530161541e1b8922caa0b0dac1c140538cc6197c2f580df2a0a444c7c180d121ba014c37891932a0e542c802810120ae049c956550b826a52941f983f922ae45bc82b836b2a13044c9bd550781a2) (ReplayFast.packedGroup 6 0x121c1f987fea94f09cca535679801e0eda2c5c5850b16145ab3bc5210ae959d69458144ace7087c058546588f65192b16c47b2c5a0da4a3255c1ab8253a2aa2d54529d159c630185ff08c959be0ae80b0acdb13144ff566b89a24ac2307c243263e183c28b56698c9a041420e566787de50c2b1ec3a108f60bcca75879f2c7a5322b32d4eb07de5702b31c7a129d5598623a8ac4ac6b2a8419053c581ca4f123efc7df0a89477616382ee8a870c0c8ee8542a57b46a495e963486df14841b78790acbf4a0cb1a565d8762266ab2dc1cb0c9a480ab2cc2cb0d1d582e293960aaad3196432f9568acaf52d483e56558c6e0a0ab29c1570055594626c8320ac9f203c1cfc79f0ef6534c3d086f50f3a1e141b2839f07a249bab26d5c90f3e592e3bd9362ac9300bc1b294b4ac8f053424c47e38a4e1f8a995c1bd235106360c684c8871f0e3c995564587e64d4aa2bc3f328ad590e2688320ac83072c326963f8a421502b1ec3390ef61ec4b1dc2ff0a721062b1cc6830c7558de01280aeac6b07640de81fea7ab13a4264c48f27aa1322b19c7ed0fa61ff2b18c39b2c5f1deca69542f87ce50baa1cc78108d250e2b16c3ed29b158ae1d580aca8531f7400291c3285158a60ec8a76ac4f0a749c2409b813600aaa4fd49f15a15896107821302d1588e1b2836720fd588610a820f0159587e95081fc8b8f083c10985b70b8e12fc0b4561d81b6025405556038982580ab0dc39d265558661928066ac2f06840cd8242ac2b4ab47c3561381b6025406756118942149c0e09611000a398aa96c3ed020a54b2b08d439259e50a2a28c39b05fd4a06191928128a20c72b01c5292c05583e0128164ac1b072c987560b8c8e15028d1c1c12345480e2909202a63f067498f5609813603fab03c3f901f55816a0f8358ac0707642ba47a786ba1e9ab00d31d0cbe10baaffc3f9281157f68de8076abf70be41948850a1b30d041a98568a09f43640808107209d4366813810321b1151e1ad85650a8e15aaafcc393075557de1b48388a4c301dc9308300abeb180419055f3864a01929c7c35b271d1c3619e870ca3570d9401b91aaabe30d9caf7c3ef0eb950461f38529282157b61f683e7207d57ae10a821101f9031606280bf015157a60189276abcf0e848c853d788064f5a448c30111220e2aaf2c3672969578e1a095e186a615aaaefc11d133e4d42aeec3692b89576e31785ed23e64ab433455d98296059aaebc02902c9572e19e834b0ad551c63009470ab47070c4fb559f8f521e7299fc373267d1c7e018871f101d55c62468140aa8b48743ce553786062244a7454a3818e572aa49c37529251db60e0876ca6d307049b449378baa24da9b0c36b26c14c5e0de93168eeb1a8c3ba546f86b651baa22c03d28894e8e1b4948aa5630df49585385849a27529aec3ed2a894d5e8e6959ea64b1224ab840118026004295fc3712709477e0e091dea19b073c95f4045808a43328fdc1c126b93af615b95a2886b0dc421a4a0f857a283a265c4e909953a962e9953698af1b1c62b4e9f857a528a74bc11f27451ff627487fc9cc74c941814e598d86491271dc0c324d12b6e29993569543180c8fd450b8bc6142a386c34b0ad10cee56c8aa10d462b6a0dbc71f0709020e75e8e590e1a398c1ad833b010600c471d806d07f2070c74d81b69cc73af47314e5986763a5c0188e71039201cc37e879f29ce3b4a3d3c3f926911c7e44883028e1b0cec01882f3041a082c01e86e10df6070c03941b780e61e9c38185290dce082410581c3036d0cee75e8e58810700c4179820d0412020c0808e9f1d4a0dd408983ef01ea1c7c380870d067601cc755c1ad27e53a7e74b808302023a7c1ad83f3090e1f94216866107363aac00486e386d61204914408385e60834104820b0dc652bc38186fb0dce1c6c07780f301060ce40dc55d58376126c2b5519d87f210c275ec0311d7a46749ed55d3837e4642ae8c5b50ec5573e1818891291d14f6206853cab9b043407f5257a4ae1122ae5c0c3077e555a9b5c779272d3a5e018939525a6041c74b523781be4daa371c20d041600c437194ae9ddb48dc2c647a78f4e3bb2031d32f00c5124e24984f522fd3a1e243842c8f4f1e9c743542b80624e561b594b49c67038405447a78f4e38cc1b583850f3e1ce475ec1bf272937ce9a993868f4f50ac03d8ebd1dda00540478df2802b0dac179820d041600d40178385002a1e9aa15ce87285606ec9ca86e70f4a0e14776542b86d63bb29cac209041650aa937c03729fd46ce1b2830aa1a300f41b89395236542f625c816693ef27dc868506984da1d8a7dfc79f2b9127de93786fd20d242f44fb8fbf00624f6aae4c36b2989571e1cd936aab8b00c4a5a51f98062539c3cf86fd24ce1dec03991f906055036a0691b0a8a71e748c9879f0e72075ca298824ab870e0cae0d4310f3d56fe1d08a4ca67300d499c51f98a7647e2adec0a1005556ee2128358ab730e6c8c855b7839a2032adac35925ab0bec96a55b38c56199aad8c35d26db025c1fc936d271956ae01794b4ab2f025c97254dd83a215aaa4fca2307ae2afaa39c5e50c254e7e3d8926708360ce429f53998dfa49be3cf94e6a43b0bd41f3836d0eb9479e2c8858f05ae14d48cbc4570d1943761ff9472964f464c4124983806e260a50bc41b06ce)) (q (ReplayFast.packedGroup 6 0x124c0325773a50607fabb8c03105e60fb43ae86fb2ea557361f295cc809f1bec8c993a5009d5dbe08f91f4aedb00d49b18b270ef14e8624493a08f2b0be419288508c431c2493387e28a73514c1c24491892214e43108794aed70da4a6244978302125c26f478b86ea0ec43c59506aed3086c08487250ea55d9e36785030c295d960c0802aade3099c2f186d10ec5589e35196268e67086c3998196ac67092c10e551d8bf2123cb1945c9812e038c03685af0b6e318c99785c9014e036c1219617029605a401585ef25a9172604b8c6325920eac1ca951c8b5f16bcb7845b78b9216dc1d557638206391abb0c695153d5d7e9848acaaebb14bc24c575b83562a2a383c3f324be1c1c3bb571bae3646c2bacd3fd00cd115622a844d06b15d5e1ad8661278d5d4e081807093cb00d44f2574d8bca1d8a8dcc34306820b2c162863a9be31cdcbaa482f905e37c48dc8e0906be5d349d88de0ae9b012c6f6c23504525d346f684b9035146e641791b9037e397a8dcc82f23724b9cba98de0aeab16dc2e4820f042a0eac0575753841e085405480d124f946e61078215005a46e46f05741a91e1e7c93b8739235300148d45737838649e2701c3ff04220854b9b4ded8426083c0e8816a9bc7083c10a80a8905f4b9c6f8882f1c0608d41198229046e12e4ba08dec905f08d41148213041e58940b5818b035206ec0e897511bb2374401880730e064a0c0fe81d503b237d49c0882f1bc55d4601795489c0708d411484e50352589411a822909ca06a41098211041e5d340b280910376154c2ae8a8515222b4c14896a71c055d3e0c99548ae9b084c10781d102c95d2eab0948eae9351ac4125747a91e51ac9d25745837e5ac2ba1c2350466079aba0ce812e7f0dacab9c0352ae55cf6296835b29214b9e107821523713aee047807e9be3083c10a8ebb237237c275dce831d7600bc109820f06d600d40eb80890e121c2c3bd86f506064b9c6d34a83951e2a0c1488ac881ef084410a80f6ae7700b493c573995162a041428a96ae6f047c07f57358f3e1e7437e919326c15ccea4c800124f138b60df8e2cae630daca298386ae5f075c53b572d89be165a950d2a1071551b61b2946ca98f00c4a638072ae5706fc0de8e0286630cc4a5e52e789364b9ab94c29b186929fe53f8a8905222a7ab93c29d05163442b92c1d729e55c8e0359718a96f1e7ca5b879cae43070cb585465a3265192b8fc3d507055c761ad8e9aae37464c3ce9504ae330be40219288973b2ecc1488b9ca89b51343ce57178bb2194aaf5c3f92bd55c5638d935ca6070d6c98186630ac9536600694d8ae271b7c36d86110d02090ab88d3a90865125624a84dcae1f11a43d294c4a8bf517cb1f52ed8936514225bd2ed001112c625b84b0ae1b0d24219570b8d5a1f6c3d14df99bf2260ab31c005284937ee2408db09bf31e24b3147bb8f761e82077c1c501dd33466fd8df90485333e1b483671ff130ae6678c2b09d63342adac65b0cc61534ada52398b6a48e22a3c0310ef6151ab84cbad179e1a645e845c38b72170ab83c3a7013202aa62ccd9b1b2e13ac62c570586b610b2b81d3e925c95c060839262adab1df4b6a454786060c0424d839b0a8d5bfe1ad90d908615a7e01a87790f061df48c986f90f425a7ab7ec10325e55bee23692a6adf358740578215048557f623c88b89d0f0fcc74344738062041cafe864908e55bde193851cad6314a4b5856bdad7a2b1ab6bd191006249f41b596d68cdf19bc9c644218c921082b7ac32306355bce3be87a129cd5a7e9c9836b2a0a021c068846d2d3d5bc62de83aaaddf1e741c456ed8f420e22a61c37707de044ca6156eba1961d8c2f18168adcb071cb7256e98596164ab73d18f03695b9629096b0adc70f34a8356b180625ac2b70c20f04260592b6fd2ad021a50dab6ec0fd2db7027c2e556d9a34e1d8c2f28432ad07083cb4140ef84e61ba400780eeadaf0f6c45c56d58f424aaa984c67126121a7434f8ac699af041c080903c99a7329c66b869d19a546ae8d5880eada71e94a4756d18f3e57da921c74d248546368c68544ad9f0f0c0674def8fea05a218fc043063d37b66f78ded04855b369fd83c106415b2e2ff858ead930f9c20c56c786d6539ca35808aad8b025c9a856c386ca0e02b60c6951ac15afe1ed9392ad7b0514925842eabbf0fe4aa1806d07f24e3404b95dead77120495356b98666150240ac5fd0bfe1b72027c377006a1bec37f91930dea021c0448815009d4636018918c817f051405f8140ad6f0a7452f56b5865a2ab2965c32300864b2ab59c6710db55ac61bb81e1226344c403956afa7ae03fab3fc0730e061bec37391932cfd5ab619e8462ad570e6ca59d4b307095aa63858789257d59feb3f8088aac70c8cab156a7806249e2b51c0312d455a962938542ad470e840839260ad4312ec2f6816ca8870e6ca21569f821a04fa40ac0b5057e078c40a53bb84e6040498d93baad3b1dec6f945738bee17e42b9569bac4622e2b4cc031105d5a5e2438140ad2b121c217569384e64c6ab48c36708ea06fc45c568f890e4adab46c36708ea22e2b45c2c50f955a2617e814d00552f562768bd4a38f471ca94567786d259dab43c03129c95a1614581fead07096c12154c1820a5302b40c3a1297e4d8ab3fc00b284959f604c83aaacf7) (q (ReplayFast.packedGroup 6 0x3e6c1cf905b005e00241b5835d20ce0e6ca69877d2d3e1e8409c812d07060e2423a89f71ea2515c1f983792b25419e86b95b11ea24024660c113244506be660800906d606ba685c3411a1506be0d7905b20b2037c8318f5306b63aac7a883f31d0e433c1cd86e313ed3aae17984752d1a0e0c914879d0736464c91b90091d5657ba831c043006253949ac9062835f06bc0d6d05921ba121c0d690d32d3133060378090835f514c7a841ad80120dac01896ab01be40240d6905f020633020d6c30506d600c41798e5d1cb60d6cb82842f2e0e3d1c743834906aa0d3c1f280ab0cc619848f9938f1ea200944fb84792d8622e43cf81bb0ef61e44181849b0a5206b40d785670932419c673938912e542ae0e88166873f00244078f35073e0022853c35b1ea54296a5a905e9d3b00bc74e92a4a13b00f41b8939aa127184c8e685e10ac525a61478968a10f18c4344433187420cc4a5a507986b60fcc3308430a0370bcca0846e9800a1ba27d6d44d07091a0634082d308cd3d1e1a194809d2309cc8174dbf9a460a146b7445388a64d3a63bc5c50b660eaa639cdbf18e6139c63b4dbf89da13ac6df4e8d954200ac18b80cd0791342e8f7827f012e100ca034ccd87ce0dd401a937e97eb078467d4715a1261c5483c4a31a4ce151238acbf5146242741ae93b117ea28c484e8d0b214a0d741f980f11d1a1c547488f47005e3a1c3f2839b0752534c3bc87830efa1e1437c87a1272654141ea9507210e0be41bc95b52b6528c668590a521ba28c480d810513ed32fe000939494632fd4b268f47011e01ec0dd93b106be42ac1b58a31197e421c1c283230f3e429c1d0847b09424e7a65fcd0b214a437480d83ed17ea0dac65f94ca821f00d41b58385021e5262660c0312ea649b437e8ccd28d92fd67d68bf524ba42725fad09320f23eb401892f106b6521c7a3836b24ca429c5fa96992aea33048435487a1263eb483c96d72a0627da978cd0b214a3a1c7d6907900620e6c180877d0f42539c849525da0f25ddc7d692f124b9519609081232c2d4bc668590a50206437480d4797805a1e5c21a51e588f64bc2685d1e5213a424c1b394872036342ca328f469a17342c84991e5213a4ec483c835f2c7a42aaa43c0971a16479484e909308e20d9cbd1834127623d1c01a907907061e7c3d0877b290d5e8e9c6810d2836479484e909308e2519c7a385c9246d342e7d691e5213a342c08389f69a17342c3cf86fd24b9342e8f28d0b21395df6021935986464d628f2d1e52125499601894e52155479683c91e51f5a568cb4651e5a6623d1c84991e5244711d4a3351e5821a044c8f24cbf85ea32fa8f2d2ad203532fe03f8cbea15b0b241774d0ba9d2424a666d0650df5330613b90ac997f50c48554bf5838e42aa5f9d2651d1527a60b881f103292746107825d0485270e35b978491af0a9c14a8d0a9193488ca1148c7918e27a44e184431191231e46389d1087a235a5f8cbf1197e2fcc2218ccc97e333045f8843b17e9330621e843f1981345614382a1053234526e6d77d23ca37346bc50d38386434abbec6712ef95dee34e977aa19f0d6c867571785225c5a3d3c06d0f4d1dd61588774a6fb0bd49be52d786ee4b5a86bc48721ad5e8625a97a2aecf099cbb3541b812e506ab19c5df2c65500e1fd9402acf7048cb3d5613807e584abcac5e52bf1502e0659794818f031ca054ee7905e3b9a99dc3712675325e1bd8c96a4d70df4935540780da501a13ac20904e9507e1a9941ea6ff07049bf56e38c620d62a95c6fb295d42e63a081fc9ea700247a990b8a8cb5194a84547d806a11d4a3e4fbb82260fbc23a878a81e701c403a83ed00061e440d780f29f6f4d542324f539f763edc7a950d787e65292832c7852dc53eee86b8fbb2a56419286bd7a12856435abd0d3311f7600c48699278aa57539c047807b03764cc486b879f0f3a1ce48c985952729518621e8f50a7c700f433e837d2737164c2c681d509824f8a92fc67d24be0df49cd4fb7a0ca00240178fb706d60e0c01a956d0e121c2c3bd86f52a560c027dbc0351f6d514e1b59460a76b01a49da815d01514a060219280a1b7043408984671ea1434e0e381bf20c942d6a56841a8b2b000400285949f6f1e748c9956c9ea342d40048f511f6e00c4bd09278a0c3010c8cc4f519ea2023c03d80091ea20dac99890d3298a00241b5906103a2514c86d4b37966e1e72bd2c1d101e15e8e0a684d72eb95e860df9060af3f198486c90ceaf3b0774a4c5463870a518c9c95373a91e4dcc3ce4f51a0c23d44b9f8008af3707442b357999dda079abcbc58d1dda4c42b25d3a52c961c22a6ac52129a90d2e1a58562aabf2c9c37d542d86ee50b293ec02d038e49f2aa9d5532abd42fe95690bf2bfd5e5622993a8af270daca72800129315e46322864d13ed540e0e79502af1f432c054525ba4b6541ab51c1c92d455e361d095d2af171bf4a94578987da11bc089878aaf0f402c0899070af0b161416a868aaf07006c03257818b5e16dcb0b577da3ca3734bbe577f85a607ba6e6c69d1b995df634a8d769b9b1a8c6e6577b8d2a1a6c6b74c6584c64772469c8d318c95de61b8956aaeef1bfc3be9396a6bf1c249af546188ea0e0ca3092bea19f19848674a1788e20f9c50b567f839a075cb3f547da8fa2092bbac043063a) (ReplayFast.packedGroup 6 0x4dc1208863087e4fec1938aac887f216c015806b123221b42168833087e215a209ca3304be01fc11c8129026604dc1778d0b014e10bc39386cf138e258c2098a91052e408c0738a4892c7097c03f82390e4e0bbc367813315a51c9e4b187270266342c5498133026e342c1ec8a8e8e4f258c12f807f047204dc51982ef0d2604a40998965082e175c14b8653102e1c9c51f4a4785763a3a51fc10901ce28fc5234965826604dc56489630266299a4b1c133014e2ae409b80a7085e04cc55a8a330252342c053841512c6303469f80e7052e271c81149639466105412f807f04720bbc34981291a16029c2e78beb151a13ac4b18297035a064c06f8f4e92c7029c4b289631b8634f2546c13315192fce21f82c30ced2a3634984150b9e221c40187e9151a194e14b865297d72fac62082bb01ce0a5c3118bf30ca528ce6e28133026e029c5198a369b8b097c03f823905de04cc3678a3897b30fec2334b6396c62f645c18b7503e206b244fc89f114200aa5b4cb691b8a2f5a5b4cdeb16ce139c5b44deb89d613b45e94ddf868e559a6c7c4b90a2d28ce6c78a328b7b07c4512419784ae05c40cb407f80fe029c2de8137026628cc86595129b1f0f6451d4cd18d421a5c5f345bd841e16f411e928a852b2e8c14a8bce966b3d4c0de8fa89587139426f8c54903320645074abd979a2f1c2768b648fe71fcc6c7407f826e01fa55dc33d2e1910b61a28355085929a600583b6949f11c4b9844139be6104a522cf291e2e04047a74a41835a041c0828f868c5b0a5c911407f9a163e6c2de823d059204cc175862d2196037c4e380a700fe2464232958d148629145208a4f14d248442e0862b06f24aea534cab914cf0f6456b4a4f949e0a5c54683d91525293e20a89f720461a840738a92948b432c5478ac71596291423383fd24222b2414b8e5c948b0de41938aa694870cf41a0846680ff271c5218f5110ae01fc3359161151e0a5c5644a43887a45f42da85c10cd2290c5478ab5148e2b240738417052e408a521ca41087e2b641ec8aba9483290c51fc3d9149510f655e843d149e10ec52248579f223d42316d0cb014e083c39b842f268217b495b862d02ae053498e97050cce17048be8857157a29a47a8485790ae22d64fb8f5108f2002242bc8b5147d18b60539341256e10bc2f687372196037c42b862d2e0a074c3338a3f0b8229a48be88b5887a189c533443d887a10fc561462d814e10bc2f68a411e8e432c10783550c5a0fd498e95bd0cce54ec24c8049062a2a9c55183d9155d215e4fb8f5108ee029c21788b50b82215a45ac5ed014e199cb8283f510af45f455e45bd84be5a0c06f8d0b0252271c09b96710bfa180c09985c305de3e6c05388b510ae16f439b842f0cc238140e990d314cd16f67a88e4701be377c2de8cd1080a3a8c03e846f067a002486d946690af59c42fe86031bd639446ea8e41037a2fc40b1815d166a064c72994710d92393421788571c9d37aeb388101020a3be47188cd11cee37ac03f82731df6044ca244e318c061cdc21786611c6238040e981cb17e13be671287371df122d6b3885fd0c0622d25d0c2c703cd2d460e193ba83070b1c0c19682916b2e845a888b504e6394214ac29516ed2fa634d8be8a5e32f345e7869517a14aa6023837b2ca149963508be097432e845d383d91745488e35089f69c473e4c7dc81051fd933466688e232ec63a8a711c1070202393a668c241047a388c66881051c09290619f834f085928fe51f8293148129a65348293151d429e0808107209542965138a2d052a28f2831d063152a0a4c537506385560a5c5304abd95962af42218a46a0bf40bc85b81011f911b562fe85ff0da9416e25c851ca01340249548f52a013192432390fc97b32eec5cf829516e925be5ef8bd916d522d62328b511ea1225644a892512de0a4c45a4f9b8bfe0b2cb414d9789d62b3a3f9c7f31b2d3cd634a8c709d57037c1964893916213b44494e5d8d2a27da6e2cbdb09d22db26e1c1811cb931ce6398dc51b8539760c395bc9be7105c20a8ab49a1704a41628bc5271a47ba5e2c349069e342a5adc2c504fd2d465a88b5b177e110c5e84b5b887e10f45e24b5196a62d4421d8b5a90af11ec5628a37156a1b2420b841290ab028405395bd10b62154ac683cd10ad104e51e8ab908262b2219ac335039607347d746278c4e07240e790a08c4f3e940e58ff6873f05e4bbf41af8c4e23040ec82c0835b41640d78f51035a3cd4017839f20be5794004439f835a3cd400481af1ea20d9c1cf90092ade54221cfc1ad073e416c72e8e5b2bbd20a69f491f4835f00240d68f3520b200bc1b590a5035e06b482c836b1e6a00bc24383f30e6e3e6c99c96d72d3a0d6c86941ad801220a4755905f07e649949118f9b29ce1e7c3bd836b01be06b482c905b1be6418c8534eaba4463e6c41494e70f3e1bf47555265a4463e6c41494e70f3e1bf4243905f1d57437480494b120b120a60048f5124463e6c1b38eab20b10e461f6882908e20e42911d0592662417c00492231ea23aecb1e8f52a4bb037caac522380124cc482f836b035e01f486e835f20123d4c1f694d105e650c2833c58503d106be91190670012416401881af272a417a911c00920b23cd40d7964d20bd06be0d79058a0cf023c7cd41af835e3e6c0478f35035e))))) (q (q (q (ReplayFast.packedGroup 6 0x7fcac3861f056e53642208759103d07a6a2a882e835f1f4c3e484ac818307a40d78c4101823bbc11292e71bcd08960c98ee12c4a126c25c8ee727ea1f748c993a48183310441785370b4607a42d0975509ca1a4c11a82330422083c0608de30e6e04cc0f796250a0614140eb8cdf19da33d467182852709030662092e7041e0854054962501a2126c057839b018237448c88de0818308940608e08844b4644abb8ebe83f711a4b6941e998823a24735882f0a4207ec23487a5291e39aa0d7c1af035a07a461741af985e310469e882f0a6e06bc2d041fb9c2214fa0d7c82f03d2149c0d741e98422083c7188c37187a07a41488df283d308441078d0b186906be27286930422083c20781af187e30d45af86bf0d9e1b243698c49188a311c621861f0ba6508c20a959c835f103c272882f0d2631040f4876903f61dbc0d78225057a275462786bf18fd07ee349863d0d921ac4360854111d2314c62787dd1d3e508caf88818835f103c62081e90ed21394349876f270a1a4c6208c4f11f6232463e86bf1022188c7538c7f118206bc745867703f6504c3a0476f8d261b3c35b86cd18a6312c472876f10211da627286930eca1da4402881728462394464cc4f0d922322472c6930d9e1b346288c4b08f65c5a464c693189e2db463e86d32e2e1054636440f9882103c0f4cea7046a08cc10781d903d230b23b7c8c108ea283a207c4e5105e1a4c123840f05620b9c3b9876f0ee21d3c402924f11821fa4a1188c90c7a1ac4360854111f631fc3ee8e9f2be2283a464c82f0d26310411a8233045208dc753836911923a84b8b95eb12022dbc72180eb240523264dc890116de31f490186cd081631ba207c4e5188208d41198229046e08445af88c9188e23947538ea106d2103a472c21109ca232462382470d26122c62188e50d6e312423a8ebd131a3662472c2110d264e14622440f8422239420a840f28d1232612386930d621b044644d3d9a7a38c400448c9989231144648d989c6308441078e3105125ca2718c211041e2d741428b5e9a7b34f40044c518d9e1b046284d3d985e34f4108820f186e30f6108820f0d92311c61e828f16dd34f6108820f1a7a30d46f9c29716b934f61488d0b85522d7a617cc41046a08cc11485a30a6e20bc7778e6b1de607a40ec82ef185e0022620cd3d188237b46854c2f85c230ba6e2d1a324e22092685cc411a16171a6cbcdd91cd6470472f45c7845208d40d485c69883365c69e8deb1b8a0dc477393311ce6396c293864d18813716b918e649b2f34f4b918d0b1b2e14dc4178ec703ae371401e97789b2f023cb91806b065e075c11a823303ce365c421956b00664a2269ece471be6075c7268d3d1d8e00f41b88b2f2ad61c246e286fd0e723b9cb3195289a7b391c69e8df31c9a08d411981e71c6139360eb882f06d6149cb3f8005000206cc725d18f29f538c60eb82112e3201b44958e4b04e600226f9ce1913e620ba69ece471a7a3864b9f8dd09a7b391c6858e31105e34f46f98ee09c63342c7238229046a06a47088e309c8f37ac7738d0b1cd63a046fe836b2d0e397a718d1a30fba1f9c8c991c325861654a944e11893658926f9c1d7239137ae29b882f1cd53716109820f0316485c0b24dc3835258926cbc18b0b8d34f64178de69a1716642ce8d0b1a7a3b9c6cb8dc313e6043e6ec8e5f06d6380c71e8dcf040a043c1c28e730f3e58c486b4dc39b8627cc6e2453986ce14e26e2c2f30422085438a8dd91cf60dac01a852708f2524ca3494672b9a38f26e1ce5f1d823ae423c97309b2f342c6f3859d1de639ac0eb80351b2e0224387928303fe0b840044d979cd6075c6858de70b3a3bcc2cc8d3d1dce365c3c08dc50e1e3b546e18d7c9b8b4d8c7594dc3821a0dc476382f906ea3b6c1b1806b06ba0fcc2bd968e9b2f0ccc23485410c8e002269ecee7012234f47358e191de6379c01692a50e061bec2349283232659fc1998375273a3b6c76a81d703fe35f469fc2db021a5a5a69ecd3d1c6e37f46e880352ada464c3ce92aa9a7b34f4b9d8dd89a7b5a9c6f0836b005a59fa685c5991dce342c0d29625093609dc69e81d71a7e38647638eb300620dc4b3f4d3f9a7e3844b538eac9a7f466c93891a29a7b37f47328e6b0e3e397a685c08f1be1310617a85410fba48743ae8e7b07da380c71e4a95870e1e7c93391f6950f2a1c1428a949597120438a49e988be0b5c065868d0b820f2a48cc02f006a0dac1c29499123255243ce817104aa464c56589e8981b00d41b5838517d7526448c95470f3a05c412a9193032a2b2e043872d158f0afc05a8756861300d41b586f30f0e1e7c9c9971f0611030601a80c0957311649884ab59a8e039c60b4a8f958e2b2434a8aca951b365c5684a678382071c7ce45bd945216f45134a5b979649945ef4a498c764b52521c69514b528fe165868c946718cc8db496586820cf416482cb08d5258e017891986d6518a436c3572ab521561aa834f005520ce0cd95d8887f4be40324413868a0d5c2b5417b867e0d442b54177ab96290caf0846680ff01fc09b81330826029c0bb817b014210fc419802b10b621941ec88529067008c42a443f833a5662209c25f00fe342c053820f1466104c050843e8e4f404c0828101212a1cdc7d2443f8472037c09489c702960bbc36486b50266) (ReplayFast.packedGroup 6 0x17e405a82270e5604640738b9107aa2e4a56fc1730bf21ff43ec9535016a02ec56f8b1080f301e42ac81d295bf1ff43e9874d0bba0872354c2bb041217e40dd8af30d522b7c5b68c33161205d405a91a112d12b7e2738afb15be0f7c5b24afb851e039c4fb81ad204a080c2cc874325063d4c00492670f4a0e2c1c286a12d712bce5ae8aff18762bcc61646a983762bc44fb81ad04061d1457d87db16da31b435480e7082a37ca57dcadd16ca2c0c6188af382ea474a578c28f05222dbc9098b6695bb06ec4fb81ad0d42080c3a192670a8a3d4c2ab855318e918b63168bef17da0f7c578462d95ba18b45798c17183a2d5c2a99213051e308c20a8afb13712bce2e98af316a630441478553242627dc7a98c190436191457dc7530e4a2be6085806f03a52bce5798b5524262d645a7922295e70a3c4fb86a107be2be49098afc8c5b2ffc5fc8bfb169a484c3168c0095bb1ff43e9874d15ba2bcc5ff83df17f12b762ee821b051e2d4c5ab83df15b92bae345857d0d1a1cc421b9785163e2bac60f8afb07be304a575caeb18d231e41ef8b0495d72c545758dc11682340c6a28bd295d70aec1048aeb1a0a2f6c5a38171051e039c4b480b51c8a4682575cce116762bac14789f709020022670cce107be2f22670d1d302e20f7c67c4b1599c234945ca8b151a8b05c48e94b1f963e353c1ef8d449beb096c17740d981b201fa6f9c5d905525da26f5c505064937862c681850b2537666af8d9d051634d26eac49709be0bf40154dd38a5a16642c64dd1874e0ea49824dcfa74a07741bb94188b530b840de92bc895f167c32b8562800b07340eb967f0a4e001400081b3231e2092255c4ab0b5212ba66dc1d720e5336666c8cda9b7b566ca744d979b2e3c9a6ddc0312eee54a26ccc4a12d49365e6cb8f2906d657147924d979b2e3cb47908d991e5e56dc7924d99837e0d6c79292a72d1a464423696451e55365e6ea8dd31b2e12c47998f251e42120495381c91e45365e7908f2f039a5a9c7924d719b6636d43518d6a8963433c2cf84b09a7b04d40334d0b8c0e0cec56b8699153922a623a88a899fb15f436c48a9915254a2258c4b128dd33b68c985210eba00348d84ce9a63a581218cc6030c020c622a3c79f0376151a671cdbb1b7a1a8c6b84cdd89ae591a66cccd919561a546544cd98d3a1a6466c4cdb99ba32b43518cda99bf588498e835b2e0e4f642194c7f84b6098c0b44c7d805e06da629c329134d31462f583aa989f18ac9574c49847208ac0d448c58a4e07044624c4782ea15c43fb457985763a2c08c872b0ecd11160b881f503290c7e339933f0af20ce42608445075a0c7a620c3e706e651d261fc36b272a531439fc0010e7d30f61ff80f8986f14841b581c703c244c400280011c9650923f3c1cd27ea1f743f39193258646c40009528889311240ea86710b2530d6021832300cd30beabd9436981b188c5234be787760c8253dca7b17ce1a7c5e64a7b8d3a1a9c5e84a79890a41e2248c5d5092113660eb9610863b011c26c831c94eb11ec85a4a0f806a369c4bf91b093ab149c0e2930e92031e7c3ce86fd0e72464c2ca807291f706fc8d493da91d300c408183ed297923960df802d00a923261be859b25bd221e10382b523421dba214c4292b75206635794949023094c62d47a984ce1852368c2670da25d323cdc2cb26211dbe2ec949c8ed3179483445c78d6a0bba066c0cd29e102f605e807e8883421c918856886270ce423794ce842b20bc7594213884e0eaa102c52106ee1e6a087c67d25b503de07b92e71cd63764732882f0a6e373c1028e5f0b8e13940178c0c81ef39ac07b8dfd0ede3a049738dd906d60c4c0608213042a043c436937103aa4e0c220431381ee4b9c0488e6b06d6376401a8dfd0ed203040878087021a1ea471e95091cf65d5424383f308c60c4c55647a9abd65d52087c0350e121c2c37e86f5254a4a640dd818b2dc103de17c806b251200cc735836b25ce376441783850f3a043c8c98e7b2a12021c71e810d01ed1dbe9738e6b105e08d411484e503525b840dd8d968ed31da46ec8e6b0f5239941bd80350edd1ea66ec8e6b006e1ea46fc8e7a8f5339ac1be876f888252623b4c0c104225d0c3b48e0306fa110471e8ce904e606b23b4c34d2e3239941a3928900660bd4735882f1cf6149c40794930f3e38f4a6495eb1ce503063b4876f1d0603040e281ac8edf37ac3b4c7690ede03040dd8213041e1ea4283816a8f5303040dd96e08edf03040dd8235045206a4b7047698ed203040dd96e1034a1dbc0e08f048edf1da429b882f1dc11da60608769037e37ac3b480c10ede071c741476f8ed201bc06081cd1c591da627287691dce03040dd8235045207046fe96e12b0a06a23b4c537105e417470c4749905e3b1a0fdc1fb2c7d1ac68bd92a48cef29d453c869b14f512b62e781970d2a1cd440588868883075c0f08e88881f07741bb956a83d31a5434b8cfc818307a47358c411dde03040c581dd06ee55ac0fe8001006a00f43a18de71d8e1bf4b9180731c3107a6060818b188220bc29b85a1034a07a4ba88e5f1d7e0da40ee80352ad507a66fa8dd903ba07a485c42bd86d214843ee87a90ae61f9c3a4919303ba4b5c8d8808b03fe561c15b94d908821d64312881e844b0da429085732326077496b91b10116)) (q (ReplayFast.packedGroup 6 0x126c7f18ae11fda0e8417f877d0f425722570ce291c4e4c7486790012daa38a418182ff005e0e6c78d80df19bd2b7e28594a895bb00bca9b4ab9a61651aca474ab58236582254ac0351b4926c618784da92d311bc3da49379bc2481c2c6487b8c0217f462c46c58d8a1ea240bc3fd2a7520463bd83089013075c83b480385c2329a3c9c23909be3bb23a9d1e9276e05a2399c043030e137a395c37507ce4dfa207c1cd081e077400091c68ccf18a42f086af0ccd1a2e34a861f2941195636485ab84b6477229dc53b0baa13b4456880910061f343f484a90b5624da15ec2bd2c7d194e04793c48beb2514351894084bf0684034978304be059204dc06d007e026a173d5210f250abe1ca83aa85370b14177421187b64642061c0c3014636846b282111b460a6c69086a3055e0b9c0b18d9485cf22b40ae8c5c855f1a8c2e78bbd04a6200c40587e9241a316c60582af165a029c6bd84172942194c30e93f91a750abe35182531016483462d82e718150a6e14d8c0b1b42028c1578b2d05cf0f741eb85f51af50abe0938ab28537368406182111b46359435185cf04a6481440842119b3e2ef46d08d650146030c14d8d210ba6094c10d87530e4a155c108840715f10a6e2ab86c70c7a06ec23689b3136217b43338c571ea618ac1b18a950011030e0518d650186368c5de8289053634ec690862f0bda367c363921484231b1c91240c385462ef2051cda1014634846c580c31b160f640538d7a814736846b28d8b0caa174c129821b0e9a1dc46b286550d4e094c17382af05660ac467b8d3b042248ac05145f5a816360a061c3df1659028e4d989b107b20f7c1e98d7b165a360c71d860301860e4c05193fb04865d942fa465585362ef2318c5e32ecd18b692c80748b831c8cad34579a7f60c8225dc5e50f5111768ea8b2488b3039c2bc424b803e02a20f7c24b137102e607384ba80f31774399404d85961afc6fa81bb05b60bbc35d9235027204cc096822d048a4d5422c861d0c521a2c2fc8079009a18b405c8d0f1746310c58d8d49040e05cc15489b9035a1d2c5638009254207fa05cc5f901722e2c5d48ae116be081c2e986a102e613ac3058801158e419c5bf40b987be1cac587404d8bf2344c5908c451a8e301c5d38d55040e05cc05a85d9082a0aa44dc81ad0e961d4c3768ac70dd61c9440b81ff01ae042c32a8743009a5e2a03cc68b08b218a4318863305961afc6fa9235244e04cc096935505de091409c86bb017207bcb2c858300f20d64218916113c507be31986290c3a10dc34185f901f6168c2d285370aa61564272843103de2db45ab8bd717322bb40b9848f0bba2ba43e784a883df11740f78c17156a2cfc25dc0b50af1117614b828f1a5507be4fb800915ca11fc0738c1d17fe308c2ee8969269a195205cc68b05961afc91a8df5244e0bbc11684590c6618c4314861d0b8204cc096822f027221ecb2c84bb086e4d5407d8431157211740f78add15be2b9c4fb81ad01722bdc3508afc817300240738579204e2b9405c971a95cf0a5c1478b1695cb27dc004847f20452b7e57283d315cd2b7656e83df15bd2ba605a953495bf0f5c5df4add95ba474c1ef83d7181d2b760b9817507be30c255cc46306b20be495d487b8c6218cc2c1807906b21aa601380a88d170b2c35f92351bea489c177822d08b216fc31986310d1604cc09c86bb0d52160c03c887b06b11aa616586bf1bea1aec91a8139026604b4177922726aa08b422c85bf0c6618c43458b1f0c52596421b81ef15ba1aa455c89f71bf6002256ecbfd162a30e255cc6a913ee2ae459d86a116912ae61ef8c1318d233e46a28bc890f728044ec83df11111a2e2be8d8d09c60be41bc8359097715642d1445985961afc6fa9235026604b49aa82ef048a04e435d82db0d1a5e1434584370e6215f403c8459163e2bac24d855324261f9425d887b1b6234945ed8c1f1b8e105435485d901ce5da243dc87b15720a5c1488b94957327dc7a986450d42408c60980e7179121ee5ee8c211a0e35145a446a9851e0a445ee44bb98d230e463c8af115b9116616586bf1bea48d49138133025a4d54bc2868b00f21a34177824502721aec25d84590aa6484c90f8d371a1a1aa458d8ae10e572bec59146a987be34ca316cc0718060f7c57a44598ade18b422c8bf7180e30143fe87d30e9a3a9222cc1730bf215bc22c8d4d1a262c8467587fd040e02d4354445988b2343c1ef8b0e88b305cc2fc856f040e116405a83df1a86339c3fe86a9857e1d6a22cc1730bf215bc58e8b0d10f61ff415f857b0fb211643b080bb163118b65808c4307be311225dc2cb0d7e37d491a9227026604b49aa97850d1601e42b7868d0e6210dc1778245045e04e435d85ff0ce2030416d862d0d5212ec2ab855315724b542bd84590e552ae634693550d1601e42ab85530ade18b421b85f30ade1cac55c8afe8e5705cc56f82bb041217e45798ae9016a089c395811901ce2f041ea8bc695ff3a6c93444bb85b619c435f82cb1bea1aec91a813902660bbc12297850d161a3421b9227025a4d54398856f0c5a1aa403c85ff0182074c32085a70cd62b6c57f857b00524b5425d8c7e95ff05cc15d82090bf210dc2ff845914662b7c2e684bb15e62ba405a920095d32d145748b3916862bee35082a913ed2bce58982bb0412) (q (ReplayFast.packedGroup 6 0x227247ac4c5216d238e2c285a491bb08041228185098a41cc29b885d11ee2d0c475890311ea1fd4170848f0baa238c253c4a70f9e1bb410d483984022174133826311fa23744818695120a246c026883892370804131825b2bad23762ab89c311b908060c284c520e6217410090b705c2246c2ab89c311ba244448e8b4718ca48d488689090ae224a24e1c4c5216e06f4839491b90ba131483990b705c2262c26290b7069e009c17782c9058a03fc748896a84031314839885d06a20cfc1008b490ad2158c59c8b3b1236057c2d5491b804e19566fa891a84031314878865505b60be4872836520e600f466d882528b2080232ac6550b4a270c2c284c520e60be487290f106ca217401e8cdb2ad617d40dd850b02f5270e26285a521e2061442e8ddf03aa0be48729073007a53ec3879283040226ee17090b6911306fc66c4655898a21744818889168623ac30a89bb0b62270c32a4889898a21742d286550b0a241434b88f1027220e232accdb11c116ae16381d711c1061617e82f92412137c0c288e119b6131627284c50b5622244e485570a9e195417e802905f2280490481668cab16ac4e4854f0aae030426284e506a20cfc17e802900460d1c4f684ed0caa17fc3149313242205aa26dc57d09b519562a7855710ba280c34e89fd16aa19546ef85a48cab00a432a816a96ab0bf417c84df140b08b48ec4a0385fa0be45029209120927f617e82f9130e482447549ed8a9e217417e82f913da136c26f857d045a08e44fe82ef0d3a26124e4c2f909ca0bf426285ab1112272450184db0afa21741928b5694070be450084ed13da37ac4d149c9911216ac26284e510ba27245008b4114061a844ec813910bd272617e82f909b60bf417c92090afa23f448186951209222627282fd05f2222426f822d24e926ee48186991209222627285ab005222242ab854f128e059a444c4e5098a21745018889140a1a648ea89869113131450185ab09ca0d4419f8889130e18c42b5804d10bd222642e82fb05f21a944ec8c6128e622244dd83d113922d1622883c2923704dc05445ab89ca131417e82f913fe137c1168b490b55131626284e506a20cfc849891a962313a447c491b898a16ae504860710b91316272885d005203042d58b1116aa05ec0b589470bda131448d8b4509ce1a744fe8b538bfe18a496a491b931e139c4c244c58b562d5458884e502f6251c48d84c1168e13145a94b55962216ac26084e510ba155c5a284e713f21a8c2d28b4713092d1658885ab09ca2d145a68b5d10cd1dbe123876e968f319491a8dde9237248c273891a968b56b4588c5ab09ca0be458884e9064a2682588c4e505f20c9447645ab8aa62d545a78b1109ca169425e855309822d545a78b470a9e030442e82fd00520bec00e85ab1bbe06242ff91fd2a762d145a185f509d606ac4b64b458d060becaeb801d004e0be47cd8133025a5b3a2d5cb550aa6575c5a7854f10ba16142d58b4309d628545a28a1896ab153c42e850b16aa2d7c2728b5d246a2cfa5aac4bd16aa142c2a7855309820bf417d8b671bbe47f441e8b6d908606ac4244b6790ba1614437886b0d2a219a5afc4e510ba2d5c5aec2f900ba0ca25acc86b10ce1a8c4264b57935626bc34a89b296ab13942d245f58bea24c2262c1bd05f241dc262906a96872d0c4814b11962220e25a9c2f9215e131485d4b4f805252a25a6c9a109ce26aa5a4c351067e48f430a85e30ac52d065a08a02968f248c48e84eb11b92d1634c898e968723ac35188fc968328043518986967f25e44d586a3135d2cee5068a090d46262a59cc9df141a1a845044b2d94221a745044b2394221a645064b218a12269a58fc10320392c761b88004963726ac58cc3d313352c5643f83df13552c462758866961f180411e82410bfe4a52581c33f00f92b861a8833f09725e6a42ec79505f221742728ae1011e0ca482e84e50b4e269a570c715162a0be47f497251fb9217617c8b1510ba3f74581900720021e540488e391c6e2c3c38a81a515c227cc8024ae186a20cfc0148023068e2b842cc938902d24274907856290bb2c445878b030f2a023c58c8b1b005e5bcc181849b005e00a40e8885d2a912c6e7c2952f1efd2c663ca808f161e1c5458c89f31f052c6658c8b112c9e2c3a58ccb0f16061c5417c9135227654bc4f99138961f2c0c8a99159162a3fa4a97915705f2448438a834f004e51144fb827101fa4bea581c71516221e542b781dd161e012c01793a50122283c8c9818b0f3a523c5818b190b4607ac49e4b19805212e48554b0f86ee1c5458a8795161e4c2c8c9879d070a3dcc0478fe8962f05c4563872d03291e5e9c5879709d23a6258ac06f0f2a024406f8b11004e02ac1cd95a323212c4e0df9698962343dc5888fcf0e2a0be487581bf03ae5cd44074b118e2a43dc4f9905d22252c3e19f82f91fba4ec47b347958f2a0be4584c32710a11e563ca801d01be4eb2582c2f906492c0e2d282f905fa136c89091532cda4562580c193141d2bfe4cd958d10fd2bf64db89bf15f70bec17c83df07a62204a8b89b495f317a425f4af785f6009c06f955695eb00c40e4919500e52bce44e895d052e264a022c0db00892bc602196f495d72e74142829d17512ba603683f92e392b9e33c863a95cb02c4b3e80a895c312e47e484b5097a) (ReplayFast.packedGroup 6 0x136c28d812d0266013495980230b46066417d82f909e208ec16383cb1bbe13e459244f1940a0d44014834705de079c2788c7e8a37008c262866b0e6e074a26dc01d05f204e409b9579161113160dd81990046217419f84c50956013403e81d2898b4d9c19f801d05f204e409b807d2af221ac32390af1f5e0024a2e8f488333008c2d38198848b115c50d421d85fa0be426d419990c6008c17c85a70332023c62941998332073e01181d28333008c2d38023067e24840408185866a3e7483a81cf20b105ee53393668047131417c802321ca05ec0c2818b069e0d1c0138199025a04e407c902f21e2203c3ce9193245a48fca1b4199803a0be4af995fa8047066410e80230b3205ec122885c895712ac28d89eb0d2a279a28dc69b0d422872255ca1514321a5c4f144a7919622ac4b380b9110909160f58809128a250442186a1027224d20ccc023030a062c2ab8198843b05ec1338185031600a4b75402386a20cfc01184b90ac5008e0c2818b033205ec925817b140a06140c5855d098a14dc17e834705f2145c01184e328820b1c8ee8df5048a254c4f885dd09561f3c376821c804706140c5855d28e205ec1a8833f05fa008c1a38027059618a46fa82ef045209949898093015905ee0c2818b094e05ec0ccc029217905ee0cc817b094e244426281bd216d129e0cc872f094e07440c284c50a6e21740b1898509561f3c39a87fd1262146c4c78197009609aa28dc3510e5e0cfc25381630ac61fd427b851a8ffb131429b8199094e058c4c284ab0f8e1f441a8872f067e158c0c287c9130e1ff42b785a50a3706642538163130a061426285370956261c3e7873503160be4865898f0a36095ca55804b064d1f2617e82f90b024602397c19911c1129e0c2818b005248640c2818b10ba0d4419f802902d2129c2a99093167518be004827320550806073901c82f71314839835104020cfc317856320da16640bd81bb29ba3e7440497328c5f08040cc81850c5e23840c5802902cd18be1008185031600a4317855702cd18be72f8e61068e0cfc17e835100464c4c39782ef05960b14317472f84b620e2317d05906a20d3c1a3802705de4774164859301fe21da100c4c5097241ca0ccc4c510ba0b6c100862f20e6066447188ea83330be4317906b04020d4419f817b037641b4a6e8f9d28ba06140c5802902d218bc10084c520b2093c29b81990e5e432c3e488ef095627e2477c85d0d460a2c478935512d9238e2828503167d18be317818503ee080442e88e3164623bc478850d11ed240e4818a1d0d3e279a481c6a50d3227aa47bc9af0d3226ca471c62f04020b6c42e8351067e238c2b188eb96422cea471c2010c5e06142cc88e3219623aa471c85d05c207d416d82fd05f217d48c197852b4a2d0430e8635086e05cc47188f712361a8c46e845112da23444e680bb08b222ca47bca1510d625c44f3812f026a22dc46a91d3111d238e35286a7142918be42e818503ea080416d862f11ee17d44718b3a91fb246c50a86a713cd23de63087f528e623d601380ac8c5f21740c281f70402009c47788f10fea51cc63080ac8403131442e8201137641ca100c18510ba080447a820f0bda23dc96a86290c5e23f40fb9059050e25b434e897491fb23bc4918557141123be34e88ef125123de73082e11d2523d60c288eb8316129a41cc2fb18a2009c05745ab879e2712253c029097205a20c2c839030a08062f085fd06a20cfc17e82fb00460d1c01391a72196491411493132c55061610088390b560614262853710ba0d4419f82fd05f60be447588f503da460c16a85670a2e52549e7815d094e1a9c4ef845113960f3c10989bc894f27d4500896d12aa123c12382850bba129a47ac85d030a080447588f511ee23f428889aa91ef1a744828511136523d61a8833f0ace23bc50448eb840220e442e854f165a20e40c2853705f617fc314821524810806100818511d6262c288897891c3155c4c542138bd6084a41cc201030a217441c88e091e3286434c8a1491c308040c2885d168623e428688ec8b5706142d588e111f2166440448ef8d461a7450e85571421237642e891b0d461a64a278a1890a321744c9898f0d2a1a844cb944f130120260f088088b57061419f9021034a21442d54877a0ee402c0f08273125921460d285110122214241cc4b906a20cfc2b185110a1e2cfa135c09116b108060c2885d06a20d3c19f82fb0402098c13582ef047a08cc16582c50c7649042b185110a1e2d5a135c20104c6061417782c705960b141358ae1034a16ae048886284d70bf417c85990aae13ec135891d125224242b8880884d706945b6905d01210806014820111f2155c2a781668403061442e890311f2166410088fd0d2a1a8448288f105961a3c22888ef246609941eb88768403061447c859909ee099c47b82ef23ba1aec2d588e1120a15c483b4185830a0804262907310ba42dc17088f904c6262a0c2c4c520e6217441c81850aae42dc4e182e11221061641c818502f609ac2e9c50b169d09ae42e84c520e608041358b4304ba26ec4a58911054e42da135c9bb1325061641c8201048a061426290730a6e21742a988dd04d609745a088f5142a264c4fc89570ba60b8424784a692371a8c35289e291eb217441c82010aa6237412e84c520e623d4170894b0552)))) (q (q (ReplayFast.packedGroup 6 0x1a643338b230cca26ba011c2db10ba008c50e80bb167628540bd89f900f21394273821d168101e60118a1d10ba02ec16d8a1504a605ec4fc8b3f16760be403c858503b617d43ec8735064a14442228b4280f3008c50e885d017623f416d8a1504a605ec4fc8b3f0caa273c59d82f9283a25c41eb83cf064e0c9444789c1009613e428880a716822d0c03c895683b72cec2b785850afa17d45a081cf82ea1fda0bdc85d05b602ec59f80bb10ba0b6c59d82f91bd502ee01180bb135e142458240bb804602ec506416f804e073a05dc023017614344d740bb80461fd44d791cf005205a205bc50d28e501e62748173050a01e2011c85d0d4a008c0b780bb016e240c0bd97850b6247ac13540b78176008c0b7821703b6080433287c913661954bc285b10c3a18d483491eb11da26644d0887f133625844d1824f02e6175c05b85fb071a082415891a48403076c42e82fd05f22c8c4de89f10caa460c2eb89a7139627fc8e785fb071a2c4424790cb12a6081c3b7874b0ea21bbc3e6863f0951076e42e85e320d2076c59189bd1116195427840bb804605bc42e80bb056a085c16a8201164619944d9420186a20d1c17c8655048a513c100861d05e20b8c27981db0b210bc61a38b050cca13f48f342e38ade269c47689991342266c4b0857d0bae0e34104951d13450b568e789b3040216c48f589a6856b217435282d484d70ad413540bb804605bc42e86a501760b560bd95ad05aa09ae13589d703b7076c2e942d590ba05ec15ac50d133909ae24d80291bdd085e17d85e50a360eaa05dc023042e05bc42e8b23127a233432a89cb0bf602ec4d391cf11f2432c1278171110e254a10bc02302de199445041db8aa612fa0d5c2fd05f2268c27d88ec82df217435188b28217042c2be8585168205d42fa410b82de217417e82f909c62d040ba81730bea2d0c16a87048047217435182db004e0a8c0858b3b11fa199c3e781ab259202ac8c3896d0562076c46882d708ae363401141db85f6039c2e08407075506ae42e810b11fa199c3e782db16760a8c35182f9025623440d582b5014e38ec4aa826b139a081c12389b912da17ec05d874b0e9a18d43ab87712f0a0b8c0ed85f483570a8c4df9187082e25b415880e70b81042e013810b0ed2432c057410b804e5e3a011cb41042e17e442e88fd0cce0b6c59d839b05461a8c01182fd05f6101c1d491fd12da0824158826b014e223412885c101ce234446e940b0b0a27342fa80b702ea089c392810b03564642135c2a3004e2554054824713721d2c9278c0d0e5d085e2fc885d0cce23f416d8b3b0d460bec1d58c630be23644bc28955139a17d4103824713720acc0ba874b0eae02ec468820185ae465a075c3d11335008e0758023004e02bc3b480a882f7283435289de81d7432c011c17b0046217407585030b4e2cea075c17b10ba140c100898f13261a54350899713021f3c8c3821702f6080442e85031326263c35089810d2a265c3e7802316764d9c322863f0c8e0be44ae826b117e21444f4857d12fa261c17882f9203a42bc00480eb060e570a135c95d01ce1c8c523420190ba140c10b833f11fa199c3e7826b00fa461c47e812f040109ae42e850311fa199c3e79187042e217428188fd0cce1f3c0bd8b3b003a0804095812f2af209aa100c8730d4625b410088d090e725c410088d48f9f0d3c01380fd048a03e2333c8f10d461a7450e45038a061f3c01187fd042e05ec42e866b041e17b45a980270cce265c34d8981084e02ac41c8980907b149c1f487e2907304d44264667841e17b45a98027069e03f434e866712ea109c0558201025623623e7c17b10ba009c17c80af015217ac71d8839084e1f3c353866713be17fc31480c125a91f3e4be83d313011bb62f582fb0755080614482008a0705ec42e8027131e140c3768427015e217410b817b131e140c21380230ffa009c3e780aa8ffb17b450947cf8a060d3c01380fd12da0a2480e80e70e5f04ac46846ed804619aa281c0270cce278c2ff86290dda030496a85eb249112fe17e85e30a0612fa376c6a71411199e33389eb0d3a278a333c6a70d3e2862332c2f90a1a0c9232ac2fb05f22d1210bc6551166085c8658896842f009c10b80a90caa22cc0148c6120d2178c4a788ae8cab19540bd889d0046217435186a70d3a22dc45588bb0cca17ac45183dd10e6199c455465582f6227442e851b0caa22cc35388ab084e228c1ee88730ccf04d4418465582f6227428d802310ba1954455869f0cce22ea32ac17b113a146c72c8873084e228c1a7833f05f60be4b6c822f25760f44453451b90ba0d3c19f8027116e10cc35188b3039f1da4bc7417b839e009c0bd82cb0ca9131612a8b1682f7073c09b817b00460bec17c84c50cd6121c21383c3137a222c278c3d1139513160e7817b00462174262833f069e10cc3688a0914221a5450644c5a01228320e7c17b10c605ec011885d069e009c0968133271a02a4964820f2416277c457896b119a039c8188e49203a4b543238a0d0c52432c508869b1411066616396e882f7073c5818199098a05ec27b826700460d441a3804d0b4647742cb44db8266019a0e7c1cf02f70664262850d0046136c0bd8914898b131426d8023030a248c41e8133027221e41ef891689b70cfc04044c58046168c0cc84c50cd6) (ReplayFast.packedGroup 6 0xbe41248453046e08a493482512b1216dc213831c84a70be419342518f2a0be41274249803a1e5417c8249049f016c19342498bfe18a406588f484332c1400e41ab89720b520bdc5d90ede4d3432840eb83ba00c486340cb85fa0bec257407983e6490c10c401d934e030403c80eb003a032c35b84570045032e07580cb133900764bc899d13660074065c9ab162a267417c83d9133238ec58c401d8d3e2174014801d004e1b044d784f10d3e217436089af01962084906881d0fd2187c20889992936093c12888ed10fe143cabe40cb9d7a092421b843b11860dbc4cd407981d61e5403c80cb0266269c060846116a5032e03c80eb133a26cc4d386c910ba1a6c92589aa80f326bc03c80cb0d7e269a065c9af00f203ac4ce80cb16361b3c4d340eb934e03ac47681ab05ca26ac1cf86930da61b1c35e8979135e26cc30f82530a0e05ec160825712650e7e07588ed05ca26ac060885d00f226bc0f689790d3a26cc5a985eb09650b9636695ac82f701e434985cf05fa0bec40e87e902f626642f783ab23c2101c29b864e84af0adc30f80790d260bec17c8ebd04ae19d2129c2b70c3e094c03c86930c0a0bec17c89a1169a116440087d11182311c75e86751266095e21b856f07860e7c4cd8443118507b609c879481d71e5407589ab04ae0b9425f89af0d8e217427b869d03ea26cc0f68932897f03ac4d589a105f60be403c86930da61af44568979136620040fa87d1118224cc75e87c9086e268c1e1965d09950b9627d89af00f21b4c4bc81f503ee24cc48a87c91346058c27596271299095e07589ab04ae00a400e8027097e13ec4d780790da61af44bc89b3113e0adc30f80790d26173c17e82a305ca1dcc3b888050fd2182c345865109ca266429b91e089f71e5406086c70bd221745a989b30d3a13de09c8978897f03ac4d589a1097e13dc10989ae89ef095c014801d004e01e434986d30d7a22b44bc89b310160adc90682e509e30a8c44f44bf81d626ac259c99902f70f3c1ee8afe81d70bec17c86cd02f601e44d78e59234e21fc11792bb01d512be10785ed0b9512ae31485e127550c1e06586ed060d12a6139900e894f0b8c57e958d07b216aa230c5eb0bc20b8a22cc5d109ce182a22bc5e116a5084e17d821288a717ac5a94451838606b2222c2fb0be20eaa20bc5fd0bfe1b5a05bc0b713951056117823f03510b8e57e82e307ba0f6c4f142e3910a0b8c4464307882a220c1838880882b105418383d5136d10564e283db13690e36065831d871a0c744e283df13990e36442888d07a6220a065c34f05f60d1c17c83c32576032c233436f85f60be406583ca863b0f5c1ea89e2860f0f441e68884858315c41604023804601e44c942f186a61182100c23704010b8e1ec8afa808b025402242d58a6212ba15dc1bd294d0ad616585c684f317fc519426b86be537212cc2a111ad0936018830284931a5c5f9424589664fc210ec5e10d89086e1bd831c80f318f403c4217805a4cea027c02d009d082640a9712840f0dc49f14201845e5b320edc343283d05be1ad979e821712143834109abd6577a05dc2f506dd02de1eb888a80f3008c05d810900f226044c580b704da25e42869274816f262c43e80b707b625ea05bc0b712f101e60848023017605bc03c89970caa25f441c897b07a221f2084c0bb021205bc01381370155042605d8079069e0bec1a382f9021208ec11982cb05920b140ed89eb12ea236423385e7079625644e9829128c1042605d826705dd02ee42e80bb0d4201e40118201132e26040848a1b08a225f41eb883910f9042642e80bb0d42008c1008981021204bc4264109840202ec01188bf12ba188c44e8af3148e039c3b287670e9e1c94084841712f6042c43e80a7129609344dc410b8576082403c8023132e217459d810b04b1080642e80bb0d4201e41a78029003a009c100821709562ce442d82cb009a04b40998917119603e444282ab040e259c1048623057630342538765086e0964b2c8d8d0b0a27640ba8934842f21743508201069e009c0988139026e03e441a886f105a085c1038848842f02d416588630412188c14b82bb148e11643b2843704b259646c6858510be05d44214201915604e441841ef858a37d2094c6eb01ad02ee03c8023131e28641658df512aa02ec15488b28177008c4c78955040202ec09481ef111904a64f18023131e01e450c834f004e04a446880f911661054103827912d9081e16591848177008c4c7807914320b2c1a780270e96493c05d888d0252234407c88b3181a46144b640bb81a21aa203cc02310ba19c403c84ab01761a544c782018272219a05dc67110ba01e40118993017612aa0edc351069e08f41628a48817704e4435407990ba01e405d81db02de26f4865820712ae177c8ea96f109ca08044d7420790ba02ec0ed816f137a175c03c91d52de213944d38201a39e13f442e8a0d0bee187c4a989f111f227fc1038249091e0804ac689cb071a1bbc3a587c70436191c2544201873623d20edca0d0d2e277a05dc0790c3626bc03c861b017605ee0b789988177217434b80790bee0bec17c899d23aa13dc28789a311da05cc865894d040e092405d899b2576563422980b310fe230cb1982c3234102ee42e8697133a0f4409b887e80f3008c4c5866512f1008e42e80230ce2)) (q (ReplayFast.packedGroup 6 0x4f9ca1b919b086a55e408681d50982006401f80410276165c7cd80a88d8b0d0419e8687024611aa29ac53513e61b841b282f50d891b86b24836505ea149c370954520e11b8629390dd2016516c7df46d3aa865b12367c47b074258ea29ac9f320de593c79e4207840e19f41a183530a6a01f4403812d25b51b16ae494530a4e1e7c79f945b0c97437479044458c8a47da205c37d0d890ed61fe8358817711141da80bb27620d7c8b284f1215102ee1da8445017641747c043b5876a023c32581eb28420784384919314524df43ce840b2d850ed622280bb0769192e222864b27620d7c55c90988c97111405d905d1ee90ed682e8f75076a3d0a222c0bb2e961b3c1b282f513e63d149d88341011e037c9d681ad00320104a9680e30cde40620d7c965091902ee272864b01760d9422281af2b5641da222d64f21fd02ee17a86d32c5a523c3ce91930f3e2ae4a1b84450176043436cd00b07ca4e32369d48f0f3a464c9d2844520dd1b3e4f9909a835f06bc407464ba0ba192c55c8365213256ac83a464ba0ba0d9488895ab22c90ed601e83b4881b17fc04b93552d5d06be17a83650f3e50c4293926723461f8c0e0864b081a1e743c2879f0ef61ce48d994d3035d1b364f990968d8b0ff429a83588d833e24294945a8d7f0df41f9929b06ba01ac2f185351ba23d1a35ec52d277d111655c852106ca523c3d287ef0ae600bc00a84448d6f1a6456a46a98136090a345c1e70b1d19eea2580f88ceb0dfc1ac466787ca50c22efc0972836177a332c37d1b564a6a32ac52b0f211336266975c8ca30df46d4864fa36e0d62321c1d72e6918fe08681d524d5007600e96528137007404d462b803a33a2311c01d189d10a600e84288193007406440bd803a02f2066c01d0199186e00e95bc8c17007474645fb803a4fba22ac01d08a917de00e973c8beb00749ff45ef803a53d22f3c01d0c55178e00e949082ff00740bf45df803a501a2ecc01d2879175e00e91b48ba700748d6457b803a15ea1acc01d06b1173e00e91788057007401545c7a91e1e7c2e0c6fd0e7223ea2dbc1ad03865a622d5c3a105fd15dea5f82fe8ae3125c2cb453f83ae003a28dc27128110e3e1d091e483bf5d2c29381c5007a0d9417a880f29321e7c3ce81df24ce50c43c2853f0a8246fc21a9507093e12943fb8643071d03d6b548b2e801f09cc1f7811327e61c2438e8739001e03d21f8c1bd0a52077415d86e723861ce4387875f0e821faca1691b127e60fc40ff95870aee04443ac82e1103d143e1708ca28a1311ecb984507a6fa1c22281d355291913ee3cf879d0e72464ca0644f7a91e13d63cf879d0e72464c8d8800b265513c659791930f3a5722259c52d096513161b2880f0f3e1c749ae8003296912fe25087df070912ce2cd820680234c5c1f680112cf112be0de827303ae2cbc384871d0e724d74007c00f0361129e31c8282883b0f9c238841c891f0044a964461874211eca5e44598c025b2a22bc327109d114e1cd881129a5111601b836517d6523a21dc3db0de253fa208c3f328fd06be24781af29110f4e170820287731ce48c98594876b11ecb8d439f820e4c8a1c6c1bf24f10dbe32b93c286a300d41b5879d0f42464c37a8089010e369c2629392869f0e143cf926713a90d1e06d807e867f0074505420d8c8a20f2105c20b041a1b820bec17d09ea481a183c6612dfe06eca6342fd8bde4c0217dd11708de446217ccd611ab20f4c6ab42e98d321a7456b42e58a42373a171c3c125010b064e3938d08062d6a15bc291051e28f2158ca9114720a3c542418789fe21d20c0c01d0302061c0154257803a4c44b71868c84a70d94a884237959a13b45684225a9b6481c62c421985ea0f9c9a14189808206220fdccfd0dbd05ee6628cc309d230a2065c29d02f502de1da83b8805307ec3d2879d25061fbc1124027a8223f12011d59f2ced0076011879504a6017400e402386de00a406582fb05f208640138023016e095c95d860d082e08dc96a83c30cf6122436d425785820ac412b8173016e086401482b713fd0ac601480271315095e16080cb004e008c10c80b70c1a00a41588256858300a447c42578052222c0658219004e008c05b8351068e0b0412b89cb07aa00744ef84fd0d7216340f542c184321394065802700461a4c17442b789fa0072158c2fd05f60adc1588a1123fa25aa05bc0290196009c01180b70dad095e01481f5127900a610c80290a1a0072014c0290196009c011848b003a0be457b8326805300a41714251870a1cfca594029803a0b04128802904ae11140b442578196009c011825709161b6212bc0cb004e008c1a7833f0d7a10c2128c21904a2141400e42518432095c17280b78196009c011801d0dbe28241288655016d095e10c80cb004e008c17286d683db53a480d879c804f032c0f6801d060e009c12b834f067e10c4222436f84a2007218ec1790b21094e129801c860f1e54013813301550b8e17d82f9094e2bf417189e3079a545c4e642e58a12007216ac05d0351093e1f383672b81092601e872a84270fb49bf40cb803a009c1278251042617f405480cb0cb2432a109c213003a0944124838c846308c411e82ee849f00743ca82f9049e084c124830685830b043ca4213804e0074128821301550b062888b5c84af09440544249803a) (q (ReplayFast.packedGroup 6 0x1dec388938727960e6c91b900e849b0e6ca41420b8b6e130c1ad852d06fa174c1f984870012403c91681012a5500de2db86b31e7600dc182852d0416423405b835b20da0ca43e781bb2eae1c5430387710bc6422c4c1878f264209323b8d357135109363c3878f0ef61be43b8824c8f9f16dca7e91910df60e6c3c28e871306422a105c5b70d6641b43e7835b0b6e1acc79d84e509724e9c0dd8371041653f23e7c6b30b6e41b425985b7096d1ace2db86b327d63d623e4c22b29291ace9f586b309660d6c03785b7060a14b419387c921e24bfc3788785130643bc2f187cd8122213a3e4ceb70a6e08541ad852d0b3212e456d84b10ac6002404890f70cc6196c17085cb152e075cb83826523ba29ca359d78d0b6e4f7c7ac44c3896602dc2cc852d0b6e130c836939724c61de408186b3201d1e5e86e900e8987130c259475f8c0217f40d28d8e8d9b048c3ff44b3816e16dc259952f1fbd12ce2db90890b6e12ca328c40b0ca1131eb5493ca816f16dc05b84c721111ace8c993e7286e0d24a0b40b7898e16dc846906d0d663cec82e80b70f2e041c00446b38b6e131c8368ebb016e5c0400444c7a0ba16dc26390ed27d602da263d05d016e130e2db875f001112ce9f590ec880b0b842d543eb8132025c20243a58c521acc334433f80da0cfa16fc6b3292902de2db8fc31fbe3f8c7d087c9001216dc70d8e17007a0dc417a88250d9a1c2438582dd05c20b7c3bd83eb0f123fa41d29507086a12cc26384c3016e3f822d5c5ab10491f262db871d1f411f1ebcc85908f2b05a424b8c728ee7328402e8a628e6308e49038eec8e3b06f400440f38e3a1bf408180f28e3f365c0818a4488a306fc2284365837e1cc205dc80f2ac202ecb4c803106ca203ca59871f0f3a176c8c98785233610d40ba81c709911dc624d97028edf04040d6463f86a618fa3b4c1011ea51d9e0df97408ecb29ec5d646ef81be1bba3acca5303ee2a622dbc5b70eb202ecb9281ad038602ec1b2880f0c5a1e7408091932dbe402a3acc5b70eb11d7e08393bc8eb35c9483780bb06ca06b40838757838618b23a8c10703591d2eaf4871383923d4a2dbc7130b6e02ea39ac1bf2bd11c4e58980ba8d7b0434b0a4503831e1c4a204c68310250e9625183a505fd04661a4938c817702ecb9281190e960d94a298fa506fa0fcc2438735245a5bbc38a43b3a7963e1a15fc35b0b361af2129c3a72581046605d82530a06514c129874b0ade0d9417a95c90f3e1e743d8877b23261e148cd94372a0e10d415f83b302ea10241d0853505fe516c2508118881302ec2048f9c84a702ec3a5836528a6094c7d18fef1fd612cc7f98b370711094eae4879d232602ec3a882532e4a3ea2129cb2f04a51d4605d8b2f1f391d3e25083a129c5140e4f98fa2898b11c4b6442538e9614b405d803d06ca0e14a7982530f3a07542609193286e04340d684c51f0e4e3428189c68e9b0fb4b34474b81765d2cb928faa876b14c41da47478a5e591a3a0c529258d1cfe93a9344830306046ea4655960e017459443eb87d6195239ac777082204341d6925b286d1cc6080862c8e5f0724316472987365c1238cc48d158917e694887188617149ca49421787da4792105c02d007a0bd437d86fd0f0a082c18585f9042d1c962408f848e470a74540470789165982382ce2509623fea377c4110eee5c1c09092ba8ddb202404446eb8cae1b5a08cc1190fee1f5439446e187f2433a186c37d007a464c3c28089286e07540868591061a4ca236cc52d119118fe01e91930f0a022431f94368d9f073431646218c422cba266c02509991b3659785ab8e8e1c3a29ed76f090e047c39880c71f6d10260e0803d0a4e0d949bf9731165e1024939453586721b3a087c40b021d114e97c95f283bf0ca452840bb8176077c184d2ad012e0fe439b835d2191077e29e853503be0c24a299070861303dc05d80f103760d7424387e50d7e18f4a2f907683bf514c29a81df017603c40dd91c106ba00bc29e836505ea114c73e8e790a4e0d4418487912d861dec1f2846d26a6534a29ac1df0a7a14d480b9075017614f429a84531f764282229c02f08a6435a0efc53d01764cc479b853d0a6a3d0c6ed8dd703be06b229ec0bb06ca14f4956810d1f5914f64f980bb0a7a14d407881bb06ba01ac7a98b2f0e121ce40eb903104e6003c15d935b220a444428f85e28a7b593c29e9331017514f605d873706ba14f41fc809721924ab229ec0bb0a6a03c40dd8ab913e6075c7c0882f1ea63cbc0078f79090e1afa29ad7a5017714d405d972520dd14d682e80bb06ca0bd429a880f185e1e7c086853d0a4e50c4a2d86d88a7b27cc29ad72520e90ebe06f966f264d02ee1d780bb060a13c606f808f00f60c949da43afa0ba0ebc27891ab1e7a27cc7ba44f181760ebc82e86cd22c51246b39943a875f0ebc82e91ab06ca0bd4b928f43101e12843cf92670ef60bfc293853d286110ee25085aa875f417405d83652b563d044f98f7c81771b8405d4207875e124205dd05d017614d4103964909e1081e05d803d0a6a3dd484c96f3166e534cb619065087502ee05d952f040e1baa278c4f11e85081e29a90750a6a4d9c05d8b2f23261e74a749505220a11b423f820722251bae82e90fd0a6b14d4370d3b106860cf404780bb06ca53dc06f91930f0a) (ReplayFast.packedGroup 6 0x36a415a804301b622fc10f82232f4203e418a959901be019c055839b07560e5444683a510ae23442b083cf86ce22fc09f846d091a0e0c33f86d70f3e1e742c9863d0ef6464c0ea876b079e4fcc81643cf86024e1c00088251f450e9644783a51fc649b487843a5874a49b48818a1721f50e967fa8a171fd90c5e84b8fa7101641ca18ac15302ba00ac1a28566856b036c296837b117e0c7410f8223041e36a4bd08091062a026405085cb02760ad48dc8562862b5e8418e820f06f614b46d480db117e088c07c809118923bb41d28315062e17ac09d80a718be2a8c55283cf155d17ae11d852d1b52060c46643a58a5a024410f822314720e9400e83450ac60ad4755884e874b024410f82230a5a159415a80d101b23aac62f814129b611b482f8e230062429c38f947b00110ad609e813b0d960e9446140db863a087c111820f06f614b46d497a101b6025404c82430b964aa46f086831541036e18e820f06f614b46d4821f056a036c06f93fb269603d4acc822301560e6c63195f925520c842fc935103ce0434090812d025e5104338868d03f618f42f588570ac221363b5847529d621343cf83ef0ef640b49c38f8e8bd7223c5e585eb1fc64234ae990f08bd711d48ad45618416002206dc21f041e4fec11181532c2e057406d961d0ace0d1404a80c9114d0ad618e821f041e0dec2968da9056a0254121832d04350ad618e820f043e02441bd852d1b524fec2b0820f043e0dec2968da9114600840a581571116079c2b2944123160ad40a2456190c200aa18ec37b0a5a220418e822b117e232c2b042b794560adc516456186f6312446a431d86f614b46d480dd1156105444080092f4214dcbaa88a32aba092c05480b1041600640128099114a47bc0b5831d115e15842f585e70b9522ae1bd852d1b5258940b488a325c5037606e819b03425be4bc0804311550376b128169004a052c05480e301b923560b693fd02d206ecb1b832d07362294a6d8fe3232243c2440c37b0a5a220411588bf1182232e06f80a9004a05a4465805d0276234617591dd119b0b2ca2048cb81be02c4125955d00860dec2968eed0a6e4ddcbca8c63113e182c43785630d0e0d042c99325058e3734464c9f7112e22ba461d1dd0b25230604896b4911b0dec45f8687111922fe16b82d30b2522ee012814b1c65220629b882f06f614b46d488a3015202c400c8025012a05a4b0b831d1102024409d48b7912e27da440c37b01220514a058880863b36a496882ed2516462418e4897916e225c7f948b7820e040482848b38dbe27dc23c8d70916317ac8ff48af95d62e645c68b9b0eea2e2a455c0952946036c06280ce8417335c1058fde91473aac45140f9a7ae03e2453d5f9019d2296bca88809147086c07048a18cfa122436e489f8bd657e244ecdb71b661a746b54897820a3e62447cb6b17aa2f7a3b2cf5113ee11e43b2488d86f61634188846a90e322c445283d710e1222e4cf824327f6528c18d961306592206196831a84b3220464682591a360a346984887abf24dda442cbbb16ea0a845d542a7910a0a9c69182991add0a9e15382a11a2d22166498ccb053a328a441d3152a7e4b32440c2db1a2a32322bbc3a10aed21fe01a83751b4e25fc044487d837a14fa43cc03506d65d24a744877805e5d3a3b5c76b29d121ce193973890df4d54ad0827e90d7048c343846490bb217462544d785c24a8a0a7c37b09ae12640a787c690cf0b5ca4a4863a7ae3a6a42fca5f14c20a14531485d98de1a64638485b8b361232428c02d272921361b3925707052126af38f5a88bf117c190484387da0414977444986d6464c3cc844929d920e608292f2906b044c23894669063579c825482d875210ba410c2db2d65207e7f186071fd1207640e906a855b0024317906d21ee43b481581d70559207685790290a7e438a40ac715211211cc8454811a27e454c2399146901f52e437d86e72326563c97941b780620dacb5395d5036d202e80a909f0206547ca584801a552090a3fbc1072a351fa61b583850fbf52d43ce8001164d1f660898c3e8fab4e547d147d1820a0fb41d08a748837041420d47cfa40e163a3c3c22f078912beb49903c88c3075c13982ac88370fb41d0847b08c212bc20d476b8f3e1ec426242ad837a041415696930ed51dc68368fa1201e00c45a8475fa65e0274015441da37a1072359c5610bce48422e9c33d06924a5c2b144cd8b3214b41fc84b3099a4a5a2e4c69d17c5130e1ad85632e0e4f62259c35b07f21dc42b140f581be48dcaac811d0b9102de2db84c71fc100de01b952f2f4a02da01bc0f521ba00da257c7af00065c5201bc5b7006e03d47c684c309663e84257800889873e3470c8e1d060a14b41ad85e31d0e59ec1d483a70fca47bc004865b04e6257c2e58adb0649082e0828f8c81eb00dc2db8fe10b6e00dc07a8fa0806f0c1401b84c30416174c35983f92bd6550c86783c90ebe0fe40df85b727d60d6c182832521de43c487b83b10c0e32bc6bf8d810aae51cc219475f87f20d6c296859915b612e42b1875f0ee3198c32d96db252d1ace2e986b30b6e43bc263902a8d674fac10544c7807a131a2e9c20b09860d6c2db852d06fa174c243800903921acc815810127791ace1f994fd245a1bea105c5b720da16dc01b803d0416422c95f87870f1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e645a8bca814f2eec5cf8291171d011e5758b8b17360a2c5c6404586f602e4060859b018a088c10f87f5008a036405380df065a086c18c80e10352011c2ab85552422059c01085e6808f037c04897a10a5a14dc023814105ae0b3c08e82e9089e225c0f4404781be0244095848d01f2500c34385cb05d20e5438a89f7112e0b345148a2f03ea2892022c0b90b3603143fa837b008a155c2aa92110bce00840b3844318c6011a233d1db1076491c10144438aaa0dec2cd92110bce005c9289377003e227c055417582ea132219dca9315ae0a2c54e42e986760ba4bb08a9c808f219442983dd1055011602280c5043e088c05c859b0e7a011c02180f508ce1232023c0b90b36031410f80450e7a011c221473d827a42b40a24047843e088c06097a10a5a43742338019002e011c05581a925f2232c2ac8e9b08161cf2233c59b01825e841bd852d119a048c1bd88cd018204ec15b81ef072a172a221c85b01710e4e56c8a4b08862b0213eca591486295a0f4ca2d147628f43ba8a2e824b332c66486a31945011605c859b018a1fd410f822301825e841bd852d0122010c4668045024a20ccaf1846703d2048c09f87ff05dd07a610f80c106f6010c46688332bc6119c209852d0ad6012c111859b2f4209f409f920b05de477416591b90b960264055802b0726054c8b084ad10ae22dc5f888af052606b43dd81f119fe07a468047bb99023cd4636427d843e03041bd8043119a119c02582230b365e84296812d249a117c13e863b0b960264015815322c2113c46a88970959119e04b866e88bf010c22f4125808a02e4060809106f6010c46680c5043e088cbd0852d02ae0cfc3dd81250246119c15b93c8824709f40918121072a090c2e583bb255104960268125027d1eee0488043018a05740338157067e02e42ac804506f6012c2cd87f50a5a4584225813f1bea0b2c163920b0476165c18887bb095a215c34688b7110a22bc14b8db909da36b2457cd4b1806110c6a0488598860a5c64044ad96ca2f3c5e68bd1157a12b45c247bb8fea3d44463801d01321d960529500889745841bd827d025a112c22f88d5112e2f3c5d1828b1759117e1bd857d23960c82225c10d13ee113c45e82d704ad011605c80c101220dec02188cd0b3603143fa821f04465e84296846d027204bc07c844b1066123402282b704860eac2e5868527a20e540c5805d059a553426084ef001206b44fb8cd907161eec22f44ef910a22dc66c82ab053e358a22fc45f0d1a13bc30e869d0dc71a546b1461d99ee07cc6b2445f970607cc5d5444b86f6010c46682230b360304bd08559091a0adc1d585cb07d702ac00f840a856f0dec1dd83fb064215f423542a7a2c2222a101c715037a27da06ec8d5054d031622f818b01ba031406f955d0a5a02e42cd824b015202c4012839b02d606ec2ac85572692129c10191d118c60fac091813b027a0b6c236844b056d16060189260856f0adc2c085612546290483786e31f45160650f8a3b07ae28d2101c0c501be5574296824b017202a4012816b0ab24d242538557037602c41cd845f03160374021859b06f614dc02e954d26ee16042be97950c3a0b6c09c82030ac222dc24087651a7234723b2d2a30359080e10182ad8eca4bc2101c71504061d0c94186fd0f4a0ab403a95c91fe51d966688be917c9187646482d90246502c3b2445f818a037c22dd2e302d1113e00489f70902235206ec0c50a5a232c06e439587fa58e2156c2ad23223fa2092c37b0afa117a062c52d0172166c1bd8537018a049411d8c4902da05a404881bb0ab2155c01280212c6e02a474d83952afa113c253845b059604dc16385970c3a119418882b711472ac4557869515650ade4fb8897056d18761e29161087a215c51b445b8282232418e846d091a1a1c68588a4889f43741609570824b031429688cb0172166c06088bb02d2476c04888a30275031605c859b018a312416b82cf0592048c0b681690122155c0129637063a02a4004812b2afa1872062c0c50a5a232c05c859b0182235c8f788d902d605a42ac855723b656b406080c511ae04342cd85371192024409288bd1d36116c22788c28ecb23543b2856108f2215a3b2c8af0ec92366012953291af01b404b899f2d892356671977b1b721a646b648cd8c0657d2153c2a713ed1d963b2800891970dec58748c3a6120cea07cc09701f122ce4c4828512a122ae84b8fa72bce41ca453c2e11535229600490b7254e3ee2446c6eb27861b5a2fcc04306f636a43e383110bf10a6614c828d2a150a6653e82991511222e4458dbf1a91222e445829d052234b2445cd0f0516345a440cd271b920a446a84811a0da3e84af39088901722fc6d496af04f621ba3b5c5630aca0d1400e4237846e295232ac2e11abd036e11a80da8b2737840f385928c3b3d444fb84792ebd0c5618a80088bd73f8c40890f0874b5c9c69482851aa50c7653f8a8705160a7453e431591663d4215ac6df0cf24f0a06dc2291b8502e61bd852d1b525e8418e820f0446036c45f82b5062a026405280a10b9618743428593058e0b3409d813f2b321bac1d2818b02ba01742f5848d086e32dc6af8d351812195414f80b88d1b388c8539025020643522f5cae317720f745db43a5803e0dec776944b062212343628650862b0c74107837b0a5a) (ReplayFast.packedGroup 6 0x7c64c8858503e222540d64285a30e56444c881f10e290286015835b0a5a0dec06d8043119a5e84989934907ee0fd4a9d856b057e4c7414293c524ea119c0ae801d01420182233c46700550a1606d837b00862334015835b0a5a5e84989934907ee0fd4a9d82bf0ad64c7414285cf00ba217a142c3f7008623341fa953b050a088c23345e7a9fa01d4080903488cf0ea42f9428587ee010c46683f52a761fd493a947302d208b41158882846711dc240908a83e307c411988db03e6237a119c1f703ea241a0f8c90f11ce07c4497422998fe59ec17740db8056036c31a85f6841f166c9d040db8056179c15f80db041e08a411982ee841f036c2f38467005614b415f837b041e196c2ab8a3f044306642c9420f8056179c15f80db23b6119c0e8837b041e16d4196822105de08ec1e280910636005c00d93fd017a17c45518aa507a22882107c5e70a5a00ac1ad8563057e036c8ed84670bf25e8498e971d002e489c19684331bea4ddc11d93a881b7179c233802b15d217e415f80db0466083c33191f30c71083e06d822b0056179c15f9275189208cc23381d115d214dc10785b105060cb4342420f83a200ac57485f92f424c7431c971d230e56440488991107e20dc42581f50e29036e2f380db0bce119c0e8802b15d214b42fc835b057e5e841bd871f02ba47441428355263a4c4498985f30352108c107428595d247bc0e885372e3a02444328847109621143ba828510d227dc2ab949511951c7e2f3846700562ba48f781d10bf20afc1bd85370c72198c196822124ea1a160488a8b152e2ac43ba8aae844316d41178221078a4ff418d463983a200acbd08537263a184cb8e809110ca211c425877510c2155c4344467805614b42fc835b057e5e841bd85670ad60adc0609313004201ac04881671892525423345f9847a17e22f3c4bd00565e842f3823d04664c74b8e863580d60cb43e645e7897a126c01597a10a6e17e431a85e7263918d6196802b2e3a01ac3e645f986f614b412081e729dd179e6f680f72e562362235cc1b18321a5460b43eb87d61c5210dc37b0086233410d929100cd112e6d988dd1b690fae6b58cc703ee31aa1e7c8bf0d0e11aa1cac3fb102d0cfe4308650856f1fd48e8816c852b2ac455386a5152d0a260108adf113509a631a8a6c8353312420a81a9231205e42cb420f8122234a091ca5514d607c453b402ba0ba00aa054cca119220a1464d4045902a32c2015c0a900860114015812304d20d1c0b08060824700ac0548043008a0dec296812302c6087c1a3816102b6019c19f9599041e166c2a781ef05de477409c812d0596165c188886b22c20a247a888c70ff202942fa4289852a215c5f88293115d083e021815b067e0dec107821f02c614b40cc81e905de22dc14441238056011425e809582662b92015c0a9008601141348161269609a405480452b32010c0ad833f041e087c015854f0aa2166c1bd8043119a12f4bd0852d01be025409182b72a760eac1f54095891a112c09f402b808a02a402182690a5a0dec0ad833f03d202542ad802b2442179c631801f258100ae02280a9008609a40b0852d06f62334107815b067e07a404a863d2b32087c25e86572a76026401580df114202ac033839b2bf24aa4438856110ae0f3c2fc81e7021a5104338884c812b087c0b1820f06f62334296949721b20d142fa8099012a54ec1ca863b15421a144004315854e0c522dec8b3129109a602280a9097a037c57240a99182166c13482311182166c13480450c62153c2a88553018212f4bd08863015109f641d881b106e07c441f40a9a3b60244054821f03de0bbc8ee82cb0b8606b44fb85bd04fa1a340c9871f1e21170e83190a48153583c0544269808a23042a7859b012209a42fe85ff05d21c546fb8ef71e1a1c8471c426981220114460854f0aa2154c2cd80c10a6e09a400f80991d3654ec31c86330b861fd419d45c3ac1e142c4644269af42011425e88c10aa2030443180910a9e154c2cd80a90fea09a414388bd26aa0ba444b42698a9e166c4fb88cf0a9e166c4fb82e902c215442a980c1097a5e8474d8279091a170a054c0af065a02a410d826902ca006c44348e3a6aa164a35bca9b0d6e2b4a144c52d06f606646d4949721b20d1410f852d27f60bbc2fa809915ce54ea143c28705120a7c1498a88851329841448a62850f28b45138287145d23860d688bb0a162a6c53581f714a903164fb88b5018a36cc46ec6951b6d218e036886291b320bc10a8e191d3a379a19dc2e913ee080c19d8a6314de1dd453048c985d22322465ca9b15a21a7456a48c993ee230e1018a632d6e29ba45eca2f147a0a8451348bb93ee1d665698ad10d462a6a31aca630d4629ba2e1c1ad13ee22d43ac812484f721bc31a827b1bc2170a45bc6b50b25217e550937685330a6442f43a5874a227e6978d19052235da442d06f020e3e7207cc0f91f41216e0d6961f1055214e2968da90cba195c9eb886f2db920ae1c58008902b35640f98cf081bb458406e44c989922e040f88b608c3b20546b196c10c3920560f9861d0d3a33d23ddcbb517661a545d844c983e62e1c3518b88889f11fc23c8feb08875a9c87c40a7814e34e468682971a3d0c6687b94fd1fd107a69aa95a123dd04ae5be8b7116f61dd45b940f9902a41b2062c8b51b69)) (q (ReplayFast.packedGroup 6 0x227a022c02b030617fc11a8045059604cc96885f3864a17c22ead2070ba917c6a6f806704b64bda022c02b064a0112129c1bd03863e7a022c0370056126c0c18a1b046a094c0b0852d0be2525c2118585091a01122f8c4b52b02177602087330bab14b419e85510f8d162e015832489df44847ee81b721d5060e01583250305108e83d8f9f036e41aa0c1c02b006e47340c181bb0aa6057c2de84b71b9a28141124183846a12f40c1816107c301645724183806e00ac24d829d046a473425e84b507c2108c0968139026607bca2580672d5e00fc0c18b630592158442b84790571108e01b802b09360a7411a91cd097a12d406d82c909de028c9eb812f026a19ea164cfdd2b460b221f0c1650036019c09980dc84af14b419e8551126d08d6015852d0a6e15bc11a835b06525e942c585630ad617c41f0857d0b0a160c5548ab104ae17540ae842284af0ca4554884f1502177412b8c4908450f862f88037005608d419497a506b614b42c5856b037616f445185f10fea4754015832907c117c611a97a50121173688d8fd7254e43922ded1211fba43acb4691328b1712f425a802b046a0ca41ad80370a6e024442783e30bfe4c742bd824a87c702442bc87f50f52032a11ac02b065608d21dfcfd508f23f4215ad11b08fe449211ac3e30a5a08d4135802b006e0ad41df858b14360b2c51f85bf0b7a06ec9688a05158612dc89a45bd8aca1614539975b14c9162e1df83e30a5a08d4135802b006e15e6451853ba2423f747b391350e421c5216fd16105710ad61f1852d046a09ac29b82df077e0f8c296823504d600ac01b82b50376228c16442b5806e00ac11a82b5077e0f8c29695cb0a760efc1f0453b83522ac455788a3152e299429d81de896f3f5c892912d21ca11cc86144679eae43940c9906a84bb3ec48c890ae835309740d4445f80123ec47a8968d215d0b26890912b1fba44cc16489f681bb123406e43e380560cac3fa852d046a09ac0158037077e0f8c50d86bb063a10f60048fb1218242bc4288f4a87c70efc11a802b0a6e15bc1f182670f5217342d991db140a477426f84239552077c539817127aa2aaa1f1c3bf0fea0f8629b80cb95622a045598a970c3e1a6406543bf8a5a08d413580908593041c1b3862c856b364c6ad82b50d32365211ad05d0469028e05182b92ef6554211ac0370056126c15a823506520a2c2a8809105920e4e42788a306ab1e6c2bd42c9846a00ac194853705920b7e50d86848593024401b802b09360ad411a82e88573362c6c486951b0d0ad6890912b1ece43ac56e9132808b4584022429d9c2a3abc7658ecd01663b3a145c02b050b0ca4125425384b2036a125c091155908d682e84bd0f521fd40158329093600dc0488ab1152e1c8c06d42018402036a066c0cd079508063fa87a904b1036e0048fb121823d4485780b3806254da015c52d06f600ac2cc84d11dda02cc06d8235192d036e1bd84d11ba618a42cc852d1dda36a425c97a101b6080433e931f0a2e432c2f093fd17ce172a06dc59906f614b42688eed1ba636a425c93812f42525416f88190d6a162c15a81a3263e0efc2bc40b38056166429684b92a5e14dc2b1835b016620bc10a8e19096e3b52059c02b0b3214b425c8563068a0dec2688dd31dda36a4bd080b3040219f4341931f0a2e432ca8693fd06420eec4cf860e816700ac2cc852d0972158c1a2837b09a21f1c050d2a91542267a015c0db25ce00ac05085f701b602cc1bd865b0cc6007c1f98043119a5e842e583a7280102ce015835b0fca028606d92e706f6036c02188cd00560d6cbd0852d014202cc33186610cb64c4c2e5801f0042092c9e282ef11a2153c2ab816b01b20a12125c1332e0d02ce1bd80db0086233401597a101660afc25e931d219d02ce06d8043005602841ad80b32e3a486c11993c523aa0bbc8ee823b05960b24218813700c25c44129815d0495094e44a89271ea227dc1c9869510d108ce09c8430816702841bd80db00862334015835b2f4214b41fb83f5263a54ec2b580b323aa08cc09b842329f20182119c02b01b6028402183f50166475429693c505de08ec1e282c923ba0d6c3cd9331087a08cc7fd9109036e4532119c677151e075c11940b380560dec06d8043119a0284bd0931d027220b2050c37b01b6010c466802b0166198cbd0865b0b96028400f8252850b0e9c05540b3805602cc0508355219d065e23a907081670284015835b0a5a0a142b58563016605740cb89f70516212c434829d10890a2e06d80590495065e9ab80db06f6264422f857d2a9a017402f813a8167028414280b313ee1c549ab802b06b614b42b581bb05720d54574819708660e6c8c8910f206a0404449419780d63e6429f8ffa81670284015835b15d2036c29682850ad6158c9ab81bb06f6010c4c893550afa0c849ab889b075a11b449f835500d6012c1ad84332e220e6c059828b032e1eb43d1838b03ae185c2548898832f0f841f1860911fe181c0cb871701ad0a2e452882b0c0e1e843d583e0850b12f4050802b15d20dec2968613050a058c2a981e913c216f44fb4285897a184c06d804300562ba41ad9497050a4d2c0b0828b04b2233c4fb428ba30e2322142c37b03e2058402e954d0afa264410189f7124a243c14e890a83e30a140f8820313ee2494487828b1219) (q (ReplayFast.packedGroup 6 0x154425e804506fa14b4130806b06b22c3c1ca4261805600dc29b83e326aa15c211ac4bd096a011429680c303a2157c048833e8187525c1af824a808b00ac192804481674ff4a8681690302052c3e3404584c20114296859b0166030c2b1833d033236a41a2823506aa0b42130c02b008a166c29680c30ac60cf41c9832504c10efeb44940e872708ac33f87930dae16cc30c4261806e00ac05981d1037601142cd852d0186158c22f833d1b520d1411a88e304c20d560d0932f0bb109861aa8261014d0d5636f94db08da1732130c26105f3037ca6f42e984720b2c16387ce81870114059823502be030c015832505a3166c015803705a221ec76842d185da0bac015932f29be04ccaf940c380560c9406142a990aa0e62061c037005602cc0e880450b36105c0dd845f02be058c11a853701864b84032831d01960b4499740c3806e00ac05981d1008a166c0dd845f02c612f415480c30db50aa6245813515c908d605981d1008a166c14540c3a6aa3762059c0450b3600ac2968565278e1c346d48731046a02cc1a282570cf254ec17680c3053504c604c85f4816701142cd8565278e0d14296870d1b5200ac39882570cf254ec11a815506be126cbab803701660a6c09886df064a097c1128135045a537a14dd5410ba902ce88d8fd7224a44b405990e482ab06840aa875f2c2d097e032825f265d08d601580450b364f1c1af8037065207c61008cb682630984061c099265e17d2022c0452f4a030a092d07b08f241fa061c125006e00ac02281bb0b7a030c1ad823508be04c414d81f1064a475455886a1155d0a6e09b832523aa01a45569235114507c656281f10fea099c14bc29b150504c601b802b024a06ec22f852d008a0d6c2de80c3046a04e4119919d06920fdc1fa879b161e54ec09883bf04d20ab40808481206d04c619291d50571030e022812501860d6c2968037005606ec211845f05c20c9454b40c380560c94061846d0a5a00dc0158235008a049409888b506b6108c17082691136158c05185830af617bc1fa823b07960be2134c7f5064a47446309758841714fc7c540c3808a0d6c29680370056049409885630376108c22f82e10416030c2be83250b9a35846ad84e71ab9030e19280c30dc63582105c23500561fd4134888b1436082a134c7f5026a0c948e8975884171fd46b78d1705525c22098c1bb06b6058c2a985bd084604c445a82e10bf235dc50d86971af104c62de91cd1b9a286c2fc8182824b01141ad8037005614b42778125026214b42b594970c6200ac192839283e321641aa8a8e82630d6c296856b097a12d41198349161e4c72092c52d006e00ac022835b0ad6108c27784bd096a525c0f88131024a22d4170825319561a8465441f1a39a0ba42ff931d119e15ea098c52d006e00ac022835b0ad613bc25e84b5292e0494098812f064a082c2ff8a1b263a15c4b03857b02c207c2105c52d006e00ac1ad856b084613bc25e84b5292e33644c8861d0b0e0d6498e81b79c2a3abc0db8eca8263226c46a85ff263a15ea092c52d06b647342b54045846a3aec09281bb005600dc02285bd089e117c22982e1009a192454f8ac9026228f4083810505823e2a026d11721c25a9c7e94045824a0114026418380123ec4321882a809b00dc01581bb0b7a12dc227845f030604e40968133041609a4165804d1bea4b443ca4269855a11ac16f82c107a63e440898f8a84171fd43d485e50161060e01b802b037616f425b845f089e114c1708183143609a4209812f052e15f42ee82df138e0f4c7c8820b1fa63e2c1b388428bbb011c0ae8b68852f35dc5d782971a5d114e83d8f9f2d3641aa209c02b006e14b46b885590afa108c1708d691ace139c6b642698fea12344454183806e00ac0dd85bd089e12dc29681830ab2108c22f82e104d21eec16f83d32a2a3f421e9c1072d4e445a16fcfc1020e4382134c2e10c0a09a40c583d30e8a4a0c3ed87a50d5a19241c5911684d31fd40b48497091a21746b484e91acd060e29685631b9a0cf42c685931bc2137c11585b30c2904960228235005600dc0928183143609a42b2923508a505d6273817484d315c43fa82c9040209a20c1c0370056572c419841305be18240b587f5059208040c142df806e00ac16482b705d104960228565046a00ac01b82df14360494099923525f25862092c2c90ae21fd4100844f091a04922b8c259215e00247d882012d4d113e22788b51fa2446486f8473222d0b7e01b802b046a011416495cb1066104c2ee81390c1201740b587f505bd05ae296816b247615c2304c52d27d24be40c08ba10b2d177602282b70bb9080612982008bbb12348b088d484fb3f7438a81bf0b7908060d681bf1f61011601580370a5a12f402282010376157c2a9815f0b7a12dc24d842301b60b8454d8a550f5228149038a8c8403011411a802b0c1217fc100879b059617742ea81e7292e15ec91a827c8bbb08fc116819b2a8201fc17b4201806e00ac24d84bd1436080429685dd09de09a412980da8bbb00ac25a85dd0baa066caf94609806e00ac022852d04ae473427784eb864a228a0c1ca6d14de1a545384045805600dc2968183008a06ec0b1855f0aa6126c06d85bd096e286c21182e10bf204b43cd81390d76281407d8a5b1102481c2b0844f254613ac6d745f985c2) (ReplayFast.packedGroup 6 0x117c067846d02f1033e1ad852d0ace14dc01b802b0e92006c22f81a9024a033c17085ff0b0615f44879647262506a6287845282fb14dc01b802b0e92006c03c817d0376155c2de845f089e0a140c1c45303030b8454d805d1abd05f629b803700561d2400d807902ee08042de845f089e05e622982e10ee505de4a3818b065231240489495155e2a5c559869d224243acba88f6682eb2274562886700b204fa03cd05d00f1033e1708ca90d3632b203cc0650a6e00dc0158749003601e42ab816d0fea059c24b82010b7a117c0548c2b02ea0b840674175994a13a46134165865202445288279152d01e62968065017a01e20adc7f5247a4ff494941558cd212348b08629113902f61af979a80f301e4032802b006e0a1405181bb0b7a117c05480cf05c235cc6ba84ed189902a688d912d21ca3f5c1b595fc814714b43eb856727d24be41a2883303021f1a03cc537006e00ac3a495a90035019629b803700561d2400d852d0a9e01941be807902fa16440bc87c680f314dc01b802b0e92006c2ae852d0a9e156c25a84bd00ca194401081650fea0df449b8683043e19a4100848713b6091a032c02b00ca05f40b08537006e1d2400d80790a9e157424d8ebb0146196c05e815502b602a4100805d0532117a0adca1b059a163a054c2010152117a05eceaf1cce3a5405e8e1482ab153c296949502aa0d3449b415582aa54ea067c12508a50196015832500c9030e903868a8147153c2ae849b01b60b24100844f1006114a032c02b0a6e00dc3a4801b0a9e01940518239044a030a051c02b0a6e00dc3a4801b0a9e019403c80a3018744d48408655218502f60e486e4814721ec112822d05f101e60158537006e1d2400d854f065241741254065a47a13cc116822b292a1a2a022c47f08f2448a00dc52d008a0df4032801b0b3619f41104069a7fa4f1200dc58b0035018e7d8901f0206430200dc037005614b4067826b00c60114032856b06fa028c0dd856309de006c0ae92d1246a59ec45181330272030c058401b8a5a00ac03180cf00f20114032837d161e28140538017003600fc9fe835918fe090c05e83fb00d204e495d886a81870e6c061825c819f018c03c8065008a0df42968ebb036e2c3c00b84bd096a00ac29680cf064a029a067c37d033605f491d84090b2e1a1c06740a789b657ca031c02b064a029c03c802b008a0df4032834502b6156441991d5006e0d7c1ad8175034205dc0c188a30bfe1a1c9488062830744847ee90eb285644aa0bbc12d027248d40bb4175a5f2136c21f415b8a5a06646fa92d10165029e1a2807900ca011401582570abe17fc34386832a760a6c0aa815b017a17ca03cc065008a00ac01b852d23aa0cac0ba807904d6024442780a708aa15e20bac07906be00ac195806523aa00dc29b856f049602445578aa90af217442c2857d14e605d455540c3855a0ae416f91910469029e5588aa7155e1a8427740a3940a1ea435d82670b664774b9640798056011425a84bd0652098410f824a80cb01141be802b0a5a01942cd867d0db61b5c49b8de10b1a1214acc84df0b6631dc62f8b332a1d01962c5852d008a0df403280c30ad62c3c0c1815d037600dc015826b09de17ec0c5807928ca09a41448359094e0d5434381a90146075423680a710b5030e01b802b0a5a019413580c30ab20adc14a81f2819f033c2e542958a5a09ac10041f39976328465c86a3048d060e2c5852d008a019403c8037005609ac134818309de07cc144c9ad12ee1a8c4d441f38a5a0df42fb835907f6037ca259759044655520c1c02b00f20194296826b018609a4022837d161e00dc1a2855910664fa497c81830302019c2cb86872521030e01b802b0a5a01942b18565008a0df403c8da9068a0d6c0f98687064a030a123d12121d65a9c7ee42359fa211fc7e940c386aa09a4a6d80c283e714b42b1834106fa00ac6f0858d0b26137c11d83cf0b8a4aea032c02b064a01e401580370a5a07cc2a885531d7613bc0db80650a1605844c887550ae101960f985530aa201e401580370a5a13bc0db8017046a01920dbc04506fa00ac01b852d06b206dc1ca4235802e34f4144421f8a5a01ac1af865083e701141be852d1b5200ac49b86832a761cc403c80cf1d7607ca067c1a10336585ca32932f25220ef404e80ce83e700dc0158079008a0df42968da9072a07cc2af835909de47344f041f386fa14b46d489370d0654ec1ca8731292e0a6c12f8345043e4cbca6f85f5026a049c1cb846283531a1c16c418392e6161462a8fd7226a222484040c3a26a430c89286491b3901e6015832b005600dc2968235018609841358091152e2ac4554807914ca156427784230d4a0b840c14079808a2ac454b837d0a5a14dc03c87f503522abc2c286a314e607cc38a407995622a5c1508a810196091c2c28a73056601e2130d05d0aa212f425a802b008a00dc29b809104c1030e29680c304d6092a061c23502be030a11ac02b008a0df401b852d046a09ac125809103be2a5c558884f04f215642778359052a1a642268ab284f32aa40b68a650fea07dc55784ed210109861f18279109e15ea11ac4bd005601141be80370a5a14dc11a855104c208f4343839505a20f8a130c045046a15442fd837d0a5a14dc13087f5161e47bc1ca868505a301ac1ac42618aa6)))) (q (q (ReplayFast.packedGroup 6 0xdc015843d003a029c059c0172a5e024401580b302ba21ca059c017033a00dc015952f0402024425c85990a5a1f5c3e3850114c900ce11e81e708b1007600e80330036005c01b802b15b612e42cc85370e92029c0ce86570a5a1f2c9aa886f23e608ec11e888d069a1f5c04f80490b9d029e00d80a3802e12e42cc802b2ded00ce00e80370056005ca97843d003602442cc80331196286c3149211235d007601b802b002e54bc21e801b012212e42cc95250eb200cc36b9355063a0574b7b401b802e12e42cc852d0036068c0ce84ff0f8e0cf42b18fb3002e12e42968599006e00aca97809100f2006c0ce84ff0f8e0cf42b1815d0a2612ac21e858f279e5ce200dc0370056005ca9780910bfa2b6c25c85990a6e1d2405185e100360afc32d931d1f66432c2e5822f045654341e487cb0732109c053887313ed006e00b8adb0a6e00dc01587490bfa028c2f085992a5e12ac02686570b961b0c21e84b9064e1464269809100f214b405488730132006c1a6801d017e012200dd441249a006a054c7cb10de47cc08e81188147005c25c859900560c9c28c84d3006e54bc04880790a6e1d242968563067a0d6c21e804d0c22027418e81570a5a158c1a2833d0bfa02a435c85930476028c024861a81531b6c33f80e1048603240a1404d81220132053cac5116a229c09240a38a5a158c19e88bf0275027647181e9047609ea03cc017097254bc2cc802b006e54949d387d706b612ac6e984fd04022992032c09d2809016686591a7034605b2026c48d22c22b12019d12122563f7487588511ecd006e09d8e590281005e29b803700561d2400d80170cc2166c2968059017a00cc8729081224a430cb518fd6806700dc01580170b3614dc3a4801b0cc200cc365832500b214b405e824b0d6a19740268aad247604cc10086d900ca01e4572404d806e00ac29680170b3602f429b8749003600cc35a821d0cc208dc05181bb2d160884096837d138e223c026845e806700dc01585370e92006c00b852d0b36016405e82010066029c32e8661064a32dc556815d07c101e6296815d02a6159c3eb83450b261e4c45f85c5019a2fc2019c033002e166c03c88a0806714dc01b802b0e92006c00b859b00b2029c05181bb0a5a02f403c86610c7a117c019832529b5029e29680170b36016405e828a80f3016429b803700561d2400d80170d5e166c32e95990c3205a4116822b092e1a2a032d11921c65a9c7ea404d85be0f4c02681051f15016682e802b064a00dc01585370e92006c00b859b0aba07c2019d11b225a43947eb912507ce00c423881072a45005e82e8065002e00cc2fb8021045214dc01b802b0e92006c2a7832502c900ce29b803700561d2400d80650cb6005c51f8079006608042de8325005614dc01b87490036155c100821d00b215fc0ba80a880b314dc01b802b0e92006c10e852d122632e465e84290d3632c2019c537006e00ac3a4801b00ca005c1ad8079140a196c51f821d0a5a159c0dd80b304420d8c019923b25a2163c11d92090b8a0f2c1928aad00b204e45924033843a0c9416d8225014e420401985aa816716f4502832923b6089405440798a6e00dc01587490036019432d8017147e153c1748a050185019600b8537006e00ac3a4801b00ca0df403c81770166066c0b3855718ca48d4409921102d502ce0bb837d0166155c2aa80ce816714b40cc80a31bea02cc010816882ef0df4296854f126e1a0c9104079806e00ac03285370e92006c00b821d06520244557884f02ee2aa403c91db14a105de29684b5097a153c2ad865082cb14b425a84bd0ab6269432840658a6e00dc01587490036005c0b2818b02ce155c03282010592117c2278453009a135c51381071fa1019629b803700561d2400d801700ca05940b3855700ba04e41648201089e32c20b3cc6525a20b2c0bb858e82cb059401b802b0a6e1d2400d801700ca09f40be855702ce4be40b68497068e0804030844f015204e40bd417d843a028c0dd8a05096e31cc3ca84df02f316fc9084165806e00ac29b87490036005c2a782e925a214dc01b802b0e92006c2a7801705d2126c14e855d00ca0c9412f81330be1019610e85370e920ca40488aaf00ca2aa403c81df04c6105462491891556139c0b2407988ce13b488d8f631fae214489240658652153c5564017a0ba01e429b803700561d2400d80170bee080419289130aae269200bc02b064a14dc01b802b0e92006c0328079002e155c2aa80cf128e05e412395a31fb905e62aa8557005600dc29682011972328448986a70d3a32c422a8cbc819f0df4296816d02ce17b45878021029a0ed43274017819e01e41be8537006e00ac3a4801b0a5a005c0cd87c702ef48242d985bf0cd1005e29b803700561d2400d806500f20df40678177014606ec12380b3002e276c1928d3d109d02ce29686b3016505de296923d045612ac2c940cf80f2019429b803700561d2400d852d019d05d66598cb909ce32d20b2d11b1ec644d48408fd7056a2392067c32901222a5c29d82850aae15540b280cf128e2aba067c84f0d4e1a745538455156501e682e8537006e00ac3a4801b00f2033c0dd85570b7a117c142817508da060a0bac1bb0b7a05d40c0812482eb16f44a38174819f00dc015806502fa14dc3a4801b00f2251c0bb82010b7a) (ReplayFast.packedGroup 6 0xac00b859901360c9c82d40fbacaa07a2067c3492f2d03368e682b68193180c17e40bd84c60b52059c4b50e8d02a61b9831e8147128448c409d88f60cc204dc01b249601e600d8017097254bc2cc8037005614b4a92856303760cf41a082210d764d5403c81a50a2e134c049809b2a1a03f204dc15701363e6a03cc01b0a5a005c2cc95250972158c19e8221006e00ac29b87492a5e0d040cc8da926aa06ec03c931f156a024e049881c80f3005c01585990972006c2968563067a088435d96f680cb027440e403384ca116a00ec2410065006e00b8adb097254bc2cc8537006e00ac3a4852d00360694a38801d06b60afc2b182010cc6196c98e85cb00f20df42fb93f710de00840b490cb0a2e134c0518687015201948c8825d1fba3e7c7c582e104e6256a032c39b00ca4b62054d0df20d643ac7e0836b03ae5cd41c440a3802e14b400e859900f20df4b3d859280f300dc0158017003654bc00e852d097216640d2947115b614dc3a480790a2e134c25985370e920d6c2b186630cb6172c98e8201103a02cc8c8839b0146029e11d83c927d9028e1ad85630cc614dc3a49291098501e600b84b90a5a16641ad8563057e029c3e48fb2803b005c2cc801b034a14b400e807906fa19f42c988a10db20df400b84b90b3251c456d8537006e00ac3a4860d041e1b0c32b91b70d0101e601b802b002e006ca9784b9003a08042cc81a515b614dc3a480790a2e02a42c480a30c7a02f44298093a5d2080404980b32bce445c23a91228167080405940a3802e006c25c801d01524d5433f81a50b3201e428b84d328e254bc29b803700561d240fd94e108da028c061d2e90402024c40e40a9806e00ac97480170972006c0d2859900f2145c269952f003a0804a388adb0a6e1d2429686d70dd61b74446863d0cba11b405e80a90186024c04f811d2d5d030e00b952f0b3214dc01b802b0e9214b42c983630692024c051cab52d89024e10080b329fa22e437d9119206e15849794079802e166425c801b034a0074a388adb0a6e00dc01587490a5a1844306807909fa028c33f86790d5e172c2b1833d068a024c2c840a3802e18343088037005654bc25c82010b320694a388adb0a6e1d242968dd30b1e0cf41a4834d0ac606ac9e7863d0b9602f4049823b05a60f2404c93ed2d5e0e6c04ed19101460972049c1e7265e08fc04c817e80f3007400b860d0c22166425c801b034a51c456d8537006e00ac3a4851909a6027433f80790cae172c04993d7013e4a5a049c0370056005ca978201016600dc01580170b32006c0d284b9003a14dc3a494710c221464269809d0cfe01e4361852d01260d2445f9364812700dc01580170b3254bc00d81a50972007429b874928e2184428c84d3013a19fc03c82010c7a02f456d860d0cae172c06f802b04760f2400b81a5012502f686f90e11f8242bc87182df083a01d204ec1a52522537a03cc52d002e166425c801d003618442b1833d013a53843068037005654bc10081a528e22b6c29b87490b2618ec11d85cb079201e440e80df012602ce0518fb08127512cadc839880f3027c405401d806e00ac00b952f0972166400d81a528e22b6c29b8749003a147428b84d3040201e406180b32472024c45886290d0e48444418168812748e41be802b002e12e40d285990a3a14b42c988cb0476016c95d83cf07fa024c908950e816700dc01580172a5e006c0d284b90b32007428e8201018601e428b84d328e214b42b1834101664d5434380bd023e03ea061d12b1fba579c87540bd84021d6402d80bd01863f4c7d88f9f08c23e2a061d1910736124205ed0df1f8242bc16f80b986d618b2059c017097214b42cc856306820df400d81a50a2e134c01b802b2a5e51042c98dcd249a1ffc8908fdd2df643aa03cd161091a01e4562889d1ae2016c314949502aa024c11d85b52a0101e68908fdd254e43aa00ec0170972166400d81a528e254bc29b803700561d24296801d09564d542b1833d0682432c9fe950d02d2052c3e384fd2eb24664136813525221b3433782a700f1007600b801b0972166400e80a78bc206948658763248a08b4115975903ce13f42c740a39faa082c7cf407980c602e200ec017097216642968563067a164c115801700360694865974d2c6e5baa00dc0172a5e00ac048801b003a115c2fb401d802e166400d801d00560c9c25c851d03460df401b952f0a5a080404e80b3014d007600d837d0a5a005c2cc801d0cfa378436c8da9006e00ac56d85370e921834926820f0cae1b0c5ec85ca803b006c00b8037005654bc048837d003a028c05e86830b3201e43ac921104024d5443980a6817b16646e984ff1195007600b952f012200ac25c8599003a5bdc03cc0172a5e00dc0158079095606ec9aa90cb063a029e7d890af2bce430200ec0172a5e024401b802b0b32007446580a3a2423f748758f672b465b5a00ec01b06fa005c2cc852d005612e42c9822b11e608ac11d837d06820f3c1e387628037005ca978091006e00ac25c85990a5a006c00e835b057e4e9c2b181bb014e232ca4a823b0472012400b8adb0a6e00dc0158749097214b42cc835b0ac6198c32d85ff0b964e9c0518151057e525411d8327079214542c49389003e276c21382a8814f44847ee90eb1ece1c541b594fd006a557a00ec0172a5e)) (q (ReplayFast.packedGroup 6 0x458467d405f8b6e01141c38bcb1b6a1e7c04982de806f549400b81eb03a206ec25c80490056024405e871500be58a401b40bd812259645698ad50d2e1c62030c01b2a4a07440dd801700c202f4061c71500f301e47ee913b2d6243aa05ec07f0f8a07ac03282e1017a029c0f08cee814f447c05390f4817b0b840f585b7008a0e1c6778d7701371e7c40480938c921bf4a7e8fd280ff00242db90af1f625ac48624065835a03e42db907d20d63e7c239907e80c3006ca9281d109720124015804c806f401c8b4911510a23e12019ca55153607d453b402b8646010c57881a500ce416c07295d122f9006e00d97a50056006c1ad8231009e10cc25d8233002e00dc019965909d5013e1ad835307ee0fd4a9d8562806f00ac00b96590036475401b81bb009e018403280a513ed0186502835b00864f14177823b0126018409b807f085e10c43a991f106920c82049c15f02a201242b1886d092a58d2032c32d1145013e1ad823301220d241a983f707ea010c2b188cd2a7500de502801706b61c342b290d90ad212d49db82330a6210cc064832100865ad2015c065005600ce0498714805700cc03289f70036005c05e809b13ee005c01581bb006e058c0ae8237200245d47858f091efe013c9524037802e14dc01b402b86b614dc220856900560cea05ec06513ee006c00b80910137026c0dd80a580be1c5405287152d4e13dc80340a5a22a3f3ca9c87668137010c1ad870d0aca15a446684bd06ae00ac9a3813104b1024e13e80798b6e3fa49f590f680cb006c019835b002e373422090870ac6057c0b181bb0d1218cc9dc95a5086211b41d281ad114a181c6ba8c7b03ea3422019c0170a6e1fd40498033239a030c13480908067005c049806501221fd429b8032805714c413f82cf255a595200dd05d002e026cb2c801b005602942468079017902b697b93c4814b00ac13387f50f520bbc25e82c50aca06ec05240a7a7d63f9a052c0a7012b2a445698291150900ae09c812d23aa005cb2c802b0129027e24680788137417400d809f013602b405240bd8e2a0b242db915921a2454a056c1bb017a1fd400b8537015a5074061c2690652032a05ec7f50376005c1bf855f0a9612f430a822b00da02b618e80a68137027c00d801701361a3c8438689047208ac2d8863309c2185404881bb002e0dfc04a89e106b2157c0568c7300ba1fca056c0a7096e16dc2f5409b8036026c048801b239a09a2053c0090b6e117a052c7590129027e00d80cd0aca126c00b80a5013e058412c941d0135027e00d8285019a005c2b2954b097a12d429b809f0d1e4ee416b95a5012a037c206813f08da030c2db856112de04ac2648316814b036c2db8008813f006c066809b9b9a025600b827d040616dc02fd1591fd25ac487b401ba0ba005c00d965923aa2304021805f012a026c9e29161091a0bbc062823b058a027c0ae8a82813f018403f8a8281370124502801703d6010c8ea965901364b4405e823b2a9a0c6c7a6917e813704e4062804b22c212b404d80f5112d026e09c812d00570b0401540958036017c4608043002e4754b2c84bd02c6458424680c5012a4f1414b405f9182010c00b801b0e1a159425e809b2eea4d2c249816100be027a04dc043026628149db8321154257e4055402b855a158442b84790895006e00d85fd0bfe373471c8efd1dee3c0c4fb836b020e11c4a8d80311d85006e00b802b0036019404d80a502a205740d0819b015a123418a80a7059e4e42056c19b02a2012400b804300ba553418d84950ac60d1430540a5802e0194246804301be03d4056815701ba2a8405287f881bb21b43b540ad891a0c54a878c630505026e00b802b003601940ac855f0a9612d425e815f02c645842468ac5091a0c5402181eb0136037c033826f1362062405382cf027d029e35491ee8137010c04d805b00da08e49db809f86422a84afc80ac80db2f148f7806d06b1026e021958080cb473402491d10fea010c0b491e90c2649d419085b50f0d006e015809100360574624841523a222ec18e88d723dd006e048801703d6006c0328759046e1c54b14917480cb005c29b806501271a3c344822b0b621852032c7f50065012619e834a803700ac04880170a6e058c00d88bb006f0c74a0e8033865a032a015c0170e1a159425a84bd0056010c019917f10ea058419087fb01b900ce3099161091a35c41f5402b8aca12f404888e1005621d40b08759118500ae2b28091097a00ac30987588057024400b871503d6048a00dc4bd0c25005e00d80170b3212e42968033278200acb3d85f705de008463f402b805614dc01b8749006614b400b859909720d6c2b186630cb62b6c2b3801d0b96006c9e08a0501fa08841a68065034a4b4411d80490132173a032c52d002e166425c803306b6159c00d93c10ac603f4110834d005614dc01b87490cc6196c56d801d0b964c74266952f037601941cd80a705de37d411793fd2a1a0f241df4079958a2b4434d8ad48067005c2cc852d00f20df400d81990972088433e82ef04c6096c0194079802e54bc25c8599003601e40158037040214b404d86b5044214dc3a4801d0cba2b6c32b85cb0126027c2e9409b802e54bc01580370402026c07a80928137006c03c80fd002e54bc2cc8091013648ec2c78501155903f616594948137) (q (ReplayFast.packedGroup 6 0x45b41cd849b06f652942178f4707ea197c0a7862a81fb0dac7fb803124ee189c7a940f9ac025292072c1cd2bd1037606f8c34815b012405680c922ba44141b580dd2b563de206ec5b7225e036e04792ca81b34e54065c0012f3902b602480ad01963fdc8ae8f79005a4e5488240cb809202b40658feb1f8e593478c40cb839a110cb9d8848815b01240568ff722ba16dc897827722da0da4ae29104815b0124056836b04ee0c8c0d29061186a04d406580d9250a361206cc1dd039a1f9c24d8519098259dc3f587f10dfa1c449b040cb9ff2441cae2915e815b02b402440c993e60122061c79d232632fc8d840ad8b6e0dac0028fd4809345248a6908b015a43bc17980490916030c1ae93311ed603248a5852106ee4e9438492670f220f942188f510c7a072cb1f40c9a6623dac01a908b005e122c76f8f510396149c064837b021203ec81f827326b61cec37a877d27264b9418083d107b62a846a040c9a2320c2497a94448187122c8a4908b1db23b747f08031039a01cc38186fb25061fbc8c980c52296030c0488f6b232249ec1cd80d107b60f74b5e40c5839a14840ee83770fce103c8d892d7261650b4ac3857502e6132c01c82c30eb501268459149227a031402490ef1ed600bc9b187810ef21e0c37391930df24e4c0688f510396149c0eb935b1afa09cc0869559207d012604780c92296012484540c9a11609dc88c81a5165e023c3858789086a13049d8934b067a0d0c02087c6818b43bc8a4908b1b763f82061c27727d64462024c1dd009102f63739283039a149c05481d72d0a4d6a059c711040902b6056908a815f01eca2883ae815b45248a384d921dd02a60e685270fc6075ca14928e814b072c326930c813f12841d0943905fd026e8ea8db2812b1e943ce87ef0f3202a2049c1c92bd101e603c906c80ff57b41f7903c80f3406c9b540698b6e3ce202fc5b720d50166155829f0d55015eba290ee80574174015404d8a5250fa015c04d00ae00ac02f8058808b0724022405f8d26006cba28e1880b31a4c29b8215003500ae349802a80af013434980171dde006a026c6930a6e20bc00d404983d629da022d1c529f900ce9ca909a805703dc00d402188fe1fda00fc7c12985006e82e801b040627dc00b80a4803700cc00b801b2462007c01080df0056196c3319707008a172ca9d814d26060ebc213933d18fe1cf2022c231119500de01b8b79192a0a3c64e4037806e0a941498d10806f2e941468b968057006c019801f0042005c918809e8043008401581a5234e432c034402b928e056a010c4b90aba142c91e87f50159007e019803701be5c1c00f81a500ba008409c92d104760f1422e4021803600dc019801f00ba005c01092310091007e01b80210066037cb83801b0cc6196c00b9231003e04e45028231140e4d1ca9d85cb08b6591c6fa823b008a416c02b802a808b281c06f84e1008600ae3b29688803f00dc010803301be5c1c00d86630cb60d6c00b9231009a109c212812f2ab202ac05895db003e512c01584b928e230d49a386748057005c9188325005601149e881bb0a9a0d6418780b318e6172c771905f1c525a3477f40458aba54ec02c804519a501660d68e051d525d1474940218066037cb83801b0cc6196c2fe93472a76172cb23818721960082026c89d009a1a9c34f8dca809b22746bc869b1ae9011614f82931a5d00862fe80330036005c02684b900b205a42a68021029a01149e9404d8cc6184a01bc0330036005c01b968b027204b409989c7009a01e402e923100bd01e65028017009a01e425c8c350a2e116c0bc84e280f345845029239002e01e422d92110b7e1374639868d179501e625e83ab2c3a540201bc033002e006c91880df006e01362f08669234e184c86581a30972318ca87404586fe491461a40338122005c0f580330e2a080c0329629012500ce026801b0cc6196c00b81eb012248c402296b5097200ccb45806104624d1c2e59303048a05340dd837f18fe01fc43082b10852036439e40338066232a022c04d0036198c32d8091002e025425c807900c208c49a385cb260609140dd804480f3006c048804d012a12e400b92311196432c03c8058812b06b4331865b002e48c404a821d2d16018411891db147257fca9d9303046e1c9c82f81bb211a5a347d340958c26232a049d00722e25a3488a40338066068c8d34079802e006c9188091119617f42a681bb097201340d68045048a12cc8f991ae80cb43dc7f4974522b10186b838099074e0364057405f955a366c6cf81390d363612024cd5f1b361a746cf4037a2c2123444e402b97be17245d7401b803654940e881bb002e017c38a80790036017c38a84b9006e0d6c2b183532a4a005c0f581d103760124015809108660e6cb1490072322445202fc017003612e401b835b0ac6421c29883532a4a07ac0e881bb0092017c0d2802b00fe01140328b5b04660182032c2e1006637346bb8d790d2e35ac09a90cb08b5011603285b7008901968358f9f2d62421202fc09100be10cc5698ad50d2a1a5c56886d1158901865698ad5012a1a548658ad080bf024435b4045a0da3e84b589090806f006ca92801703a206ec0308037018601fc3e281eb00ca017c02280a703c229da022c1eb0b6e01141c38ad3013629da02fc7c503d604e402f80a703c2) (ReplayFast.packedGroup 6 0x48bc03b40138092004c00e805300b63d4c056887d206102b6056911280b73f2c0c290f303ae5cd4a75405393e6004c029801d009243dc056902b0012072c29f405380b6014c00e8013009202441b38707000a3f3a049d2830fde464c062405b809200740b24053809214e4064401d803a02fc02d804906ce014ca3e8f8280a7004c06b8049003a02fc02d848b01263b9c1b38115022e00bcba88c7d2966062c24d839b28e252947a3842f07ee0fd412280530b95045e07881bb1ea6075c056800f1e5d04562db95731ec9035e0248013003a02fc02d809309ca16dc04880d71f0644e4ba3917709a25bcc017830329a6176cba39751031a2b3a06bc0910e0d024e1b3809301ae3e0c43b917281af0d742458f5301e206ec1b380d7070a1e7c3ce8739232621dc0eb8595001e52cc1268f2e81af55cc7be40939ea6024c3a588771e39024e0498ffc80b70124009801d017e016c99895830b6e5a447ec405ba6620d9c02d87352009016e245805b08ea055430085bb0bfa3c1c36a8ac500ba2be4639405b86ce4cc40b9848b009611d40aa8381158a017402d879d18d62cf48c9810901ae3054045812d03ea35aa06bc255022e045408980d720aa395c72a850282e716dc0b0c74b1fb1057e33394a4829f044c12840bf93e6007204cc32302a901860868250803b012400e801300c2026482181d7001203c40dd800e81330074009804922ae02b4030cfe50062018482181bf02260dd4407807280c33f941ba92ad021a3d4c7758af5007a042488e401d8192012400e8f73006a0dd4004937f0eda0f94138940925f50076009848b029e0324024806106ba020400481bb015a02fc01a801d03d6026429f9044803b00d4017837509162b6c00e81d7011221fc384818b0ef60c04181839b09365294217865f2c4a4c7205fc53f1e4d02b61ae848b07f242fa04cc52101660774aa7843919f5018602483750026122c0a780c9012202b478a8e1d1c3200bc0af8fe715b64ce43bd8301073610b421793411e8e197c32c931d0b9601849f68099017e05041e4899f117e4d420afc0350a4202cc0ee954f08722b120a7c0c9002601240a78f7323be454a0a7c48b02be0dd40b0814f005e00d49bf882707ca1c24a2194a482c33c548ef8fe282bf122c03781cd006201cc04886ff0dea0cb4adb9191154e5afc7b640c98026012499880c902be004c02481a5015a037405bd3311fa202dc95f8f8d0f1e0fe43889417286d057e024815f002602b49988e1d06ea04247c683ef022605ca0afc01309160c946c280df2e0e2ca41e183d51afd004e024801302be05820bec1852549058687990fd02c221e47ae4161a1e643f4a75879d1ea620e407a903082bf004c02481612282057c7ba802f08ea519ca3d810d02260344aac904c82bf16dc89382f308ea54143ce919301ea41341f781132be250b428f815f22c905ee00091b082c301240b083670fbe53a20bcc00110490586024801306ea05840ba976d1edd05d6047800900f606ec0eb80f520860414139931b02e905de41c810502eb1ebcadf416d87421ef495f41618092004c7f2803127b61c048dd81512b7d004e0b0801282d30decb21407f8cd62b4a009c01300fe3d648768ccd009101fe0b4801300920dd47b4803526fe1db41f2851b00fd05a602482f306ea0f9c29381c103ae0edc005872a81670bcc05993a4829f13647b64125874225a2009c049024a43b41f383750012072c0a78013066e58343ee91c3284d053e0a78008828711bc1f380df0f165e240869559205504960928049028605a41ba808f259644fc0b68001118905a60248375001219341f382f3074211bc0b441438092050c88b84c701ea40f20b6c4a11b89050e024814325d205b20b9d36926bd05b61f382f30012193417d83a102d3149ca3a41438492012209bc03d06da4afc10c93e10625049609281370092050c0b485b71f8105a60e685b721c211c41f3814b215d050e0928049026e05a42db8a4f1fa5049609b8049024a050a0b5c0b3261504960e6816b026e0124a7e86fb0f0a04946dd816b826e01247e190df06da001209bc161026d05a61b38031115104de09b95830092059417980ad1fc63f7c2508375285d059e406913e826f012405681371e2905960568fc282c71b7434882d7027d058629c804882bf0dec224415ba8361b4a0acc1c102af074c663415588ea36120a9c63d104105460838f52829f149c1f489d4826f00d409b414b820e052a0a6d117091e40da0a5d53d073d050e7e8803d026f1cac7ef413187ce11bc32684188257010401f928a824b4afc88b40c99fd202b61ba80048093012405680c92142427c83884a106d6049463e8f3e824b41c40918fa506d60bcc99890951ea203d4a96901282470dacb434119a2be54b482940c9815a012408c80c922d6441443b8f788233012408c933113e644143f4915c823301240648ff7220a03f6018838c81f30dac00240ad809202b438a80fd20e216dc83f8e7d1cf2139407c90a3291e036c79f802f06a103e6838836b00d616dc83f8e7f01ee09dc1bd8f3f005e52d484a848b06ba2b6c07c83a9074e18aa07ec0ad009242847d2907101fa3cfc0e396d681fb16dcac1907e815b02b402485b7019245bc7738f01225e441424580fd00d64cc41ae8f79005e5bccba394d30606))))) (q (q (q (ReplayFast.packedGroup 6 0xdf4332867d02c603bc77391410eee1044b3d83f30dde0eeca32821b062216341ab83432ad210c2077c0090036058c08d8e9701de059438190cd2055059605e800881df09dc0e6801b1d2e03bc080880d208103be0e694fd0df61c6c38186e704ee006c74b90b1227e03bc820411b82ca00240e6811b00e9059674b86ef0ac1046e37d871b0e061b9c0e68e970236445c81b80ef8eee0434077416380363a5c1be80090392058c82181d301f64c1a0b1c00902bf1934054411b8cfa12241b8925300ea043437d863f100d032e0ee81c90e121c3c933928329aa0a8c0ff40af87da05aa04bd045206e03ac81540698e2a455c8908b1d1fd1013e0e48b348037007475d801a802314a40ec80108037007400d804f00d21c5407b8fa11c02025c2588fa2812f3e941f384751f3a025c3ec8f86812f037c70080f724ba043408e811b0f16069c61a8f9e80d3013c00d801d002e14dc034882f012e02bc7e78e0d096102be29b882f0e0a14dc41780af29d61e7c3ce877b2326055ca16810d022649747cc40af9c6a12c480340978036007400b8069009e025c7e68fc51f8e037c70685b703ba3f046de8c351f12067c0af40978036007400b8069199e032c00d801d00d2013c00b8ccf01be11d41c1879d23261e1404b80f503da3e3c0ee811329d9025e95f977d1fb5013e00d801d002e013c38a8fa11f3a3eac7d284752a621e7c3d8877b02ae3e8c07a83a114822932027c01b003a005c034804f1f9e3f347e3802788ea0e2c0ee971b0f3a00348c993f31f121b84013404f803601a400e8017199e14dc41780af012e0d6c24586610daa058c7fc979d000252cc027842a82c711d41c1879f0ef6055e330848b085e4bb4a374097803601a400e8017199e025c065cff901963faa04bc01d003602bc034801702ae53ac3ce919303da077404b93f31f1d032e06594b482af3fc461f809702263e5a034c01b003a3fa47f080690cc2387470c815680d33f7c7e180f51f1a05dc00440578b6e595a00dc057003a01a429b882f003614dc417848b0cc2433c36a804e80f3122c183406980ae007400b806900f2058c0b2816d8b6e560c835415f81be057a0b2c0df00620d9c2db94b52efa41f203cc06900ae007400b807902c7428c83895dd212901e6034871500ae007400b816320de41dcbb5879d2dfa037c03c900a82c70d9c23a8031296a48a41cd92372a3604be3b7901080d3015c00e801700d204bc06b9106825f00c42e3939522bd01a602b801d025e005c1b3847529d61e748c980f5013201a40bd951a82bf4974aae811d02362742097d69100ad025e06f8079a4ba48dc04b955d25925664afc949f025a04bc0b14057803a005c02b80650e29015e00b80572122422c03c90890cc239bc07b8157809e433a06bc1dd06ee14a40df85c122621c240bd4057802e035c24586610daa055c02b848b06b619848ce9745205621f4004415786b63bbc027843081af005c06b8057002e035c0ab974521d9055e0ee80f5001215840e48b312bce40aa06bd143229643d41d0846f11d203d482240af9c6e006a019c0310065026604c90b3020240b204cc107163d01a6a9c9033220e43fc8278113296e53a2024d30b20d900760248013003a01a404c93311e86423c23a9467021a044c9569016813342640018f43211e11c41b39075106a0e0c01790170f3e51ec3bd80d12b8e534a001d08f213241d41d080f5202e000c0828f52800711c41f394bd00060e42034c01d002601248478fa920ea434cb46401d8092004c38a801d013202bc06b806920de04960cb8f3706ce0e0c3ce91932a1227944f7900a80d3026403480d7024a02641b38c9906ce00bca7282f30f3e1deca69839b02aa122c0af41559cea39c41a841259e7a045e23a8ddd05e60d9c1c1879f0212599c79040d7ac7a020679b94e90f3e1e743d0873923261bd4a8489e5201604349c69559138e0d04068827101024e4c0dd86e880d3026406b8069022b16dc83e847528ce044c184900c81af017c1b395ab28a63ce2064c1e12f2502be0248013003a0264998808f06ce06b406480db01ae41bc84b847509420e043cf877b015d035e1b3834e81934cc4064907d1f7603d480840c98e2a06b4326847107ce4cc4047836701ee4ec406f80ad067a0d0c03d832503760ebc9d6839b0b5e0064020803f098a038c94582430f6e1ebc09d84690f32043445f963f088e0ec484240ad811e037c9da807a813341b404c8f3b005e06b40649089006a0bcc73780ad02120c2c80740c987ce193409240ada0f605b426390890612403a04cd06d0012016e99890890742193409881370f6641ec06d877d08764232029c5b71f3d0076009871500920074029906d035a071423a848b02ad014e0298f9d035a02b483740539f42071c0d6908907ce11bc0a5401d803a004c38a804900b616dc0298f9f01ae026478780c919823e1a06bc3671f4e53941c280010f3a03248c983b28133122c04c40c98b6e3e7c700810880b7012400983751f42071c0188715003a122ca7e86fd00b63cec048933880b73e840e394fd0df6016c406908d04ee5b94848405b8f0a4afc83d401d8026012402d801c815b071c05640bfa12e09dc84d40ad87ce11c40a5405b85e6014c1278fa280a7071cb46401d85e606b48448fa107ce041c01881c706ea) (ReplayFast.packedGroup 6 0x1bf4038816f027e0264ae7849b290a564c2b2406386d64374031903306ca42ea031ca790062539c3cf86fd209e01c2027c0490b6e009400b804f06d63f6c7e0948f2f3a1e7c000877b296a055c7e9404f809216dc00d8489004a14dc417801721ba013c1b5807503ba523cbce96c70f3e5cd4000810d0dfa0724b3880710962018a03ac5b721d200c4a5a8a792251013e00d90dd0092005c192836b29ce1e7c37e804f03ba07ac679404f8b6e43a481d8079296244a201bc36b030a49da012c03701ee1c5400d90dd01be01240d68075004a3ea483a90991d0a405c2db836b07e6040484194af06f21bfc37e93250efa1e7c9c3838307360f6c1ec961d01622bb49409598804b01d400d8037009206b438a848901be16dc0128f9d1f463e7c05c977d009e3e9c0648faa804b06b40e380e521ba0dac012900b24b24332012c36b00860de4466848901ee037c018812323221b9445c957507360f6424d83db017e10bc743940307e6196432f8343264a587405880ab0b964a04acc802509321fe41888b2a81cb16dc835907d00621bbcaba908480eb00dc02480751f5250ac83a4075806e006c02490dd148201d47ce8f870742085a03ac1ad038e01d438091bb08f6579c3a6900a814b03948704037806e01240ac80a50279056680291132b465a9a09ec049003600dc2db89f701be072c0ac8ff31fba3f3c243836b2efa04f48004159806e27dc0e58049003643749cc85e6814b00dc05290052226568caf340a5880e19ac05289f682a70cbc002414b8b6e3e2c197847b295a1d3201bc0370036122405cc0df14462b141ef83d507b62ab45688abf156e15b4ac5934a806f012401b89f31ea500de01b80490b6e006c0a5815301723fbc59a836b0912037c1c287a50f3a4a0c8c9804f20060774a1681ff021a4eca05cd0dd039205648188101017105660e4848901be074c66382111615054e962912721ce3f6437780312aea44da0a5c9f3009104f61c2879f0ef6128425f82ff023f18f4063404fa5ce037cb83977d00860de4466848921ba19f4b3d8777082204b4a3281530436197c1889318806f012400d8037009d03ee8578fb1065e5712027cf53091204f201bc40706c2012406f801b023e0fb4082816b06f25df401b804f01f60e3c19a40fb871e02e47e5404f8396193402780fb1f9a381c15e40fb88f6052a027c64d03960bcc027836b097e480c7ff404f8396579a01bc48921ba074c07d8037009e056201bc1cb006d05ae00d8049080e0d8408f81050b6e4b1424481d302b1047e86e80df023e5df40b5836b02e63e54ae2903082e7101c0e5864d02e63e24a6b903282e712fc4188f9282d7437408f837903a6327c07d80371f2a579c8184037880e193401b891f19aa088c205866c82b311ec5bb413d88f6056208fc5b7205250ac7c5404980923aec024801b023e4cc48a29157011e437482380090cd65e440828a3c823f006c0328048812f4ec41ff811f012e30f2032c489011e01f406f8df1067a0d0494e8145027a4c94176946505ed012600d804900ca1c54244816b06b619848ce8009002e42440f0877082d741b40b5908882cb0c8c57881652a9905ae7d080c525a5019600d806500923f0c86e8009002e3f9c7c682f306ee385c70d83f082a71b6c36f91872b320e92065c3ed07420bcc384870b0f621deca2d8789083e0bfc103950680cb012400d806502a60fcc00490cf0195054e032806900350196024801b02a629e400b806482cb0f041dd84cf09aa4a2c1b7820882a7006c0048049002e054c0b1c0d721e9054e0e48153006201dc38186e7002e0aecaf3914282a7437400b816281d703ac88b4067802e029a024c01b00923e8403380e9801204043cb40c582061e5a033c01b00921c547d0908f00ce03a40e390910e2a122483680310b0201dc1cd8703085e11a406240e9a1220ddc847852121124374807977120d9019e7d0908f01d2019c8448777021a3e84847925520f5019e7d0908f00ce03a613b908d216241b2033d07b06e20bd474b900f211e54b40044049803601247f28fe902a6019c7f3806906ee07742908009039643747c68fc305e6059416d81ff28661d0c074879082cb037c0e58943021a022c384943324ce0a8c2a040af815e3e32034d0dd0ac1019e0a9806902ca1ddc208967b07760484021867d06fa387470c961701be4d2c033812d062222849d0858d0bc249fa0b2ce970ac101a60348fe482a73f9400481cb25b903be32683ed0aed031631e963e80d343747c68fd106e200f437782131fbd012602491571dea3bc40e690f70632203438186fb22a64a0c3f79193018a456413b80688197040486e9046809303bc02480d722a9012600d80ef039a00240248101023614840ee8377019602240009529251e1c0c15197728237437482240498092046c0e6848900ea1c0c23492830fde05940ee94d525ae054c0ff416586f2450c1f993251dde010c1bc88cd21ea42c48a882e315e1058e06b9044823700240e681070c9a01d4381870108d246ecb2090dd208a0fb420f83a121e901260248008818f0e6c2174097818e5ab2024c1cd0092040486e80968093073424480750df6464c3c2811b0092541c8c883d1079a4cb208dc6fb23261c0c3f792830235012687a804921bd046e88f8ec51d920312077c01b0912)) (q (ReplayFast.packedGroup 6 0xd6c1f98487035a014c0f5805700aa3eac2408bf480ab015402e405783d6015a02ed07703865aea02ad69d2da1014e0d6906d21225c847d0404f80923aec024801b0042005c34980531596013c7ce8fa31f560dac17983810a521e7ca2d80f51f0d013e0248017003607ac0298021009e41dc837880906d24e8c294893b0f3e516c07a900a809f012400b802100a650ac027909a80a700847d08049003600ac0109089018a4b4c83640218092005c00d802b00a600840f5805480af20242408cfa80ab121c24081d719f500860248ebb0036014c0108049002e017403280551f8a4e8c27a8fae80ab1a4c02a80df09025df4a478fed00ae13ea032c01b0092005c010805301ae01761b5805d1f9a3fc407a8f970fa23ef202ec36b0d2603f487f848129161e7c06f80f50dfa5df4819910d26ea015e303805c80a700840218049003600ac1bc88cd002e1a4c029805706b6121c1f981eb03c224e41da83590a5e0bc41dd97190bad015e0248ebb00a6035c7e18fdf0092006c01583a100a600f67ef847d001200f4170965f0f6d014e024801b0056005c87a8ebb1fce00c400481d716a2046a01ec00900d21082010c0210092005c01e8ebb0b6e41ac8428f9f009f5c840d6403d8092006c015802120da41ec02480172122078401e83711d763e8404487090dfa03a4a57404586d6015a010c049002e006c0158021008a16dc998836b009e035c7e082f321ba384c7078fb107e23e2a027c5b726623f6c862806521d1011600d804900420024170933100ce0774027804521bd013e985965f0e1d01160228fd08043012400b801b009e16dc02980211fa63f6c7e0805581864e8a010c36b01ae16dc8749129006200848624053811e07acb97404f80923aec00d802b002e43740278fdf1fa23f9c7c6930b07da141a027c0491d76035c03340498092014c9988055009e41d484c8f5301ea106c80b4055809e012400d80531ea60b849988693011e19ac7a98ad31536015432480db22c647549a240558d2619ac7a985b720722b4a027c053003601249988693011e19ac5698055009e191c02180db21aa194c39f40558b6e1a4c335804f15a6191c86040538092006c02a80531f5241d474280310b6e0dac8418481272a0e0c84c879f02121bf480b8769295d014e02a804900a63e7403f85b720d609dc61b907680ff006c240869320e6181c7ce8a6729ce1e748c9879f0dfa0dac039862d0002021c06f810d0ea249748379787090e026c4a140538092006c02a807f06d60e243cf92670ef6037c02980df00361a4c7d384a10c0e0bfc1cd81ad0162191c86580b90a8a0a7c5ef4053aefa014a03fc0490036071cb5d40558092006c03f80551f9612042db90e7017e0694bbe82772ac604d4099911118d635ac0ee838b03ee5cd205fc4810d26442c30392ab00ba24047e5405d837603346cd8db300ba2b4202ac07f0092006c2db80551fb212041b595050f3a037c8c9977d1ffa181c0bc84810d2622441cd80b11ea6432c1708db315a204e46ba4055803600c4240871300a9017602e813918f607dc6ba40b98902181cb8592aa80ff27cc024407986d60e143cf877b24ce1ec425f85410a6a3fb2024c0790092423c00d93312112191403f407980923e84847801b0012071c323906d1f4200c46cc908d29fa4a7c94786fb0a3e14843c2909104ee41ec95f8811061a422a024c0490172023c03e834101be4cc400d91410d26002433582e10c922f846bb810500f2410a05cc049011e01ec06f807d00364cc434980090cd60b843238be11aee03d41d78c630506354c1478d290446096c6fa95f9035e1cf203fc08f0d2601fa03cd55d03de5022024c04921e6006c7f280758012019617081d70089012600d800905c2191c03280751f86072c34980df00923e3403c80b91fc202fcbbe881f1fc656a463385e92b2902fe24380df16965a546da83a907be5df43098dc881730bcc349837508ee0fbc9018fe704ee207c7f186ad094228c4411407980360cbc7e8803d0012072c20240758d2619ac7ef847d1b6a12340348be080cb006c00486470151012634990dd2bfe557450d90cb0ffa07bc6e6403b963a437a012d3eb2239006e01d80250092006c04793310e2a01f486e835f00ca4404284911280cb01d4335806480eb1c544f9916680cb27dc1b5804f0fa2415a027d79115a500ee00d8065004b012400d802500761c5400b804f1f9e0dac803979d00024e54a598ff307360fcc2439704809f1c5400b804f07e6121cad185c7222a1ca48c8404f86d61c5406b91692b8a445201dc03b0092009400b801b009e3eac1b58f9d291e1e7c3bd90dd02ae3e1c7d187d10359013e2448a7900660da486e804e80c741ccae29096809f539c3cf86fd009e41bc808876f295d013eae2847b201627740794033806641da01dc01b0092009429b882f002e013c03a80630912037c86e80791f9a3f247c48a791c0e382c0258fc5291e5e7423d879d007600e45628d85167a464c02e942d18d604440c88129044d01e61b58079291e1e7c3bd815705e65e7400093951c42387c7c783f11f6901e61b58f97070a1e7c3d8877b1f7a055c7f8847b020a0e84a3b407580860de4466848902c9018e027801b0092009400b80df06f24374244806303ba523cbce96c72e6a1e7c000810d0376) (q (ReplayFast.packedGroup 6 0x46740de8f89001e09cc7e383f306f24c948f78c83125615241ac40398046006c00b89f326cd00a601280230052202401c404f82025a4c95c4039837e5cca014c01b0046005c9b380f9004b003499880231f86058c00d8023002e4d9c00693311f86014c00480bd000a1c0c1ba90cd21de3a5c81540238046003401280392b064cc4027836b003616dc7d88fdb00523f7417082010b52002c2d54029a66216dc70786930b3e3f6402a8029291d013e00b84e5266202ec0274039801a006c029848b004a008c01c836b0b4219840eb83850f3a464ca7d8001007b031ca594039a662005c02b933106d627cc7fe8e2b1c5e3d4c0eb83850f3e1e943ce87390ef64a0c8c985952b0e07f40ff8825060652cc0c782dd001600e424e84a303661d84295839d0b59009601e8023001a4cc40eb82f300360024ac18fd106e201747f38529004a167c7f480611fc214f47c682bb0e761b9c39c87890e1e1faca83808d0e820eb40868671090e1192030d2bf0f1a4cfa012c01b001a4cc41798023007a0024ac18fd100ba07ac0de81a503ae101c0e985a3184a1a4c2458c87004a321421b85050a1a120c6448c8b0f862014456405d86e206f40eb80170b3a3f947f485270c8e20f43f187dd2326470c04681b5021a03b413896071f1900f6011800d0036014c004848b26623f8c0eb803d2c223f9400b835b0cc23f9c8ce83771f1a0aec37387390e1e1fac3a0867103ae022c43e810d1fc20de495a403d9fc6075c7e896111fca554c0334025a66202dc7f0402381fa008c00680252b06075c004801b0b42014c330835b09164674018974516a24112012c023001a4cc4ba280a68047003400b802300860dec46680312662015c004802503ae2d440849042804b53f405e87028047005c0a9802480230dac00280d726ce005c874400d801a3aec00d802326ce27cc0084023801a008c04792cb0022003401180430036030402985a1004f0dec466836b011e01ac06f934b00f60d541d782eb0736018409d4023801a3aec00d801100464d9c2db850921c1008e0068ebb001a0cbc0118011034a023c993807b070a0e6c0dd879f0f3a0ee4a59402389e2003601e800d1f8a008c06b90fe8047004401e800d06d63f1400d8017000a4d9a006c011007a16dc00d805d1f820dac0348fcd03ba008c006859f06463f3c23f948b0f4a02543f78fc706f2580caa6400d8036004401e805d00d2008c7e6836b00a6009cae48fc72f3a1e7c0068fcd21ba1b02011cfcd03ba0dac2db8fc11f96168419180751f8e0de4aa6847b0982008c1c3407586d653a41f38ced0f3901a6008803d00ba005c4f98fca80bb017401e801106d603d404c80692f3a11ec000951a80d31cbc85d405d803600f400b936701f20042027c9f31fb100f602e803d002e0044034836b1f6a013c7f8406981fa004202ec03d002e004402e80f500d203647de406986d64e543e880012f3a3e5a032d23724ba0e6c030405da8560042027c4f5070900f606f80110b6e013c01e977d065e3f4c0529126807b013c06f977d002216dc19780fb01ea05840a581070c9a00f202ad2c51ea607347d8404f8022015c02789f300a9013e02b801101ea013c2848f52809f01743268079020e4a3419c804e80bb579c20d8f9480af07048698b3480ab5a9c7f7404f8c9a0e8420f87b9258655fc03c403d8062549c3674021a5920abc055401180423aec010801b002200f406f808f2af200640558c63259257e402190df21e643b400480ad028647b4326850d21de4374815810517862bbc1eb8be4807b0044879802121da0024326801b00a6023c06f807b01ea40ac082803d075e318c3178283175100f63639564802300f400d80110d26168c13b8021008f0694047801b018201f406f934b264e0064020803f0b5e49a407193510e7a1b142464011807a0bcc01080db065e00448ab9145001203d4a9690468023008401e801b0b3a00448a181dd011e00240d2801b01be03d4056934b264e40f4286958b18c607ac141827319d62c341eb8ce48023006c01e859d0042036c047832f0012139400891551dca3ba488e81dd02ea4524244809720860414065808d01be4cd2008c01b007a167401080db065e0694060808f001219340e5807d01ea4d2c993833d06820064020803f0b5e05349a88137264a40fc008914a807b0084047800900361684029806b018201f407a80ad067a0d0c03d8325161e0ebc0218c6323da4d2c141835502ba0bac023803d020a450426c913e807b410c26c9040804300f47e1804f007a3f0c876802121e61914054403d85e6008402a8fdf00ae005c7f3852907423f7c23e80171fce002401e864918823f8202bc0550036008434980530b4609dc7e88fdf1fca1914310401f803e4fca02ac0750041014e2d380170b49012638180930df500860108fc30092013e00b8162809300847e190f30012057c8764021804201247f4801b0b3e3f942ce8fe705e6560c7e88fdf01ea02ba024c1bf0036008402495e72286560c07540498b3a579c8a240218e3a00847f180491fce0ddc7ef80f5001200447c640499fbe005c04f8fe48043008401880f5001215840e480770df60724b51914303c212ba010c017009207340104049a28205449694021802e46441d081672281006e0108049002e006c015804f2662) (ReplayFast.packedGroup 6 0x8c243801d0e2a0044015802f06d652cc1cd90d701221204021401d8d2600440158023005e03dc245802900660dac00e94b3070a31f41cd879d093627eca528f47085e464c32f803d263a00ec0068cdd0b6e420ca729080807700ec12285a0807b39fca848e40806700bc01e90d68053008c2458693002200ac017809100660dac00e94b3073610bc3648029002100ce008802f006600f61cd836b296500ce0118011012200cc01e86c9091600a201ec023091610ba019c023012203dc01987770242122c332867d2cf60df474383431bc20384b3a40338022008c0159695012200bc0198659035a0fcc74390dd067a4c941408a3924f20a4c548403b8b6e420c01d908480673eac01d8fa88057008c0228011006600f400b8715005616940178017008252cc1cd85b7080e1cdc0788557085e2aec09a80ab00322a84023811520fd011e19084f9063500f60118011002e00cc01e40458066008c00880170082011438a802b0b4a0e14272879d2326011c7d295090d7a4dea023c3850f421bd43ce91930f3e1bf401794b307360d6c0419279295e06b4080936d1c7e52ea022c017007b0104017848b0cc200f2019c0330022008c1f990d7219e0e6c1b5871529a61df4b764033804600cc0084037ad3a5b4438a4033835a0fcc1ad80171d0e43741cd90cf29a61c543be87a12bee3eac80c810124d9008e01b8033212a0d9c008802f00464264a728155070900ce01b8011005e16dc83e836b00464264a72803b212e426c2688027021a4ac438a81550711008e82e8023002200bc0198fa32bca3e92019c023002200bc01b8e711cea4254a75968d0f3e1dec181803301464262021c5a31589008e00880232c9a3e8a011c02315960044017964d1ce239d4021909906d649e40518c7c8087004401780172136006c86e812e80830da41b390a28047008c019c011002e00cc0d6802f2e421f52011c011005e01040118044808300bc021802f06d600eca72804080874e5484c4041806600340318fa6805305040148144804706b4008802f004642647d481070139008e86e80110122323c0d6803b006619f40e9837909120d8407b883b2382008c455859d09a21994087925f0b1e163491d83bb24fe5a842e1403380663eaa01fc35d0fca435c24383f300d60df494d86230072042a013c36b28ce5464013937a807714841b4948f0f4a1fbc2b9879d232600bca7280352ea2258c00a949926f602d412a81e503c6467a01bd64d002100a608680d12a31009e1ed962f0e11004679b805f005200dc008906f004e005c73080f700730d7403585e30a660dec86b84870fca076c31183bb082100de01480171f3a00b401b4029a6e641da013c12520e100960f0852106d6523ca4c879f0f3a002c39c919329b206e4076808a8047129cb2a934880370da4a8d401180223cda003cf0f0122006c79f8f4506d211ec86e80071e41006e7a281eb03c214a442094cc802357243cf86fd0022005c00d90750f6211ec040907121ba402c3a681ac803705f47ce401186d600d4ae4879d23261bb2003c011070e1e7c00380f280230e1c3cf86fd2ea6365a007c27f0c6e01b2006c6930b3a0072001c00f000600340b6906c8007004475d8011011e003c96580250022003c011801b0b4600340d69331011e0bcc06080df015a55e403d8511008200fc0dd9327073616bc945814508da1224b1183810f3e1ec493380f50006149c0139469212a0fbc808400380064282013c2f30c9a58fc262811880470044998801b0046003a012c011001e3aec006908f1cde023c00d80c1035a016c84580250b46122406f957902560512012d331003609dc011c59d008d0046007800d00220094008800d001e06b401895830b6e094c93c4011801a3e8400881ad002e5c848484011801a003c0118011004b06942db80dd1f3d008e00d800d035a003c2728e6d1cd23e8484781c70046422401287150b46191c2b7827720f600c4039928f231a464437d85230a4a12941ce91930f0a1fb48cd84350fa6073a012c031001a423c00d859d09164244290928f023e4642011c031020e193403b92870e020ce48dd91e2801f0034011800f1f3a3aec006802320da003c7ce933120de0dacb8781ad13aa41d2011c00f0036014c0068023004a009c1b59331091619841ad919d1f0e10bca2b839b029e3e92013c0251d76008c006800f06d63e8c0d680650fa23e1a012c01b0b42008c0078053001a16dc01293311f3e38047d38fa906d60e14a72879d0002464c0438109021a3e1c3bb8994804b008c00d800d001e00942d08053018213c40218026804b3e9c7d48fa306d61d3c1c24023801e00347d08ebb001a003c7d0908d035a4cc4844908f094203d4807810501dd003e006800f20da006c02981ad0046005c012848b06b61984404919d0386013c805402586d601bc4428756804700340d6906d0b6e41ac1b58e6120ea071c011862d020204248054023838e06b403788850c59004686996a6801f003c00681ad00625cda007c00d211a06b40e196b129fa4244381801708d25054847400d80460034998801b001e00942db958300223f02012c00d2662008c7e18163004600349988fc3001e006c00b827700764d9a007c00d2662008c00d8053091600942db80291f8200e47e685a103ba0d6c33081eb1f5e)))) (q (q (ReplayFast.packedGroup 6 0x1b2005c00b00de0004009800300fe029cb25809c80ff01bc000800700fa11bc1d082f30a423104326800880fb016cb2580828027002c0378001000e000c03980790102333404d400b8026000c0059745003e0002005c079004601f403f800b0101004e04d80af0035001e009905d000d004e003806f0002004c00180b32c96029c004800700de0004b2582f300060ddcb2d83e507da475c02240b3813a001c037800100260ddc179852101624d8c3bc875d07da02ca058c003004d004e04d800700de00040018437010201e49d287090e1e499c94187ef2c8207040ee852125ae1504ac381ff2936263475e40078026035c009800306ee026c058800725a6040c05940078122009c04b835b000d02ce86e80408163004c04d80afadca0272006c017001902ae1a980ce804b0bcc173401f8046592c056401380060004056802326c61de4179837721ba02ac1f693cc800f00b41f984872d3a4ce2000c001003e02bc0588007060a025c001802b274a1c24387870b0ef61fbc37a905d012601d417292d7016600bc31283010606004c6d340078066025c001802b26161c24385877b0dea1e24a838075000e49ba00fc0010129004e24f84a52c36132a003c02f28690006001800720ba03c40dd835d0ade0094000801f0012007400980a3002b21f402a4013a74a1c3c94181dd0ade00540ff848b05c2168c009401fa74a1c2439c835d090e437400480150576015200ac035002a007c02b4001806a0274290809b05e600bc000805b29260c2402040018136027429080f10376435c86e839b06021e04373800903c200040da402586ee0094060802701020bcc00483f106120112000c0010951031600092fc8187000431740c18002379205fc0011bcd02f60008ee8817700048aa40b980023baa004c001001102de0008fe6816b00047f240b180023b5a057c0011da502b60008f14815700047c640a98002453a053c0011edd0296000911c814700048a4409f8002455a04ec001211d026e000906c8133000484840978002422204ac0011fbd024e0009140811b000489f408b80024512044c0011fc1021e000914c810700047b5408180023d6203fc0011d6101f60008eb480f3000487940778002437a03ac00121d901ce00090ee80db000487b4069800243c2033c0011d6501960008eb680c7000487a40618002452a02fc0011ee10176000914280b7000484540598002410202bc00120550156000904280a70004822404f800240fa026c001207901260009046808b00047934043800240da020c001201d00f6000908c807700047b640398002451a01bc0011ec100ce0009116805700047b4402980023dca013c0011e7500960008de8804700047e1401b80023e82003c0070006024400d401f8a420ddc0f081c504e65b9c044401b8002000c78a80351c32387400d8fe11f4246c40ee870b0f12260c7e18fd102123e341f7801101663fa42588fe4803700040018f1506ee121c7e1802f1f424ce439c800121ba3e3415d8008802b00bc9d287090ef64dbc059401188ee007a003c001000e44fc0018f692112064c507802f21d9001e2b78007266241740f581e1065a1684679400780023f8c7d080031e2a064c507802f1f8500060018001002227cc003400b80924de2003c00b004a001a005d05d004a000400880171e26035c7af40079eba000600d8025000e16dc00089f31ec9000600a8027000e008c1b580250002006c7c083850f3e1e7439c91931ea6075c0de8825001606cc0d8851f04e61e9c7974027802a001c1b5802500361cd478e4023800e27cc00d80251eea1fa4003401980322a849bb816906590006000801593e6001a000c0070002005400d80291e5e008cad880268053005400d800703ba0da417980291ef20fbc02693f28053009c011800721ae00061cd83692f3a0004a594023803600547ba80d9000d006e82e801b002e00940138f1f000e3d540e4836b004a005c01187251171006e00b8027004a3ddc78f8031003657947bd401b804e009400b8f771e3e437479881030035009e0038025004e13dc788402780621144aba4015ae8e0052012d73f002900761fc95ff2836003c13f837f0b72042200dcf1f006202747bb4007802a16dc79c801d0022006c7a18007022e3cfa003c0150c9600541b5801105e6006c7a180072cca3cfa003c015000e16dc79c801b1e8600746ee80f7007200947a2401d802a3cf400d8f43003a3cfcb1e8010803b0dac00a801105e6531461f879f021a1ec43bd90490a6a516c790401ba0ba001e00a8f0f000e00547a191f90021001e00380151e1e005400b8f4506d20044018801d1e7e008c38a95f708f219cc00d87a511721efc02c81ac804700c433083850a8e49da00ec35b07e629e42438036800f005479e8017000d0056008802b004e0dac00e87150046005401483850f3e499c07881ad0376582a014d0a1006a11e4a8294670f3e1e84089877b0dea565c80b4015802200ac013836b003a008c017802929ca0052014c36b0e2a3ea4850847911720dac1c2879d232606ec63e849b214254244f29751202e04340c58828802b00d400a975112c60e14a4c817104aa1e7c3ce81950dfa464c396937b158e4ccc6ff4027804603dc24380290d7e00440488023090e007438a802f0902009c99b947a8053) (q (ReplayFast.packedGroup 5 0x1f7426892b100621f8a009c737007e19040938de28023003c003800501ee00fc86e80410136025c1f6936307421dfc00491bb2981003e0588013000602fc0038005007e00ac1d080090396193486e804507da041420f87af0017075cb494007800e00d4007801b000e004400682f3001600240e28018801f002c00f80730136003c02b401f800a002c0088007001a0bcc00480f10376006600c804f00b6021c29381d704e6191c0da92cf0fc5006601a801906ea007c202804880330c2c020400b80220014003800d001200a4018866b22c212346c4804b064e00641bd800d00d60284baa80210bbe002c0ad834329dd008656d84d106f60d4c2018401004202ac58785cb22fa1414288822327fa011a018c6470c9a022a014c3090009006e01880728023004400380090052071401a801b0063026c39580748037149c01a802f0036477c395808c803700f400d80968023001c01a800506120024008802980e600e48ef805a8023149c008809b00ca0102008c87d0021003e43e8008800f003c00380030102020c01582f306ea0f9c0144007801e000c0034029816200341068028800f0204041802b00760dd41d083e7000d003e00293310106003c01b8309098e0112007d3310106020400c800f008a02c417980f10376007e29381d7003d003e1bd835d28f247d408e800e805b11140244025a386464c0eb91fb01ce35f2011c2730049006e32684a10a850016002801b004601e404d802d2a521c0c37391fb0df6464c0eb93e500e643740614023800a006c0168023017202f404e81bf27ba075c9ed919124f6579c05286b1275e1c0c1ce83a301aa034c0498333028e0524373810926b609d402a4023805a00d40e3933324fa464474e86ff01a20e6c24d86f52532062c0e993d08037001401180b50036012c048802f006a07040eb80310936019c0c5805110fe1bcc37b86f101121dec941919326c607e40428d3f0129019e05a801b03ae070402580910012074caec8a5d2b5e079c1638286806302d429381c11cc5009e086966a800b019c0018013014e009c01895290e061b9c00291fb06ea020c86e80c50011019e00180ac80cb0bcca49402583ae511c8fd401f86ea0fbc53494928023015c26c805880174934ad780fe800f128429380248003000400f83a1001600c4003800300fa00440838008803f002c00083770ade2024009802d26e21c2437e8071020e035c0d6401380060202008c7e11499002e005905d0006000400f801a8003000400897210011004600180010016001c03a807300ca019c040802d03c24f943858789130601dc04d8b0100d2042425880570022) (ReplayFast.packedGroup 3 0x3486e805507da041400f94bd0c7a192423683d5013e541c33e859d014a1b6c268812d2561003603c83a1014600341f3846f013e19243da400b800e01e40078093000a000c05393630ef201ec0dd80110146437402a8009013a04140054011800e003c04993630ef2464c1ba88270139003e00380051dce00fc00380050146002404e83090029001e0078007000a004486e80130032006c0048057020a19340e5800b0fba1f8a00dc0090c9a072c8ef9363003e006c02c401f87da0414b40401b8ef2464c3c08469005a075c5978d7d004e010a00cc00921ba00d403a804d23be0234139802323f6511408691c30066))) (q (ReplayFast.packedGroup 2 0x1934098801f00c243740294005800a001c00080bb06ba4cc4003800100be0264017800903d6075c005848725d6437474391f300a60e6c139830116fe00943bc400b800e00040048061003a21f40294007802e001c0078093000a01e41d0800b011e029c04e9363005e2a543bc878301521e1437c93930012) (q (ReplayFast.packedGroup 1 0x4003800320ba02dc04c806306b600240e4919107363a1c0054003800e00040318007000202ec0028003000e000402e805f07424d8c3bf91bb0012) (ReplayFast.packedGroup 0 0x80070132018c001905d016e0014bc6805c800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34766 : (runProg 6 (evenMask 217) (s34766,get4 s34766 0) p34766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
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
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3907 := (m.poolC true [14] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4267 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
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
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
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
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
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
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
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
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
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
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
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
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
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
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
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
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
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
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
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
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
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
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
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
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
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
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h7 h8 h21 h36 h38 h44 h56 h71 h74 h78 h80 h82 h85 h88 h94 h98 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u16 := (R u80 Z777 80)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have good : Claims4 f s34766 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3858,Z7033,(R u1 Z3 1)⟩,⟨(R (R Z1226 u8 8) u56 56),Z4700,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u101 Z2320 101),Z5245,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6056 u88 88),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R Z298 u66 66) u78 78),Z4088,(R Z7656 u88 88),(R (R Z298 u66 66) u78 78)⟩,⟨(R Z1496 u94 94),(R (R Z4828 u8 8) u36 36),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u44 Z2452 44),Z5417,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3247,(R Z6478 u88 88),Z3247,Z3247⟩⟩,⟨⟨Z679,Z4307,(R Z7758 u98 98),Z679⟩,⟨(R (R Z1734 u36 36) u38 38),Z4940,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2683,Z5571,Z2683,Z2683⟩,⟨Z3376,Z6680,Z3376,Z3376⟩⟩,⟨⟨(R u91 Z977 91),Z4528,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z5104 u78 78),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2839,(R Z5765 u36 36),Z2839,Z2839⟩,⟨Z3639,Z6881,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3886,(R (R Z7345 u94 94) u104 104),(R u65 Z29 65)⟩,⟨(R u82 Z1348 82),(R (R Z4741 u8 8) u36 36),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R Z2355 u38 38),Z5305,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 Z3110 57),Z6079,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u74 Z488 74),(R (R Z4152 u36 36) u78 78),(R Z7679 u88 88),(R u74 Z488 74)⟩,⟨Z1515,(R Z4858 u8 8),Z1515,Z1515⟩,⟨Z2553,(R Z5454 u36 36),Z2553,Z2553⟩,⟨Z3276,(R Z6510 u94 94),Z3276,Z3276⟩⟩,⟨⟨(R u80 Z757 80),(R Z4356 u56 56),(R Z7775 u104 104),(R u80 Z757 80)⟩,⟨Z1817,Z4999,Z1817,Z1817⟩,⟨(R u37 Z2703 37),(R Z5616 u36 36),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3447,(R Z6767 u88 88),Z3447,Z3447⟩⟩,⟨⟨(R u82 Z1029 82),(R Z4568 u36 36),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u44 Z2128 44),(R Z5129 u78 78),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z5787 u36 36),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,⟨Z3691,(R (R Z6974 u88 88) u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3995 u8 8),(R Z7373 u104 104),(R u65 Z117 65)⟩,⟨(R u91 Z1391 91),(R Z4772 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2398,Z5354,Z2398,Z2398⟩,⟨Z3166,(R Z6248 u88 88),Z3166,Z3166⟩⟩,⟨⟨(R u91 Z546 91),(R Z4214 u36 36),(R Z7699 u94 94),(R u91 Z546 91)⟩,⟨(R u27 Z1571 27),(R Z4880 u8 8),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2594,Z5487,Z2594,Z2594⟩,⟨Z3301,(R Z6566 u98 98),Z3301,Z3301⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4412,(R Z7805 u104 104),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u101 Z1891 101),Z5042,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R (R Z2777 u38 38) u56 56),Z5680,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,⟨Z3545,(R Z6825 u88 88),Z3545,Z3545⟩⟩,⟨⟨(R u21 Z1099 21),Z4616,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z2214,(R Z5166 u78 78),Z2214,Z2214⟩,⟨(R u121 Z2940 121),Z5854,(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨Z3757,(R Z6992 u98 98),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),(R (R Z4034 u8 8) u56 56),(R (R Z7638 u88 88) u94 94),(R Z188 u66 66)⟩,⟨(R u91 Z1424 91),(R Z4801 u8 8),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2429,Z5383,Z2429,Z2429⟩,⟨Z3198,(R (R Z6456 u88 88) u98 98),Z3198,Z3198⟩⟩,⟨⟨(R u80 (R u74 Z603 74) 80),Z4260,(R Z7735 u98 98),(R u80 (R u74 Z603 74) 80)⟩,⟨Z1621,(R Z4909 u78 78),Z1621,Z1621⟩,⟨Z2645,Z5516,Z2645,Z2645⟩,⟨Z3317,(R Z6614 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u82 Z924 82),(R Z4476 u36 36),Z7836,(R u82 Z924 82)⟩,⟨(R (R Z1957 u98 98) u104 104),(R Z5077 u78 78),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2799,(R Z5714 u36 36),Z2799,Z2799⟩,⟨Z3579,(R Z6848 u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u21 (R u7 Z1164 7) 21),Z4662,(R u21 (R u7 Z1164 7) 21),(R u21 (R u7 Z1164 7) 21)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R (R Z5188 u56 56) u78 78),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 Z2973 121),(R Z5990 u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩,⟨Z3813,(R Z7011 u104 104),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3862,(R (R Z7332 u88 88) u94 94),(R u1 Z9 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4712 u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2332,(R (R Z5273 u36 36) u56 56),Z2332,Z2332⟩,⟨(R u44 Z3071 44),(R Z6062 u98 98),(R u44 Z3071 44),(R u44 Z3071 44)⟩⟩,⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),Z4104,(R (R Z7661 u88 88) u104 104),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨Z1503,(R Z4838 u8 8),Z1503,Z1503⟩,⟨(R u80 Z2471 80),Z5425,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3258,(R Z6486 u88 88),Z3258,Z3258⟩⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z4316,(R Z7762 u98 98),(R (R Z694 u10 10) u16 16)⟩,⟨(R Z1787 u36 36),Z4949,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2687,(R Z5581 u56 56),Z2687,Z2687⟩,⟨Z3384,Z6697,Z3384,Z3384⟩⟩,⟨⟨Z985,(R Z4538 u56 56),Z985,Z985⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R Z5113 u78 78),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨Z2849,(R Z5772 u36 36),Z2849,Z2849⟩,⟨Z3645,(R Z6922 u98 98),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3907,(R Z7353 u98 98),(R u65 Z33 65)⟩,⟨(R u91 Z1378 91),(R (R Z4754 u8 8) u78 78),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2369,Z5320,Z2369,Z2369⟩,⟨(R u121 Z3132 121),Z6088,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R u74 (R Z506 u66 66) 74) u78 78),(R Z4162 u78 78),(R Z7685 u88 88),(R (R u74 (R Z506 u66 66) 74) u78 78)⟩,⟨Z1519,(R (R Z4862 u8 8) u36 36),Z1519,Z1519⟩,⟨(R Z2563 u18 18),Z5461,(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨(R Z3286 u56 56),(R Z6528 u94 94),(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩,⟨⟨(R u80 Z809 80),Z4368,Z7785,(R u80 Z809 80)⟩,⟨(R (R Z1867 u98 98) u104 104),(R (R Z5017 u36 36) u56 56),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z5648 u56 56),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3463,Z6773,Z3463,Z3463⟩⟩,⟨⟨(R Z1040 u88 88),(R Z4578 u36 36),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u74 Z2162 74),(R Z5136 u78 78),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u57 Z2916 57),Z5799,(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z3699,(R Z6979 u88 88),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z4004 u8 8),Z7383,(R Z139 u71 71)⟩,⟨(R u27 Z1396 27),(R (R Z4780 u8 8) u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2406,Z5362,Z2406,Z2406⟩,⟨Z3174,(R Z6256 u98 98),Z3174,Z3174⟩⟩,⟨⟨(R u91 Z555 91),Z4226,(R (R Z7707 u94 94) u104 104),(R u91 Z555 91)⟩,⟨(R u91 Z1585 91),(R Z4887 u8 8),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2616,Z5491,Z2616,Z2616⟩,⟨Z3305,(R Z6571 u104 104),Z3305,Z3305⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4422,(R Z7809 u104 104),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u101 Z1895 101),Z5049,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2783,Z5691,Z2783,Z2783⟩,⟨Z3551,(R (R Z6829 u94 94) u98 98),Z3551,Z3551⟩⟩,⟨⟨Z1109,Z4632,Z1109,Z1109⟩,⟨(R Z2221 u108 108),(R Z5173 u78 78),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2944 121),(R Z5869 u56 56),(R u121 Z2944 121),(R u121 Z2944 121)⟩,⟨Z3776,(R Z6997 u98 98),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z4042 u8 8),(R (R Z7642 u88 88) u94 94),(R Z193 u66 66)⟩,⟨(R u91 Z1428 91),(R Z4806 u8 8),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2433,Z5398,Z2433,Z2433⟩,⟨(R Z3207 u94 94),(R (R Z6461 u88 88) u104 104),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z622,Z4271,(R Z7739 u98 98),Z622⟩,⟨(R Z1631 u16 16),(R Z4915 u78 78),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2651,(R Z5528 u56 56),Z2651,Z2651⟩,⟨Z3327,(R Z6619 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u82 (R Z933 u66 66) 82),Z4490,Z7842,(R u82 (R Z933 u66 66) 82)⟩,⟨(R u37 Z1961 37),(R Z5083 u78 78),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2803,Z5733,Z2803,Z2803⟩,⟨Z3596,(R Z6857 u104 104),Z3596,Z3596⟩⟩,⟨⟨(R (R Z1196 u85 85) u88 88),Z4670,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u37 Z2281 37),(R Z5192 u78 78),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2977 121),(R Z5999 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩,⟨Z3818,(R Z7015 u104 104),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3873,(R Z7337 u88 88),(R u1 Z16 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4720 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2341,Z5292,Z2341,Z2341⟩,⟨Z3096,Z6066,Z3096,Z3096⟩⟩,⟨⟨(R (R (R Z402 u71 71) u88 88) u104 104),(R Z4122 u78 78),(R (R Z7665 u88 88) u104 104),(R (R (R Z402 u71 71) u88 88) u104 104)⟩,⟨Z1507,(R (R Z4845 u8 8) u56 56),Z1507,Z1507⟩,⟨(R u57 Z2493 57),(R Z5433 u36 36),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3263,(R Z6492 u88 88),Z3263,Z3263⟩⟩,⟨⟨(R u7 Z738 7),Z4328,(R Z7766 u98 98),(R u7 Z738 7)⟩,⟨Z1799,Z4983,Z1799,Z1799⟩,⟨Z2692,(R Z5594 u56 56),Z2692,Z2692⟩,⟨Z3390,(R Z6720 u94 94),Z3390,Z3390⟩⟩,⟨⟨Z1007,Z4546,Z1007,Z1007⟩,⟨Z2086,(R Z5119 u78 78),Z2086,Z2086⟩,⟨Z2855,(R Z5776 u36 36),Z2855,Z2855⟩,⟨Z3661,Z6927,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3980 u8 8) u78 78),(R Z7359 u98 98),(R u1 Z42 1)⟩,⟨(R u91 Z1382 91),(R (R (R Z4758 u8 8) u36 36) u78 78),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2379 u78 78),Z5333,(R Z2379 u78 78),(R Z2379 u78 78)⟩,⟨(R u121 Z3142 121),Z6092,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R (R u74 (R Z511 u66 66) 74) u78 78),(R Z4178 u78 78),(R (R (R Z7689 u94 94) u98 98) u104 104),(R (R u74 (R Z511 u66 66) 74) u78 78)⟩,⟨(R u27 Z1554 27),(R (R Z4866 u8 8) u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2568,(R Z5466 u36 36),Z2568,Z2568⟩,⟨Z3292,(R (R Z6537 u98 98) u104 104),Z3292,Z3292⟩⟩,⟨⟨(R u80 Z813 80),Z4380,Z7789,(R u80 Z813 80)⟩,⟨(R u37 Z1879 37),Z5022,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2734 101),Z5661,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3510,Z6777,Z3510,Z3510⟩⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R Z4586 u36 36),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u44 Z2175 44),(R Z5145 u78 78),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2931 121),Z5844,(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨Z3743,(R Z6983 u94 94),Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4012 u8 8) u36 36),Z7387,(R (R Z164 u8 8) u36 36)⟩,⟨(R u27 Z1400 27),(R (R Z4789 u8 8) u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2414,Z5371,Z2414,Z2414⟩,⟨Z3180,Z6276,Z3180,Z3180⟩⟩,⟨⟨Z565,Z4244,(R (R Z7711 u94 94) u104 104),Z565⟩,⟨(R u91 Z1592 91),(R (R Z4898 u8 8) u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2626,Z5496,Z2626,Z2626⟩,⟨Z3309,Z6588,Z3309,Z3309⟩⟩,⟨⟨(R u82 Z910 82),(R Z4454 u56 56),(R Z7813 u104 104),(R u82 Z910 82)⟩,⟨(R u101 Z1899 101),(R Z5065 u78 78),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2791,(R Z5702 u56 56),Z2791,Z2791⟩,⟨Z3568,(R Z6834 u94 94),Z3568,Z3568⟩⟩,⟨⟨(R u82 Z1140 82),Z4646,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u44 Z2227 44),(R Z5177 u78 78),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2948 57),Z5954,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3784,(R Z7001 u104 104),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z4050 u78 78),(R (R Z7647 u88 88) u98 98),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1447,(R Z4812 u8 8),Z1447,Z1447⟩,⟨Z2437,Z5402,Z2437,Z2437⟩,⟨Z3211,(R Z6469 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R Z640 u5 5),Z4288,(R (R Z7744 u98 98) u104 104),(R Z640 u5 5)⟩,⟨Z1659,Z4921,Z1659,Z1659⟩,⟨Z2674,(R Z5544 u36 36),Z2674,Z2674⟩,⟨Z3351,(R Z6625 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u27 Z941 27),Z4508,Z7848,(R u27 Z941 27)⟩,⟨(R u37 (R u7 Z1971 7) 37),(R Z5090 u78 78),(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,⟨Z2824,Z5737,Z2824,Z2824⟩,⟨Z3615,(R Z6861 u104 104),Z3615,Z3615⟩⟩,⟨⟨Z1202,(R Z4680 u56 56),Z1202,Z1202⟩,⟨(R u37 Z2296 37),Z5214,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2982 121),Z6018,(R u121 Z2982 121),(R u121 Z2982 121)⟩,⟨Z3825,Z7025,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R Z7341 u88 88),(R u65 Z25 65)⟩,⟨(R Z1329 u18 18),Z4728,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R Z2350 u38 38),Z5296,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R Z3102 u108 108),(R Z6070 u104 104),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4142 u78 78),(R Z7675 u88 88),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1511,(R Z4852 u8 8),Z1511,Z1511⟩,⟨Z2537,Z5443,Z2537,Z2537⟩,⟨Z3268,(R (R Z6502 u94 94) u104 104),Z3268,Z3268⟩⟩,⟨⟨(R Z747 u16 16),Z4346,(R Z7771 u104 104),(R Z747 u16 16)⟩,⟨Z1812,Z4994,Z1812,Z1812⟩,⟨Z2696,(R Z5604 u56 56),Z2696,Z2696⟩,⟨Z3437,Z6726,Z3437,Z3437⟩⟩,⟨⟨(R Z1015 u18 18),(R Z4556 u36 36),(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z2112,(R Z5124 u78 78),Z2112,Z2112⟩,⟨Z2886,(R Z5780 u36 36),Z2886,Z2886⟩,⟨Z3668,Z6931,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3988 u8 8),Z7365,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 Z1387 91),(R (R (R Z4764 u8 8) u56 56) u78 78),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2385,Z5347,Z2385,Z2385⟩,⟨(R u121 Z3150 121),Z6100,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u27 Z529 27),(R Z4186 u78 78),(R (R Z7694 u94 94) u98 98),(R u27 Z529 27)⟩,⟨(R u27 Z1564 27),(R Z4874 u8 8),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u82 Z2580 82),(R Z5470 u36 36),(R u82 Z2580 82),(R u82 Z2580 82)⟩,⟨Z3296,(R Z6550 u98 98),Z3296,Z3296⟩⟩,⟨⟨(R u80 Z823 80),(R Z4406 u56 56),Z7795,(R u80 Z823 80)⟩,⟨(R u37 Z1885 37),Z5036,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2758,(R Z5670 u36 36),Z2758,Z2758⟩,⟨Z3519,(R Z6820 u88 88),Z3519,Z3519⟩⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z4598,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z2188,(R (R Z5154 u36 36) u78 78),Z2188,Z2188⟩,⟨(R u121 Z2935 121),Z5850,(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨Z3749,(R Z6988 u94 94),Z3749,Z3749⟩⟩⟩,⟨⟨⟨Z184,(R Z4022 u8 8),(R (R (R Z7633 u88 88) u94 94) u98 98),Z184⟩,⟨(R u27 Z1404 27),(R Z4797 u8 8),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2420,(R (R Z5378 u36 36) u56 56),Z2420,Z2420⟩,⟨Z3187,(R (R Z6449 u88 88) u94 94),Z3187,Z3187⟩⟩,⟨⟨(R u80 (R u74 Z592 74) 80),Z4252,(R Z7721 u94 94),(R u80 (R u74 Z592 74) 80)⟩,⟨Z1603,(R Z4902 u8 8),Z1603,Z1603⟩,⟨Z2639,Z5506,Z2639,Z2639⟩,⟨Z3313,(R Z6609 u104 104),Z3313,Z3313⟩⟩,⟨⟨(R u82 Z916 82),Z4468,(R Z7817 u104 104),(R u82 Z916 82)⟩,⟨(R u101 Z1904 101),(R Z5071 u78 78),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2795,(R Z5710 u36 36),Z2795,Z2795⟩,⟨Z3574,(R (R Z6840 u98 98) u104 104),Z3574,Z3574⟩⟩,⟨⟨(R u21 Z1152 21),Z4656,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u44 Z2235 44),(R (R Z5183 u56 56) u78 78),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2953 57),(R Z5982 u88 88),(R u57 Z2953 57),(R u57 Z2953 57)⟩,⟨Z3792,Z7006,Z3792,Z3792⟩⟩⟩,⟨⟨⟨Z289,Z4064,(R (R Z7651 u88 88) u98 98),Z289⟩,⟨Z1470,(R Z4823 u8 8),Z1470,Z1470⟩,⟨Z2443,Z5409,Z2443,Z2443⟩,⟨Z3239,(R Z6473 u88 88),Z3239,Z3239⟩⟩,⟨⟨(R Z666 u78 78),(R Z4300 u56 56),(R Z7754 u98 98),(R Z666 u78 78)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z4931,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2679,Z5567,Z2679,Z2679⟩,⟨Z3359,Z6656,Z3359,Z3359⟩⟩,⟨⟨(R u91 Z967 91),(R Z4516 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1995 101),(R (R Z5098 u56 56) u78 78),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2831 u56 56),(R Z5749 u56 56),(R Z2831 u56 56),(R Z2831 u56 56)⟩,⟨Z3632,Z6875,Z3632,Z3632⟩⟩,⟨⟨(R Z1222 u8 8),Z4688,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z2311 101),Z5240,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6038,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,⟨Z3837,Z7029,Z3837,Z3837⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3859,Z7034,(R u1 Z5 1)⟩,⟨(R (R Z1227 u8 8) u56 56),Z4704,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u101 Z2322 101),Z5251,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6058 u94 94),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4092,(R Z7657 u88 88),(R u7 Z317 7)⟩,⟨(R (R Z1498 u85 85) u94 94),(R Z4831 u8 8),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R Z2459 u16 16),Z5419,(R Z2459 u16 16),(R Z2459 u16 16)⟩,⟨Z3251,(R Z6482 u88 88),Z3251,Z3251⟩⟩,⟨⟨Z680,Z4308,(R Z7759 u98 98),Z680⟩,⟨(R (R Z1735 u36 36) u38 38),Z4945,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2684,Z5572,Z2684,Z2684⟩,⟨Z3378,Z6688,Z3378,Z3378⟩⟩,⟨⟨(R u91 Z979 91),Z4530,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z5105 u36 36) u78 78),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2840,(R Z5767 u36 36),Z2840,Z2840⟩,⟨Z3641,Z6882,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3888,(R Z7347 u94 94),(R u65 Z30 65)⟩,⟨(R u82 (R u74 Z1353 74) 82),(R (R Z4747 u8 8) u56 56),(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨Z2356,Z5310,Z2356,Z2356⟩,⟨(R u57 Z3112 57),Z6080,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u74 Z489 74),(R Z4156 u78 78),(R Z7680 u88 88),(R u74 Z489 74)⟩,⟨Z1516,(R (R Z4859 u8 8) u36 36),Z1516,Z1516⟩,⟨Z2555,Z5457,Z2555,Z2555⟩,⟨Z3277,(R Z6512 u94 94),Z3277,Z3277⟩⟩,⟨⟨(R u80 Z760 80),Z4360,Z7782,(R u80 Z760 80)⟩,⟨Z1854,Z5000,Z1854,Z1854⟩,⟨(R u37 Z2706 37),Z5636,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3451,(R Z6768 u94 94),Z3451,Z3451⟩⟩,⟨⟨(R u82 Z1030 82),(R Z4572 u36 36),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u44 Z2131 44),(R Z5131 u78 78),(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z5788 u36 36),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,⟨Z3692,(R Z6976 u88 88),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3996 u8 8),(R Z7374 u104 104),(R u65 Z118 65)⟩,⟨(R u91 Z1393 91),(R Z4775 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2401,Z5356,Z2401,Z2401⟩,⟨Z3167,(R Z6250 u94 94),Z3167,Z3167⟩⟩,⟨⟨(R u91 Z548 91),(R Z4216 u36 36),(R Z7701 u94 94),(R u91 Z548 91)⟩,⟨(R u27 Z1572 27),(R Z4882 u8 8),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2597,Z5488,Z2597,Z2597⟩,⟨Z3302,(R Z6568 u98 98),Z3302,Z3302⟩⟩,⟨⟨(R u80 Z828 80),Z4414,(R Z7806 u104 104),(R u80 Z828 80)⟩,⟨(R u101 Z1892 101),Z5044,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2778 u38 38),Z5687,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3546,(R Z6826 u88 88),Z3546,Z3546⟩⟩,⟨⟨(R u21 Z1103 21),Z4622,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R Z2217 u108 108),(R Z5170 u78 78),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2941 121),(R Z5857 u56 56),(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨Z3760,(R (R Z6993 u98 98) u104 104),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),(R (R Z4036 u8 8) u56 56),(R (R Z7639 u88 88) u94 94),(R Z189 u66 66)⟩,⟨(R u91 Z1425 91),(R Z4802 u8 8),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2430,Z5387,Z2430,Z2430⟩,⟨Z3201,(R Z6457 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u74 Z605 74),Z4264,(R Z7736 u98 98),(R u74 Z605 74)⟩,⟨(R Z1627 u16 16),(R (R Z4911 u36 36) u78 78),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2646,(R Z5522 u36 36),Z2646,Z2646⟩,⟨Z3321,(R Z6616 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u82 Z927 82),Z4478,Z7837,(R u82 Z927 82)⟩,⟨Z1958,(R (R Z5078 u36 36) u78 78),Z1958,Z1958⟩,⟨Z2800,(R Z5715 u36 36),Z2800,Z2800⟩,⟨Z3589,Z6852,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z1167 7),Z4664,(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z5189 u56 56) u78 78),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2974 121),Z5994,(R u121 Z2974 121),(R u121 Z2974 121)⟩,⟨Z3814,(R Z7012 u104 104),Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3864,(R (R Z7333 u88 88) u98 98),(R u1 Z10 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4714 u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2333,(R Z5276 u36 36),Z2333,Z2333⟩,⟨Z3074,(R Z6063 u98 98),Z3074,Z3074⟩⟩,⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),(R Z4108 u56 56),(R (R Z7662 u88 88) u104 104),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨Z1504,(R (R Z4839 u8 8) u36 36),Z1504,Z1504⟩,⟨(R u80 Z2477 80),Z5428,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3259,(R Z6489 u88 88),Z3259,Z3259⟩⟩,⟨⟨(R (R Z697 u10 10) u16 16),Z4318,(R Z7763 u98 98),(R (R Z697 u10 10) u16 16)⟩,⟨(R Z1788 u36 36),(R Z4962 u56 56),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2688,Z5587,Z2688,Z2688⟩,⟨Z3385,Z6699,Z3385,Z3385⟩⟩,⟨⟨Z989,(R Z4540 u56 56),Z989,Z989⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z5115 u78 78),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2850,(R Z5773 u36 36),Z2850,Z2850⟩,⟨Z3647,Z6923,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z3974 u8 8),(R (R Z7354 u98 98) u104 104),(R (R u65 Z34 65) u66 66)⟩,⟨(R u91 Z1379 91),(R (R Z4755 u8 8) u78 78),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2376,Z5321,Z2376,Z2376⟩,⟨(R u121 Z3136 121),Z6089,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R (R u74 (R Z507 u66 66) 74) u78 78),(R Z4164 u78 78),(R Z7686 u88 88),(R (R u74 (R Z507 u66 66) 74) u78 78)⟩,⟨Z1520,(R (R Z4863 u8 8) u36 36),Z1520,Z1520⟩,⟨(R Z2564 u18 18),Z5462,(R Z2564 u18 18),(R Z2564 u18 18)⟩,⟨(R Z3288 u56 56),(R Z6529 u94 94),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R u80 Z810 80),Z4374,Z7786,(R u80 Z810 80)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5018 u36 36),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z5650,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3465,Z6774,Z3465,Z3465⟩⟩,⟨⟨(R u21 Z1044 21),(R Z4580 u36 36),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z5138 u36 36) u78 78),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u57 Z2923 57),Z5820,(R u57 Z2923 57),(R u57 Z2923 57)⟩,⟨Z3727,(R Z6980 u88 88),Z3727,Z3727⟩⟩⟩,⟨⟨⟨Z141,(R Z4006 u8 8),Z7384,Z141⟩,⟨(R u27 Z1397 27),(R Z4781 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2409,Z5366,Z2409,Z2409⟩,⟨Z3175,(R Z6262 u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u91 Z557 91),Z4228,(R (R Z7708 u94 94) u104 104),(R u91 Z557 91)⟩,⟨(R u91 Z1586 91),(R Z4888 u8 8),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2618,Z5492,Z2618,Z2618⟩,⟨Z3306,(R Z6572 u104 104),Z3306,Z3306⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4428,(R Z7810 u104 104),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u101 Z1896 101),(R Z5052 u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2786,Z5692,Z2786,Z2786⟩,⟨Z3563,(R Z6830 u94 94),Z3563,Z3563⟩⟩,⟨⟨Z1110,(R Z4636 u56 56),Z1110,Z1110⟩,⟨Z2222,(R (R Z5174 u56 56) u78 78),Z2222,Z2222⟩,⟨(R u121 Z2945 121),(R Z5870 u56 56),(R u121 Z2945 121),(R u121 Z2945 121)⟩,⟨Z3778,(R Z6998 u98 98),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4044 u8 8),(R (R Z7643 u88 88) u98 98),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1429 91),(R (R Z4809 u8 8) u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2434,(R Z5399 u56 56),Z2434,Z2434⟩,⟨(R Z3208 u94 94),(R (R Z6462 u88 88) u104 104),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z628,Z4272,(R Z7740 u98 98),Z628⟩,⟨(R u80 Z1642 80),(R Z4916 u78 78),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2656,Z5529,Z2656,Z2656⟩,⟨Z3337,(R Z6620 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u82 (R Z934 u66 66) 82),(R Z4500 u56 56),Z7843,(R u82 (R Z934 u66 66) 82)⟩,⟨(R u37 (R u7 Z1962 7) 37),(R (R Z5084 u56 56) u78 78),(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,⟨Z2804,(R Z5734 u56 56),Z2804,Z2804⟩,⟨Z3598,(R Z6858 u104 104),Z3598,Z3598⟩⟩,⟨⟨(R (R (R Z1197 u71 71) u85 85) u88 88),Z4672,(R (R (R Z1197 u71 71) u85 85) u88 88),(R (R (R Z1197 u71 71) u85 85) u88 88)⟩,⟨(R u37 Z2284 37),Z5199,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2978 121),Z6008,(R u121 Z2978 121),(R u121 Z2978 121)⟩,⟨Z3820,Z7022,Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3874,(R Z7338 u88 88),(R u1 Z17 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4722,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2342,Z5293,Z2342,Z2342⟩,⟨(R Z3099 u108 108),Z6067,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4126 u78 78),(R (R Z7666 u88 88) u104 104),(R u1 Z421 1)⟩,⟨Z1508,(R Z4846 u8 8),Z1508,Z1508⟩,⟨(R u121 Z2516 121),Z5436,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3264,(R (R Z6496 u94 94) u98 98),Z3264,Z3264⟩⟩,⟨⟨(R u7 Z739 7),(R Z4330 u36 36),(R Z7767 u98 98),(R u7 Z739 7)⟩,⟨Z1800,Z4985,Z1800,Z1800⟩,⟨Z2693,Z5595,Z2693,Z2693⟩,⟨Z3432,(R Z6721 u98 98),Z3432,Z3432⟩⟩,⟨⟨Z1008,Z4548,Z1008,Z1008⟩,⟨(R u121 Z2093 121),(R Z5120 u78 78),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2856,(R Z5777 u36 36),Z2856,Z2856⟩,⟨Z3663,Z6928,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z88,(R Z3982 u8 8),(R Z7360 u98 98),Z88⟩,⟨(R u91 Z1383 91),(R (R Z4759 u8 8) u78 78),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2380 u78 78),Z5337,(R Z2380 u78 78),(R Z2380 u78 78)⟩,⟨(R u121 Z3143 121),Z6093,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z512,(R Z4180 u78 78),(R (R Z7691 u94 94) u98 98),Z512⟩,⟨(R u27 Z1558 27),(R (R Z4867 u8 8) u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u82 Z2571 82),(R Z5467 u36 36),(R u82 Z2571 82),(R u82 Z2571 82)⟩,⟨Z3293,(R (R Z6538 u98 98) u104 104),Z3293,Z3293⟩⟩,⟨⟨(R u80 Z820 80),(R Z4384 u36 36),Z7790,(R u80 Z820 80)⟩,⟨(R u37 Z1880 37),Z5026,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 Z2738 101),(R Z5665 u36 36),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3512,Z6778,Z3512,Z3512⟩⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R Z4588 u36 36),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u44 Z2179 44),(R Z5146 u78 78),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 Z2932 121),(R Z5847 u56 56),(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨Z3745,(R (R Z6984 u94 94) u104 104),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z4014 u8 8),Z7390,(R (R Z166 u8 8) u36 36)⟩,⟨(R u27 Z1401 27),(R Z4792 u8 8),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2415,Z5372,Z2415,Z2415⟩,⟨Z3181,Z6280,Z3181,Z3181⟩⟩,⟨⟨(R u44 Z574 44),Z4246,(R Z7718 u94 94),(R u44 Z574 44)⟩,⟨(R u91 Z1596 91),(R (R Z4899 u8 8) u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2627,(R Z5503 u56 56),Z2627,Z2627⟩,⟨Z3310,(R Z6605 u104 104),Z3310,Z3310⟩⟩,⟨⟨(R u82 Z911 82),(R Z4456 u56 56),(R Z7814 u104 104),(R u82 Z911 82)⟩,⟨(R u101 Z1901 101),(R Z5066 u78 78),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2792,(R Z5703 u56 56),Z2792,Z2792⟩,⟨Z3569,(R Z6836 u94 94),Z3569,Z3569⟩⟩,⟨⟨(R (R (R Z1145 u85 85) u88 88) u94 94),Z4648,(R (R (R Z1145 u85 85) u88 88) u94 94),(R (R (R Z1145 u85 85) u88 88) u94 94)⟩,⟨(R u44 Z2229 44),(R Z5178 u78 78),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2950 57),Z5966,(R u57 Z2950 57),(R u57 Z2950 57)⟩,⟨Z3786,Z7003,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z4052 u78 78),(R (R Z7648 u88 88) u98 98),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1455 21),(R (R Z4816 u8 8) u36 36),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2438,(R Z5404 u56 56),Z2438,Z2438⟩,⟨Z3219,(R Z6470 u88 88),Z3219,Z3219⟩⟩,⟨⟨(R Z643 u5 5),Z4290,(R (R Z7745 u98 98) u104 104),(R Z643 u5 5)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z4924,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2675,(R (R Z5547 u36 36) u56 56),Z2675,Z2675⟩,⟨Z3352,(R Z6626 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u27 Z945 27),Z4510,Z7850,(R u27 Z945 27)⟩,⟨(R u37 Z1972 37),(R Z5091 u78 78),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2827 u56 56),(R Z5739 u56 56),(R Z2827 u56 56),(R Z2827 u56 56)⟩,⟨Z3616,(R Z6862 u104 104),Z3616,Z3616⟩⟩,⟨⟨Z1203,Z4682,Z1203,Z1203⟩,⟨(R u101 Z2304 101),Z5215,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z2998,Z6021,Z2998,Z2998⟩,⟨Z3830,Z7026,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R Z7342 u88 88),(R u65 Z26 65)⟩,⟨(R Z1330 u10 10),Z4730,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2351 u38 38),Z5297,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R Z3103 u108 108),(R Z6071 u104 104),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4146 u78 78),(R Z7676 u88 88),(R u65 Z443 65)⟩,⟨Z1512,(R (R Z4855 u8 8) u56 56),Z1512,Z1512⟩,⟨Z2541,(R Z5444 u36 36),Z2541,Z2541⟩,⟨Z3270,(R (R Z6503 u94 94) u104 104),Z3270,Z3270⟩⟩,⟨⟨(R u80 Z751 80),Z4348,(R Z7772 u104 104),(R u80 Z751 80)⟩,⟨Z1813,Z4995,Z1813,Z1813⟩,⟨Z2697,Z5606,Z2697,Z2697⟩,⟨Z3441,Z6727,Z3441,Z3441⟩⟩,⟨⟨(R u82 Z1018 82),(R Z4560 u36 36),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z2117,(R Z5125 u78 78),Z2117,Z2117⟩,⟨Z2887,(R (R Z5783 u36 36) u56 56),Z2887,Z2887⟩,⟨Z3670,(R (R Z6971 u88 88) u94 94),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3990 u8 8),Z7368,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u91 Z1388 91),(R (R Z4765 u8 8) u78 78),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2388,Z5349,Z2388,Z2388⟩,⟨Z3155,(R Z6245 u88 88),Z3155,Z3155⟩⟩,⟨⟨(R u27 Z531 27),(R Z4188 u78 78),(R (R Z7695 u94 94) u98 98),(R u27 Z531 27)⟩,⟨(R u27 Z1565 27),(R Z4875 u8 8),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u82 Z2582 82),(R Z5471 u36 36),(R u82 Z2582 82),(R u82 Z2582 82)⟩,⟨Z3297,(R Z6558 u98 98),Z3297,Z3297⟩⟩,⟨⟨(R u80 (R Z824 u78 78) 80),(R Z4407 u56 56),Z7796,(R u80 (R Z824 u78 78) 80)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5037,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2771,(R Z5671 u36 36),Z2771,Z2771⟩,⟨Z3521,(R (R Z6821 u88 88) u104 104),Z3521,Z3521⟩⟩,⟨⟨Z1095,Z4604,Z1095,Z1095⟩,⟨Z2207,(R (R Z5155 u36 36) u78 78),Z2207,Z2207⟩,⟨(R u121 Z2936 121),Z5851,(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨Z3750,(R Z6989 u94 94),Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z185,(R Z4024 u8 8),(R (R Z7634 u88 88) u94 94),Z185⟩,⟨(R u91 Z1421 91),(R Z4798 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2424,(R Z5379 u36 36),Z2424,Z2424⟩,⟨Z3192,(R (R Z6450 u88 88) u94 94),Z3192,Z3192⟩⟩,⟨⟨(R u74 Z593 74),Z4254,(R Z7724 u94 94),(R u74 Z593 74)⟩,⟨Z1606,(R Z4903 u8 8),Z1606,Z1606⟩,⟨Z2641,Z5507,Z2641,Z2641⟩,⟨Z3314,(R Z6610 u104 104),Z3314,Z3314⟩⟩,⟨⟨(R u82 Z918 82),Z4470,Z7833,(R u82 Z918 82)⟩,⟨(R u101 Z1939 101),(R Z5072 u78 78),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2796,(R Z5711 u36 36),Z2796,Z2796⟩,⟨Z3575,(R Z6843 u98 98),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z1154 7),(R Z4658 u56 56),(R u7 Z1154 7),(R u7 Z1154 7)⟩,⟨(R u44 Z2236 44),(R Z5184 u78 78),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2954 57),(R Z5983 u88 88),(R u57 Z2954 57),(R u57 Z2954 57)⟩,⟨Z3795,Z7007,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u78 78),Z4076,(R (R Z7652 u88 88) u104 104),(R (R Z294 u66 66) u78 78)⟩,⟨Z1489,(R Z4825 u8 8),Z1489,Z1489⟩,⟨(R u44 Z2446 44),(R Z5412 u56 56),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3240,(R Z6474 u88 88),Z3240,Z3240⟩⟩,⟨⟨(R Z668 u78 78),Z4303,(R Z7755 u98 98),(R Z668 u78 78)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z4932,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2680,(R Z5568 u56 56),Z2680,Z2680⟩,⟨Z3372,Z6664,Z3372,Z3372⟩⟩,⟨⟨(R u91 Z970 91),Z4520,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1996 101),(R Z5099 u78 78),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2834,(R Z5760 u36 36),Z2834,Z2834⟩,⟨Z3633,Z6876,Z3633,Z3633⟩⟩,⟨⟨(R Z1223 u56 56),Z4690,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u101 Z2313 101),Z5241,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6040,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,⟨Z3839,Z7030,Z3839,Z3839⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3860,Z7035,(R u1 Z6 1)⟩,⟨Z1254,Z4708,Z1254,Z1254⟩,⟨Z2325,Z5252,Z2325,Z2325⟩,⟨Z3052,(R Z6060 u94 94),Z3052,Z3052⟩⟩,⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),Z4096,(R Z7658 u88 88),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨Z1501,(R (R Z4834 u8 8) u56 56),Z1501,Z1501⟩,⟨Z2464,(R Z5421 u36 36),Z2464,Z2464⟩,⟨Z3252,(R Z6484 u88 88),Z3252,Z3252⟩⟩,⟨⟨Z681,Z4312,(R Z7760 u98 98),Z681⟩,⟨Z1765,Z4947,Z1765,Z1765⟩,⟨Z2685,Z5578,Z2685,Z2685⟩,⟨Z3380,Z6690,Z3380,Z3380⟩⟩,⟨⟨(R u91 Z980 91),Z4532,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z5108 u78 78),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2841,(R (R Z5770 u36 36) u56 56),Z2841,Z2841⟩,⟨Z3642,Z6883,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3890,(R Z7349 u94 94),(R u65 Z31 65)⟩,⟨(R u27 Z1363 27),(R (R Z4752 u8 8) u78 78),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2358,Z5313,Z2358,Z2358⟩,⟨(R u57 Z3117 57),Z6084,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u74 Z495 74),(R Z4158 u78 78),(R Z7681 u88 88),(R u74 Z495 74)⟩,⟨Z1517,(R (R Z4860 u8 8) u36 36),Z1517,Z1517⟩,⟨Z2558,Z5459,Z2558,Z2558⟩,⟨Z3280,(R Z6513 u94 94),Z3280,Z3280⟩⟩,⟨⟨(R Z776 u71 71),Z4362,Z7783,(R Z776 u71 71)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z5013 u36 36),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R u37 Z2708 37),Z5644,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3456,(R Z6769 u98 98),Z3456,Z3456⟩⟩,⟨⟨(R u82 Z1031 82),(R (R Z4574 u36 36) u56 56),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z2134,(R (R Z5134 u56 56) u78 78),Z2134,Z2134⟩,⟨(R (R Z2910 u88 88) u104 104),Z5789,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,⟨Z3694,(R Z6977 u88 88),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3998 u8 8),(R Z7375 u104 104),(R u65 Z129 65)⟩,⟨Z1394,(R Z4776 u8 8),Z1394,Z1394⟩,⟨Z2403,Z5360,Z2403,Z2403⟩,⟨Z3172,(R Z6251 u94 94),Z3172,Z3172⟩⟩,⟨⟨(R u91 Z550 91),Z4218,(R Z7703 u94 94),(R u91 Z550 91)⟩,⟨(R u91 Z1580 91),(R (R Z4885 u8 8) u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2600,Z5489,Z2600,Z2600⟩,⟨Z3303,(R Z6569 u104 104),Z3303,Z3303⟩⟩,⟨⟨(R u80 (R Z829 u78 78) 80),Z4416,(R Z7807 u104 104),(R u80 (R Z829 u78 78) 80)⟩,⟨(R u101 Z1893 101),Z5045,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R (R Z2779 u38 38) u56 56),Z5688,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,⟨Z3548,(R Z6827 u88 88),Z3548,Z3548⟩⟩,⟨⟨(R u21 Z1104 21),Z4624,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R Z2219 u108 108),(R Z5171 u78 78),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2942 121),(R Z5863 u56 56),(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨Z3763,(R Z6995 u98 98),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4038 u8 8),(R (R Z7640 u88 88) u94 94),(R Z190 u66 66)⟩,⟨(R u91 Z1426 91),(R (R Z4803 u8 8) u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2431,Z5390,Z2431,Z2431⟩,⟨Z3205,(R Z6458 u88 88),Z3205,Z3205⟩⟩,⟨⟨(R u80 Z608 80),Z4267,(R Z7737 u98 98),(R u80 Z608 80)⟩,⟨Z1628,(R Z4913 u78 78),Z1628,Z1628⟩,⟨Z2647,Z5524,Z2647,Z2647⟩,⟨Z3322,(R Z6617 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u82 (R Z930 u66 66) 82),Z4480,Z7840,(R u82 (R Z930 u66 66) 82)⟩,⟨(R u37 Z1959 37),(R Z5081 u78 78),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2801,(R Z5716 u36 36),Z2801,Z2801⟩,⟨Z3593,Z6853,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z1168 7),Z4666,(R u7 Z1168 7),(R u7 Z1168 7)⟩,⟨Z2276,(R Z5190 u78 78),Z2276,Z2276⟩,⟨(R u121 Z2975 121),(R Z5997 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩,⟨Z3816,(R Z7013 u104 104),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3866,(R Z7334 u88 88),(R u1 Z11 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4716 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2335,Z5282,Z2335,Z2335⟩,⟨Z3089,(R Z6064 u98 98),Z3089,Z3089⟩⟩,⟨⟨(R u7 (R Z326 u5 5) 7),Z4112,(R (R Z7663 u88 88) u104 104),(R u7 (R Z326 u5 5) 7)⟩,⟨Z1505,(R Z4840 u8 8),Z1505,Z1505⟩,⟨(R (R Z2482 u104 104) u108 108),Z5431,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3260,(R Z6490 u88 88),Z3260,Z3260⟩⟩,⟨⟨Z724,Z4322,(R Z7764 u98 98),Z724⟩,⟨Z1791,Z4967,Z1791,Z1791⟩,⟨Z2690,(R Z5588 u36 36),Z2690,Z2690⟩,⟨Z3386,Z6700,Z3386,Z3386⟩⟩,⟨⟨Z995,Z4542,Z995,Z995⟩,⟨(R u57 Z2067 57),(R Z5116 u78 78),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2853,(R Z5774 u36 36),Z2853,Z2853⟩,⟨Z3649,(R Z6924 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3976 u8 8),(R Z7356 u98 98),(R u1 Z36 1)⟩,⟨(R u91 Z1380 91),(R (R Z4756 u8 8) u78 78),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2377 u78 78),Z5327,(R Z2377 u78 78),(R Z2377 u78 78)⟩,⟨(R u121 Z3137 121),Z6090,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),(R Z4166 u78 78),(R Z7687 u88 88),(R u74 (R Z509 u66 66) 74)⟩,⟨Z1524,(R (R (R Z4864 u8 8) u36 36) u56 56),Z1524,Z1524⟩,⟨(R Z2565 u18 18),Z5463,(R Z2565 u18 18),(R Z2565 u18 18)⟩,⟨(R Z3290 u56 56),(R Z6534 u98 98),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨(R u80 Z811 80),Z4376,Z7787,(R u80 Z811 80)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R Z5020 u36 36),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R u101 Z2729 101),Z5656,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3508,Z6775,Z3508,Z3508⟩⟩,⟨⟨(R u21 Z1046 21),(R Z4582 u36 36),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z2170,(R Z5141 u78 78),Z2170,Z2170⟩,⟨(R u57 Z2929 57),Z5841,(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z3729,(R Z6981 u88 88),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z155,(R Z4008 u8 8),Z7385,Z155⟩,⟨(R u27 Z1398 27),(R Z4782 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2411,(R Z5369 u56 56),Z2411,Z2411⟩,⟨Z3178,(R Z6264 u104 104),Z3178,Z3178⟩⟩,⟨⟨(R u91 Z558 91),(R Z4240 u56 56),(R (R Z7709 u94 94) u104 104),(R u91 Z558 91)⟩,⟨(R u91 Z1590 91),(R (R Z4890 u8 8) u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2621,Z5493,Z2621,Z2621⟩,⟨Z3307,Z6580,Z3307,Z3307⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R Z4432 u36 36),(R Z7811 u104 104),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u101 Z1897 101),(R Z5060 u78 78),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2788,Z5695,Z2788,Z2788⟩,⟨Z3564,(R (R Z6831 u94 94) u104 104),Z3564,Z3564⟩⟩,⟨⟨Z1111,Z4640,Z1111,Z1111⟩,⟨(R u44 Z2224 44),(R Z5175 u78 78),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2946,(R Z5871 u56 56),Z2946,Z2946⟩,⟨Z3780,(R Z6999 u98 98),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4046 u8 8),(R (R (R Z7644 u88 88) u98 98) u104 104),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1430 91),(R Z4810 u8 8),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2435,Z5400,Z2435,Z2435⟩,⟨(R Z3209 u94 94),(R (R Z6463 u88 88) u104 104),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z634,(R Z4276 u36 36),(R (R Z7742 u98 98) u104 104),Z634⟩,⟨(R u80 Z1651 80),(R Z4918 u78 78),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2662,(R Z5532 u36 36),Z2662,Z2662⟩,⟨Z3339,(R Z6621 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u82 (R Z935 u66 66) 82),Z4504,Z7846,(R u82 (R Z935 u66 66) 82)⟩,⟨(R u37 Z1969 37),(R Z5085 u78 78),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2805,Z5735,Z2805,Z2805⟩,⟨Z3613,(R Z6859 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R (R (R Z1198 u71 71) u85 85) u88 88),Z4676,(R (R (R Z1198 u71 71) u85 85) u88 88),(R (R (R Z1198 u71 71) u85 85) u88 88)⟩,⟨(R u37 Z2285 37),Z5201,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2979 121),Z6014,(R u121 Z2979 121),(R u121 Z2979 121)⟩,⟨Z3823,Z7023,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3875,(R Z7339 u88 88),(R (R u1 Z18 1) u5 5)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4724,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2345,(R Z5294 u56 56),Z2345,Z2345⟩,⟨Z3100,Z6068,Z3100,Z3100⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4130 u78 78),(R Z7673 u88 88),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1509,(R Z4847 u8 8),Z1509,Z1509⟩,⟨(R u121 Z2525 121),(R Z5439 u56 56),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3265,(R Z6500 u94 94),Z3265,Z3265⟩⟩,⟨⟨(R u7 Z742 7),(R Z4332 u36 36),(R Z7768 u98 98),(R u7 Z742 7)⟩,⟨Z1801,Z4986,Z1801,Z1801⟩,⟨Z2694,Z5596,Z2694,Z2694⟩,⟨Z3434,(R Z6723 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R Z1011 u18 18),Z4550,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R u121 Z2096 121),(R Z5122 u78 78),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2857,(R Z5778 u36 36),Z2857,Z2857⟩,⟨Z3665,Z6929,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3984 u8 8),(R Z7361 u98 98),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 Z1384 91),(R (R Z4760 u8 8) u78 78),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2381 u78 78),Z5340,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u121 Z3144 121),Z6096,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4182 u78 78),(R (R Z7692 u94 94) u98 98),(R u27 Z518 27)⟩,⟨(R u27 Z1559 27),(R Z4869 u8 8),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u82 Z2574 82),(R Z5468 u36 36),(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨Z3294,(R (R Z6539 u98 98) u104 104),Z3294,Z3294⟩⟩,⟨⟨(R u80 Z821 80),Z4396,Z7793,(R u80 Z821 80)⟩,⟨(R u37 Z1882 37),Z5029,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u101 Z2740 101),(R (R Z5668 u36 36) u56 56),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3515,(R (R Z6818 u88 88) u94 94),Z3515,Z3515⟩⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z4592,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z2181,(R Z5147 u78 78),Z2181,Z2181⟩,⟨(R u121 Z2933 121),(R Z5848 u56 56),(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨Z3746,(R Z6986 u94 94),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z4016 u8 8),Z7392,(R (R Z167 u8 8) u36 36)⟩,⟨(R u27 Z1402 27),(R (R Z4795 u8 8) u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2416,(R Z5376 u36 36),Z2416,Z2416⟩,⟨Z3183,Z6281,Z3183,Z3183⟩⟩,⟨⟨(R u44 Z585 44),Z4248,(R Z7719 u94 94),(R u44 Z585 44)⟩,⟨(R u91 Z1597 91),(R (R Z4900 u8 8) u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2630,(R Z5504 u56 56),Z2630,Z2630⟩,⟨Z3311,(R Z6606 u104 104),Z3311,Z3311⟩⟩,⟨⟨(R u82 Z913 82),Z4460,(R Z7815 u104 104),(R u82 Z913 82)⟩,⟨(R u101 Z1902 101),(R Z5067 u78 78),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2793,Z5705,Z2793,Z2793⟩,⟨Z3570,(R Z6837 u94 94),Z3570,Z3570⟩⟩,⟨⟨Z1148,Z4650,Z1148,Z1148⟩,⟨(R u44 Z2230 44),(R (R Z5179 u56 56) u78 78),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2951 57),Z5968,(R u57 Z2951 57),(R u57 Z2951 57)⟩,⟨Z3787,Z7004,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4054,(R (R Z7649 u88 88) u98 98),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1461 21),(R Z4819 u8 8),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u44 Z2440 44),Z5406,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3233,(R Z6471 u88 88),Z3233,Z3233⟩⟩,⟨⟨(R Z644 u5 5),Z4292,(R (R Z7746 u98 98) u104 104),(R Z644 u5 5)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z4925,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2677,(R Z5548 u36 36),Z2677,Z2677⟩,⟨Z3353,(R Z6627 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u27 Z954 27),Z4512,Z7851,(R u27 Z954 27)⟩,⟨(R u37 (R u7 Z1973 7) 37),(R (R Z5092 u36 36) u78 78),(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,⟨(R Z2829 u56 56),(R Z5747 u56 56),(R Z2829 u56 56),(R Z2829 u56 56)⟩,⟨Z3619,Z6871,Z3619,Z3619⟩⟩,⟨⟨Z1206,Z4684,Z1206,Z1206⟩,⟨(R u101 Z2307 101),Z5221,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6022,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,⟨Z3833,Z7027,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3882,(R (R Z7343 u94 94) u98 98),(R u65 Z27 65)⟩,⟨(R (R Z1331 u10 10) u18 18),Z4732,(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R Z2353 u38 38),Z5300,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3105,(R Z6072 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z447 65),(R Z4148 u78 78),(R Z7677 u88 88),(R u65 Z447 65)⟩,⟨Z1513,(R Z4856 u8 8),Z1513,Z1513⟩,⟨Z2544,(R Z5450 u56 56),Z2544,Z2544⟩,⟨Z3271,(R (R Z6504 u94 94) u104 104),Z3271,Z3271⟩⟩,⟨⟨(R u80 Z753 80),Z4352,(R Z7773 u104 104),(R u80 Z753 80)⟩,⟨Z1814,Z4996,Z1814,Z1814⟩,⟨Z2699,(R Z5610 u36 36),Z2699,Z2699⟩,⟨Z3443,Z6728,Z3443,Z3443⟩⟩,⟨⟨(R u82 Z1019 82),(R Z4564 u36 36),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u44 Z2119 44),(R Z5127 u78 78),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2890,(R (R Z5784 u36 36) u56 56),Z2890,Z2890⟩,⟨Z3689,(R (R Z6972 u88 88) u98 98),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3992 u8 8),(R Z7371 u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z1389 91),(R (R Z4766 u8 8) u78 78),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2389,Z5350,Z2389,Z2389⟩,⟨Z3158,(R Z6246 u88 88),Z3158,Z3158⟩⟩,⟨⟨(R u91 Z541 91),Z4210,(R (R Z7696 u94 94) u98 98),(R u91 Z541 91)⟩,⟨(R u27 Z1566 27),(R Z4876 u8 8),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u82 Z2585 82),(R Z5472 u36 36),(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨Z3298,(R Z6561 u98 98),Z3298,Z3298⟩⟩,⟨⟨(R u80 (R Z825 u78 78) 80),(R Z4408 u56 56),(R Z7803 u104 104),(R u80 (R Z825 u78 78) 80)⟩,⟨(R u101 Z1889 101),(R Z5038 u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R (R Z2774 u38 38) u56 56),Z5675,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3524,(R Z6823 u88 88),Z3524,Z3524⟩⟩,⟨⟨(R u21 Z1097 21),(R Z4608 u56 56),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z2209,(R (R Z5156 u36 36) u78 78),Z2209,Z2209⟩,⟨(R u121 Z2937 121),Z5852,(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨Z3754,(R Z6990 u94 94),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z186,(R Z4026 u8 8),(R (R (R Z7635 u88 88) u94 94) u104 104),Z186⟩,⟨(R u91 Z1422 91),(R Z4799 u8 8),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2425,(R Z5381 u36 36),Z2425,Z2425⟩,⟨Z3195,(R (R Z6452 u88 88) u94 94),Z3195,Z3195⟩⟩,⟨⟨(R u80 Z596 80),Z4256,(R Z7731 u94 94),(R u80 Z596 80)⟩,⟨Z1608,(R Z4904 u78 78),Z1608,Z1608⟩,⟨Z2642,Z5508,Z2642,Z2642⟩,⟨Z3315,(R Z6611 u104 104),Z3315,Z3315⟩⟩,⟨⟨(R u82 Z920 82),Z4472,Z7834,(R u82 Z920 82)⟩,⟨(R u101 Z1940 101),(R Z5075 u78 78),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2797,(R Z5712 u36 36),Z2797,Z2797⟩,⟨Z3577,(R Z6845 u98 98),Z3577,Z3577⟩⟩,⟨⟨(R u7 Z1158 7),(R Z4659 u56 56),(R u7 Z1158 7),(R u7 Z1158 7)⟩,⟨(R u44 Z2239 44),(R Z5185 u78 78),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2955 57),(R Z5984 u88 88),(R u57 Z2955 57),(R u57 Z2955 57)⟩,⟨Z3810,Z7008,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u78 78),Z4080,(R Z7654 u88 88),(R (R Z295 u66 66) u78 78)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z4826 u8 8),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u44 Z2447 44),Z5415,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3245,(R Z6475 u88 88),Z3245,Z3245⟩⟩,⟨⟨(R Z669 u78 78),Z4304,(R Z7756 u98 98),(R Z669 u78 78)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z4935,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2681,Z5569,Z2681,Z2681⟩,⟨Z3373,Z6672,Z3373,Z3373⟩⟩,⟨⟨(R u91 Z971 91),Z4524,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1998 101),(R Z5100 u78 78),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2837,(R Z5761 u36 36),Z2837,Z2837⟩,⟨Z3635,Z6878,Z3635,Z3635⟩⟩,⟨⟨(R (R Z1224 u8 8) u56 56),Z4692,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z2316 101),Z5242,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6054 u88 88),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,⟨Z3841,Z7031,Z3841,Z3841⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3861,Z7036,(R u1 Z7 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4710 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2329,Z5255,Z2329,Z2329⟩,⟨(R u44 Z3069 44),(R Z6061 u98 98),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),Z4098,(R Z7659 u88 88),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨Z1502,(R Z4836 u8 8),Z1502,Z1502⟩,⟨(R u80 Z2465 80),Z5424,(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3257,(R Z6485 u88 88),Z3257,Z3257⟩⟩,⟨⟨Z691,Z4314,(R Z7761 u98 98),Z691⟩,⟨Z1782,(R Z4948 u56 56),Z1782,Z1782⟩,⟨Z2686,Z5579,Z2686,Z2686⟩,⟨Z3382,Z6692,Z3382,Z3382⟩⟩,⟨⟨(R u91 Z982 91),Z4536,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5112 u78 78),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2842,(R Z5771 u36 36),Z2842,Z2842⟩,⟨Z3644,(R Z6920 u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3891,(R Z7351 u94 94),(R u65 Z32 65)⟩,⟨(R u27 Z1377 27),(R (R Z4753 u8 8) u78 78),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2367,Z5316,Z2367,Z2367⟩,⟨(R u57 Z3118 57),Z6086,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u74 Z501 74),(R Z4160 u78 78),(R Z7684 u88 88),(R u74 Z501 74)⟩,⟨Z1518,(R (R Z4861 u8 8) u36 36),Z1518,Z1518⟩,⟨Z2562,(R Z5460 u56 56),Z2562,Z2562⟩,⟨Z3283,(R Z6526 u94 94),Z3283,Z3283⟩⟩,⟨⟨(R u80 Z808 80),Z4366,Z7784,(R u80 Z808 80)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R Z5014 u36 36),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z5647 u56 56),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3458,(R Z6771 u104 104),Z3458,Z3458⟩⟩,⟨⟨Z1035,(R (R Z4576 u36 36) u56 56),Z1035,Z1035⟩,⟨(R u74 Z2150 74),(R Z5135 u78 78),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R (R Z2911 u88 88) u104 104),Z5793,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,⟨Z3696,(R Z6978 u88 88),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4002 u8 8),(R Z7376 u104 104),(R u65 Z130 65)⟩,⟨(R u27 Z1395 27),(R Z4777 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2404,Z5361,Z2404,Z2404⟩,⟨Z3173,(R Z6252 u94 94),Z3173,Z3173⟩⟩,⟨⟨(R u91 Z554 91),Z4222,(R (R Z7706 u94 94) u104 104),(R u91 Z554 91)⟩,⟨(R u91 Z1584 91),(R Z4886 u8 8),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2604,(R Z5490 u56 56),Z2604,Z2604⟩,⟨Z3304,(R Z6570 u104 104),Z3304,Z3304⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4418,(R Z7808 u104 104),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u101 Z1894 101),Z5048,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2781,Z5690,Z2781,Z2781⟩,⟨Z3550,(R Z6828 u88 88),Z3550,Z3550⟩⟩,⟨⟨(R u21 Z1105 21),Z4626,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z2220 u108 108),(R Z5172 u78 78),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2943 121),Z5866,(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨Z3775,(R Z6996 u98 98),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4040 u8 8),(R (R Z7641 u88 88) u94 94),(R Z191 u66 66)⟩,⟨(R u91 Z1427 91),(R Z4805 u8 8),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2432,Z5394,Z2432,Z2432⟩,⟨(R Z3206 u94 94),(R Z6460 u88 88),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z621,Z4270,(R Z7738 u98 98),Z621⟩,⟨(R Z1629 u16 16),(R Z4914 u78 78),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2649,Z5525,Z2649,Z2649⟩,⟨Z3326,(R Z6618 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u82 (R Z932 u66 66) 82),Z4488,Z7841,(R u82 (R Z932 u66 66) 82)⟩,⟨(R u37 Z1960 37),(R Z5082 u78 78),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2802,Z5732,Z2802,Z2802⟩,⟨Z3595,Z6855,Z3595,Z3595⟩⟩,⟨⟨(R (R (R Z1195 u71 71) u85 85) u88 88),Z4668,(R (R (R Z1195 u71 71) u85 85) u88 88),(R (R (R Z1195 u71 71) u85 85) u88 88)⟩,⟨(R u37 Z2278 37),(R Z5191 u78 78),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2976 121),(R Z5998 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩,⟨Z3817,(R Z7014 u104 104),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3868,(R (R Z7335 u88 88) u104 104),(R u1 Z15 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4718 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2339,Z5285,Z2339,Z2339⟩,⟨Z3093,Z6065,Z3093,Z3093⟩⟩,⟨⟨(R u80 Z390 80),Z4116,(R (R Z7664 u88 88) u104 104),(R u80 Z390 80)⟩,⟨Z1506,(R Z4842 u8 8),Z1506,Z1506⟩,⟨(R u57 Z2490 57),Z5432,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3262,(R Z6491 u88 88),Z3262,Z3262⟩⟩,⟨⟨(R u7 Z735 7),Z4326,(R Z7765 u98 98),(R u7 Z735 7)⟩,⟨Z1797,Z4979,Z1797,Z1797⟩,⟨Z2691,Z5591,Z2691,Z2691⟩,⟨Z3388,(R Z6719 u88 88),Z3388,Z3388⟩⟩,⟨⟨Z996,Z4544,Z996,Z996⟩,⟨(R u57 Z2076 57),(R (R Z5117 u36 36) u78 78),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2854,(R (R Z5775 u36 36) u56 56),Z2854,Z2854⟩,⟨Z3651,Z6926,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3978 u8 8) u78 78),(R Z7358 u98 98),(R u1 Z39 1)⟩,⟨(R u91 Z1381 91),(R (R Z4757 u8 8) u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2378 u78 78),Z5329,(R Z2378 u78 78),(R Z2378 u78 78)⟩,⟨(R u121 Z3138 121),Z6091,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R (R u74 (R Z510 u66 66) 74) u78 78),(R (R Z4176 u56 56) u78 78),(R (R Z7688 u94 94) u98 98),(R (R u74 (R Z510 u66 66) 74) u78 78)⟩,⟨Z1553,(R (R Z4865 u8 8) u36 36),Z1553,Z1553⟩,⟨(R Z2567 u18 18),(R Z5465 u36 36),(R Z2567 u18 18),(R Z2567 u18 18)⟩,⟨Z3291,(R Z6536 u98 98),Z3291,Z3291⟩⟩,⟨⟨(R u80 Z812 80),Z4378,Z7788,(R u80 Z812 80)⟩,⟨(R u37 Z1878 37),Z5021,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u101 Z2732 101),(R Z5659 u56 56),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3509,Z6776,Z3509,Z3509⟩⟩,⟨⟨(R u21 Z1051 21),(R Z4584 u36 36),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u44 Z2172 44),(R (R Z5144 u56 56) u78 78),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2930 121),(R Z5843 u56 56),(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z3742,(R (R Z6982 u94 94) u98 98),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4010 u8 8) u36 36),Z7386,(R (R Z163 u8 8) u36 36)⟩,⟨(R u27 Z1399 27),(R Z4783 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2412,Z5370,Z2412,Z2412⟩,⟨Z3179,Z6272,Z3179,Z3179⟩⟩,⟨⟨Z560,Z4242,(R (R Z7710 u94 94) u104 104),Z560⟩,⟨(R u91 Z1591 91),(R (R Z4894 u8 8) u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2623,Z5494,Z2623,Z2623⟩,⟨Z3308,Z6584,Z3308,Z3308⟩⟩,⟨⟨(R u65 Z872 65),Z4446,(R Z7812 u104 104),(R u65 Z872 65)⟩,⟨(R u101 Z1898 101),(R Z5061 u78 78),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2790,Z5699,Z2790,Z2790⟩,⟨Z3566,(R Z6833 u94 94),Z3566,Z3566⟩⟩,⟨⟨Z1115,Z4644,Z1115,Z1115⟩,⟨(R u44 Z2226 44),(R Z5176 u78 78),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2947 57),(R Z5907 u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3783,(R Z7000 u98 98),Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z247,(R Z4048 u8 8),(R (R Z7646 u88 88) u98 98),Z247⟩,⟨Z1446,(R Z4811 u8 8),Z1446,Z1446⟩,⟨(R u44 Z2436 44),Z5401,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R Z3210 u94 94),(R (R Z6464 u88 88) u104 104),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R Z639 u5 5),Z4284,(R (R Z7743 u98 98) u104 104),(R Z639 u5 5)⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z4919 u78 78),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R (R Z2672 u36 36) u56 56),(R Z5538 u56 56),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,⟨Z3341,(R Z6622 u104 104),Z3341,Z3341⟩⟩,⟨⟨Z936,Z4506,Z7847,Z936⟩,⟨(R u37 Z1970 37),(R Z5086 u78 78),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2806,Z5736,Z2806,Z2806⟩,⟨Z3614,(R Z6860 u104 104),Z3614,Z3614⟩⟩,⟨⟨(R (R Z1199 u71 71) u88 88),(R Z4678 u56 56),(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨(R u37 Z2291 37),Z5205,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2980 121),Z6016,(R u121 Z2980 121),(R u121 Z2980 121)⟩,⟨Z3824,Z7024,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3879,(R Z7340 u88 88),(R u65 Z24 65)⟩,⟨Z1307,Z4726,Z1307,Z1307⟩,⟨Z2348,Z5295,Z2348,Z2348⟩,⟨(R Z3101 u108 108),(R Z6069 u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4140 u78 78),(R Z7674 u88 88),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1510,(R (R Z4849 u8 8) u36 36),Z1510,Z1510⟩,⟨(R u121 Z2529 121),Z5441,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3267,(R (R Z6501 u94 94) u104 104),Z3267,Z3267⟩⟩,⟨⟨(R u7 Z744 7),Z4344,(R Z7770 u104 104),(R u7 Z744 7)⟩,⟨Z1811,Z4989,Z1811,Z1811⟩,⟨Z2695,Z5601,Z2695,Z2695⟩,⟨Z3436,Z6725,Z3436,Z3436⟩⟩,⟨⟨(R Z1013 u18 18),Z4552,(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R u121 Z2106 121),(R (R Z5123 u56 56) u78 78),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2858,(R (R Z5779 u36 36) u56 56),Z2858,Z2858⟩,⟨Z3666,Z6930,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3986 u8 8),(R Z7362 u104 104),(R u1 Z92 1)⟩,⟨(R u91 Z1385 91),(R (R Z4761 u8 8) u78 78),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2382,Z5341,Z2382,Z2382⟩,⟨(R u121 Z3149 121),Z6098,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4184 u78 78),(R (R Z7693 u94 94) u98 98),(R u27 Z522 27)⟩,⟨(R u27 Z1560 27),(R (R Z4872 u8 8) u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2578,(R (R Z5469 u36 36) u56 56),Z2578,Z2578⟩,⟨Z3295,(R (R Z6540 u98 98) u104 104),Z3295,Z3295⟩⟩,⟨⟨(R u80 Z822 80),Z4398,Z7794,(R u80 Z822 80)⟩,⟨(R u37 Z1883 37),Z5033,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2753,(R Z5669 u36 36),Z2753,Z2753⟩,⟨Z3517,(R (R Z6819 u88 88) u98 98),Z3517,Z3517⟩⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z4596,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z2185,(R (R Z5148 u36 36) u78 78),Z2185,Z2185⟩,⟨(R u121 Z2934 121),(R Z5849 u56 56),(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨Z3747,(R Z6987 u94 94),Z3747,Z3747⟩⟩⟩,⟨⟨⟨Z174,(R Z4020 u8 8),Z7396,Z174⟩,⟨(R u27 Z1403 27),(R Z4796 u8 8),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2418,(R Z5377 u36 36),Z2418,Z2418⟩,⟨Z3186,Z6283,Z3186,Z3186⟩⟩,⟨⟨(R (R Z586 u10 10) u16 16),Z4250,(R Z7720 u94 94),(R (R Z586 u10 10) u16 16)⟩,⟨(R u91 Z1598 91),(R Z4901 u8 8),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2632,(R Z5505 u56 56),Z2632,Z2632⟩,⟨Z3312,(R Z6607 u104 104),Z3312,Z3312⟩⟩,⟨⟨(R u82 Z914 82),Z4464,(R Z7816 u104 104),(R u82 Z914 82)⟩,⟨(R u101 Z1903 101),(R Z5070 u78 78),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2794,(R Z5709 u36 36),Z2794,Z2794⟩,⟨Z3572,(R Z6839 u98 98),Z3572,Z3572⟩⟩,⟨⟨(R u21 (R u7 Z1151 7) 21),Z4652,(R u21 (R u7 Z1151 7) 21),(R u21 (R u7 Z1151 7) 21)⟩,⟨(R u44 Z2233 44),(R Z5180 u78 78),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2952 57),(R Z5981 u88 88),(R u57 Z2952 57),(R u57 Z2952 57)⟩,⟨Z3789,Z7005,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z4060,(R (R Z7650 u88 88) u98 98),(R (R Z272 u5 5) u38 38)⟩,⟨(R u21 Z1467 21),(R (R Z4822 u8 8) u56 56),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u44 Z2441 44),(R Z5408 u56 56),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3234,(R Z6472 u88 88),Z3234,Z3234⟩⟩,⟨⟨(R Z665 u78 78),Z4296,(R (R Z7747 u98 98) u104 104),(R Z665 u78 78)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z4930,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2678,(R Z5550 u36 36),Z2678,Z2678⟩,⟨Z3357,(R Z6628 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u91 Z964 91),(R Z4514 u36 36),Z7852,(R u91 Z964 91)⟩,⟨(R u37 (R u7 Z1974 7) 37),(R Z5095 u78 78),(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,⟨(R Z2830 u56 56),(R Z5748 u56 56),(R Z2830 u56 56),(R Z2830 u56 56)⟩,⟨Z3620,Z6872,Z3620,Z3620⟩⟩,⟨⟨Z1212,Z4686,Z1212,Z1212⟩,⟨(R u101 Z2310 101),Z5235,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6028,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,⟨Z3835,Z7028,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3883,(R Z7344 u94 94),(R u65 Z28 65)⟩,⟨(R u82 (R u74 Z1347 74) 82),(R (R Z4733 u8 8) u78 78),(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨(R Z2354 u38 38),Z5304,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 Z3106 57),Z6077,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4150 u36 36) u78 78),(R Z7678 u88 88),(R u65 Z450 65)⟩,⟨Z1514,(R Z4857 u8 8),Z1514,Z1514⟩,⟨Z2547,Z5452,Z2547,Z2547⟩,⟨Z3274,(R Z6509 u94 94),Z3274,Z3274⟩⟩,⟨⟨(R u80 Z754 80),(R Z4354 u56 56),(R Z7774 u104 104),(R u80 Z754 80)⟩,⟨Z1815,Z4997,Z1815,Z1815⟩,⟨Z2700,(R Z5615 u36 36),Z2700,Z2700⟩,⟨Z3446,Z6729,Z3446,Z3446⟩⟩,⟨⟨Z1025,(R Z4566 u36 36),Z1025,Z1025⟩,⟨Z2122,(R (R Z5128 u36 36) u78 78),Z2122,Z2122⟩,⟨Z2896,(R (R Z5785 u36 36) u56 56),Z2896,Z2896⟩,⟨Z3690,(R Z6973 u88 88),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3994 u8 8),(R Z7372 u104 104),(R u65 Z116 65)⟩,⟨(R u91 Z1390 91),(R Z4769 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2392,Z5352,Z2392,Z2392⟩,⟨Z3160,(R Z6247 u88 88),Z3160,Z3160⟩⟩,⟨⟨(R u91 Z544 91),Z4212,(R (R Z7697 u94 94) u104 104),(R u91 Z544 91)⟩,⟨(R u27 Z1570 27),(R (R Z4879 u8 8) u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2588 u98 98),Z5481,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3299,(R Z6562 u98 98),Z3299,Z3299⟩⟩,⟨⟨(R u80 (R Z826 u78 78) 80),Z4410,(R Z7804 u104 104),(R u80 (R Z826 u78 78) 80)⟩,⟨(R u101 Z1890 101),Z5039,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R (R Z2776 u38 38) u56 56),Z5677,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,⟨Z3525,(R Z6824 u88 88),Z3525,Z3525⟩⟩,⟨⟨(R u21 Z1098 21),Z4612,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z2211,(R Z5165 u78 78),Z2211,Z2211⟩,⟨(R u121 Z2939 121),(R Z5853 u56 56),(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨Z3756,(R Z6991 u94 94),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z187,(R Z4032 u8 8),(R (R Z7637 u88 88) u94 94),Z187⟩,⟨(R u91 Z1423 91),(R Z4800 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2427,Z5382,Z2427,Z2427⟩,⟨Z3196,(R (R Z6454 u88 88) u98 98),Z3196,Z3196⟩⟩,⟨⟨(R u80 (R u74 Z602 74) 80),Z4258,(R (R Z7733 u98 98) u104 104),(R u80 (R u74 Z602 74) 80)⟩,⟨Z1617,(R Z4905 u78 78),Z1617,Z1617⟩,⟨Z2644,(R Z5511 u36 36),Z2644,Z2644⟩,⟨Z3316,(R Z6612 u104 104),Z3316,Z3316⟩⟩,⟨⟨(R u82 Z922 82),(R Z4474 u36 36),Z7835,(R u82 Z922 82)⟩,⟨(R u101 Z1941 101),(R Z5076 u78 78),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2798,(R (R Z5713 u36 36) u56 56),Z2798,Z2798⟩,⟨Z3578,(R Z6846 u98 98),Z3578,Z3578⟩⟩,⟨⟨(R u21 (R u7 Z1160 7) 21),(R Z4660 u56 56),(R u21 (R u7 Z1160 7) 21),(R u21 (R u7 Z1160 7) 21)⟩,⟨(R u44 Z2242 44),(R (R Z5187 u56 56) u78 78),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2956 57),(R Z5988 u94 94),(R u57 Z2956 57),(R u57 Z2956 57)⟩,⟨Z3811,(R Z7010 u104 104),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4084 u36 36),(R Z7655 u88 88),(R Z296 u66 66)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z4827 u8 8),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2449,Z5416,Z2449,Z2449⟩,⟨Z3246,(R Z6476 u88 88),Z3246,Z3246⟩⟩,⟨⟨Z670,Z4306,(R Z7757 u98 98),Z670⟩,⟨(R (R Z1733 u36 36) u38 38),Z4939,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2682,Z5570,Z2682,Z2682⟩,⟨Z3375,Z6676,Z3375,Z3375⟩⟩,⟨⟨(R u91 Z973 91),Z4526,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z2009 u71 71) u104 104),(R Z5103 u78 78),(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨Z2838,(R (R Z5764 u36 36) u56 56),Z2838,Z2838⟩,⟨Z3637,Z6880,Z3637,Z3637⟩⟩,⟨⟨(R (R Z1225 u8 8) u56 56),(R Z4696 u56 56),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u101 Z2317 101),Z5244,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6055 u88 88),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,⟨Z3854,Z7032,Z3854,Z3854⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34766 ok34766)
