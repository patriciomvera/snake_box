import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s22972 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026927928699289640) (lf 57349) (lf 57349)) (node (lf 16040583343) (lf 126457259884646) (lf 16040583343) (lf 16040583343)) (node (lf 14832853147) (lf 8781496945983028166692) (lf 14832853147) (lf 14832853147)) (lf 8389615675)) (node (node (lf 94568470126724) (lf 117657945423896) (lf 94568470126724) (lf 94568470126724)) (node (lf 12416524441) (lf 9445723832432693313544) (lf 12416524441) (lf 12416524441)) (lf 123710025212113) (lf 70927023808609)) (node (node (lf 999903581552459926) (lf 138551351017536) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575611) (lf 1343524) (lf 12953575611) (lf 12953575611)) (lf 66528037642281) (lf 3424565)) (node (node (lf 101716705222821) (lf 1144000075715706908) (lf 101716705222821) (lf 101716705222821)) (node (lf 7449862223) (lf 8560136011600552755226) (lf 7449862223) (lf 7449862223)) (lf 62129856946225) (lf 3260783))) (node (node (node (lf 1089541) (lf 107214464221236) (lf 1089541) (lf 1089541)) (node (lf 97318524526761) (lf 1135043453861691504) (lf 97318524526761) (lf 97318524526761)) (node (lf 123709890978005) (lf 8191345257408394657840) (lf 123709890978005) (lf 123709890978005)) (lf 70926889492541)) (node (node (lf 10671546515) (lf 136349911810076) (lf 10671546515) (lf 10671546515)) (node (lf 35738222026797) (lf 8559982881516640485388) (lf 35738222026797) (lf 35738222026797)) (lf 8634112179769926238370) (lf 141304359002337)) (node (node (lf 125905424130211) (lf 15033303136) (lf 125905424130211) (lf 125905424130211)) (node (lf 141300197744817) (lf 122056797306916) (lf 141300197744817) (lf 141300197744817)) (lf 893035) (lf 3547567)) (node (node (lf 1342130966160048162) (lf 8412670153098246389800) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 12470404365078758055954) (lf 129753378816036) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 70926083956785) (lf 3473785))) (node (node (node (lf 4765048839) (lf 123158725681248) (lf 4765048839) (lf 4765048839)) (node (lf 1098981675520925860) (lf 127552476479496) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 69825498701911) (lf 8707854103567829532742) (lf 69825498701911) (lf 69825498701911)) (lf 141304224522429)) (node (node (lf 102815008792731) (lf 98967589650476) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723570810925) (lf 8560027917512914272268) (lf 68723570810925) (lf 68723570810925)) (lf 134706081079461) (lf 3547567)) (node (node (lf 8412526037914533249156) (lf 8265096191712208519192) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630279) (lf 127555966140476) (lf 1630279) (lf 1630279)) (lf 68726792429613) (lf 3293515)) (node (node (lf 59926672416805) (lf 954873083708735532) (lf 59926672416805) (lf 59926672416805)) (node (lf 16376365269) (lf 114362497499206) (lf 16376365269) (lf 16376365269)) (lf 8121131109) (lf 13087604776))) (node (node (node (lf 110512261243017) (lf 125357412712548) (lf 110512261243017) (lf 110512261243017)) (node (lf 3825639465) (lf 6936714436824497684488) (lf 3825639465) (lf 3825639465)) (node (lf 140202699579551) (lf 8781650099156684619868) (lf 140202699579551) (lf 140202699579551)) (lf 141304358887647)) (node (node (lf 1279072875734867994) (lf 105565196386356) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 139100905971885) (lf 8707854071681992327180) (lf 139100905971885) (lf 139100905971885)) (lf 131407143297191) (lf 3309861)) (node (node (lf 1384489) (lf 7084360458003596869660) (lf 1384489) (lf 1384489)) (node (lf 1044949476249747592) (lf 130856648556636) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 69826572574767) (lf 3318163)) (node (node (lf 130303739076749) (lf 954873085050912832) (lf 130303739076749) (lf 130303739076749)) (node (lf 8120885273) (lf 129757271130206) (lf 8120885273) (lf 8120885273)) (lf 16443547861) (lf 878307490654584856)))) (node (node (node (node (lf 286739) (lf 1135014319756378152) (lf 286739) (lf 286739)) (node (lf 62125695688749) (lf 9150548947436481200212) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698569883) (lf 8707854084876131860516) (lf 14698569883) (lf 14698569883)) (lf 16980599019)) (node (node (lf 1425566) (lf 92369446043676) (lf 1425566) (lf 1425566)) (node (lf 1531963) (lf 96766418878476) (lf 1531963) (lf 1531963)) (lf 1153045214564942032) (lf 70927023611969)) (node (node (lf 11208532131) (lf 16644636792) (lf 11208532131) (lf 11208532131)) (node (lf 12819325103) (lf 1704016) (lf 12819325103) (lf 12819325103)) (lf 136904835915977) (lf 3359031)) (node (node (lf 128105521160357) (lf 810740299420041256) (lf 128105521160357) (lf 128105521160357)) (node (lf 184724396580942) (lf 8707755000186771390490) (lf 184724396580942) (lf 184724396580942)) (lf 70926084202577) (lf 3441009))) (node (node (node (lf 2483134469) (lf 878307492936286266) (lf 2483134469) (lf 2483134469)) (node (lf 864788446912544936) (lf 6493884492663606050824) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 139103053766813) (lf 8707908134668730171440) (lf 139103053766813) (lf 139103053766813)) (lf 114852675792889672658288700)) (node (node (lf 14429642887) (lf 95668786282536) (lf 14429642887) (lf 14429642887)) (node (lf 33539064504349) (lf 108861046964236) (lf 33539064504349) (lf 33539064504349)) (lf 7315726437) (lf 141304358772929)) (node (node (lf 99517413531813) (lf 15301738596) (lf 99517413531813) (lf 99517413531813)) (node (lf 869299194305118384) (lf 103365904662576) (lf 869299194305118384) (lf 869299194305118384)) (lf 1007723) (lf 3260741)) (node (node (lf 3288703013) (lf 1035920280788975656) (lf 3288703013) (lf 3288703013)) (node (lf 14698602707) (lf 114361021104176) (lf 14698602707) (lf 14698602707)) (lf 1007733) (lf 3375485))) (node (node (node (lf 13355786375) (lf 963886881576763476) (lf 13355786375) (lf 13355786375)) (node (lf 466983) (lf 8559982879317617229832) (lf 466983) (lf 466983)) (node (lf 105785658228184424664186958) (lf 8707908146763358076998) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 139104127525053)) (node (node (lf 120407194820755) (lf 116559775957036) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115557187765) (lf 8560081960708442816524) (lf 106115557187765) (lf 106115557187765)) (lf 1099005867797004452) (lf 3227913)) (node (node (lf 6912548903) (lf 9150593950447406153752) (lf 6912548903) (lf 6912548903)) (node (lf 127008023060679) (lf 114362497499206) (lf 127008023060679) (lf 127008023060679)) (lf 139104127639781) (lf 3244369)) (node (node (lf 33538124849165) (lf 9298185928430976794668) (lf 33538124849165) (lf 33538124849165)) (node (lf 118211661586583) (lf 130855172161606) (lf 118211661586583) (lf 118211661586583)) (lf 8389566549) (lf 13087752250))) (node (node (node (lf 7379454317793297612932) (lf 126456924340326) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 4362543129) (lf 7674638242969750470664) (lf 4362543129) (lf 4362543129)) (node (lf 1144037465621446814) (lf 9445777921807710224476) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 140203773386943)) (node (node (lf 121508719730829) (lf 105565599039546) (lf 121508719730829) (lf 121508719730829)) (node (lf 9298023808194401697964) (lf 8781650055176219508748) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1071984270166769830) (lf 3457321)) (node (node (lf 57727112224777) (lf 9297996768450533867548) (lf 57727112224777) (lf 57727112224777)) (node (lf 876623) (lf 140753058660456) (lf 876623) (lf 876623)) (lf 110621361578709332299202606) (lf 3457381)) (node (node (lf 1062946280693858444) (lf 9298113881832055013440) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8120967193) (lf 140753058660456) (lf 8120967193) (lf 8120967193)) (lf 8658034793) (lf 1035935126880305176)))) (node (node (node (node (lf 1597573) (lf 1026927928967725100) (lf 1597573) (lf 1597573)) (node (lf 35737416605737) (lf 1144030862041284692) (lf 35737416605737) (lf 35737416605737)) (node (lf 68725987057749) (lf 9445804912619148918820) (lf 68725987057749) (lf 68725987057749)) (lf 17114816731)) (node (node (lf 14161240211) (lf 105563585773596) (lf 14161240211) (lf 14161240211)) (node (lf 138001528610971) (lf 120955675049996) (lf 138001528610971) (lf 138001528610971)) (lf 140752589668560) (lf 70926889525345)) (node (node (lf 29140078370853) (lf 123159530176596) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325167) (lf 1933420) (lf 17114325167) (lf 17114325167)) (lf 128108474212521) (lf 3178813)) (node (node (lf 128104984289417) (lf 8412580081105698816040) (lf 128104984289417) (lf 128104984289417)) (node (lf 184725470445649) (lf 9445804907121590779930) (lf 184725470445649) (lf 184725470445649)) (lf 62129722695761) (lf 3391859))) (node (node (node (lf 11074084997) (lf 963877535526600768) (lf 11074084997) (lf 11074084997)) (node (lf 105564995944616) (lf 9445363544462503018504) (lf 105564995944616) (lf 105564995944616)) (node (lf 139103053717661) (lf 8560280145480326545468) (lf 139103053717661) (lf 139103053717661)) (lf 139105067180253)) (node (node (lf 101165338640520) (lf 123156577386536) (lf 101165338640520) (lf 101165338640520)) (node (lf 68723570860061) (lf 129751768203276) (lf 68723570860061) (lf 68723570860061)) (lf 7852564517) (lf 141303956119745)) (node (node (lf 125905424130181) (lf 16912449648) (lf 125905424130181) (lf 125905424130181)) (node (lf 1153027620231119024) (lf 122057602613296) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 16040943843) (lf 3211591)) (node (node (lf 4094009381) (lf 1144006672785473576) (lf 4094009381) (lf 4094009381)) (node (lf 1744981) (lf 129754184122416) (lf 1744981) (lf 1744981)) (lf 2007267) (lf 3359103))) (node (node (node (lf 13355901063) (lf 1135023667417153620) (lf 13355901063) (lf 13355901063)) (node (lf 1515687) (lf 108860778528776) (lf 1515687) (lf 1515687)) (node (lf 140202833862875) (lf 8191345275000580702288) (lf 140202833862875) (lf 140202833862875)) (lf 9335178535360133824700)) (node (node (lf 981886983952629915) (lf 126455380754476) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103916399599773) (lf 8560136003903971360780) (lf 103916399599773) (lf 103916399599773)) (lf 61029942616135) (lf 3195149)) (node (node (lf 11342766215) (lf 756690506821730332) (lf 11342766215) (lf 11342766215)) (node (lf 1035937878814244998) (lf 120960238452816) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 138554371817700) (lf 3277145)) (node (node (lf 103915728511141) (lf 7084387492795500675124) (lf 103915728511141) (lf 103915728511141)) (node (lf 118211594469526) (lf 129756331606096) (lf 118211594469526) (lf 118211594469526)) (lf 7852433461) (lf 14362894422))) (node (node (node (lf 147336437276676) (lf 136352529055856) (lf 147336437276676) (lf 147336437276676)) (node (lf 8120639513) (lf 8117414143935113560072) (lf 8120639513) (lf 8120639513)) (lf 53332690051153) (lf 1153061708313116862)) (node (node (lf 990895282651873420) (lf 138550948364346) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9298023808193998979228) (lf 9445777877827245113356) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 66527500755045) (lf 3260715)) (node (node (lf 89464347826474012186542088) (lf 8486457122796149047324) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1925315) (lf 120956614574106) (lf 1925315) (lf 1925315)) (lf 139654017663206) (lf 3309929)) (node (node (lf 1433647) (lf 1135012667536048192) (lf 1433647) (lf 1433647)) (node (lf 6376104027) (lf 6936768495413189017636) (lf 6376104027) (lf 6376104027)) (lf 141303956185273) (lf 878304192388087836)))) (node (node (node (node (lf 1335443) (lf 878304193998700596) (lf 1335443) (lf 1335443)) (node (lf 11215908654132681343016) (lf 9150621013826612281444) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 12839366271999406669852) (lf 8707755012281399296048) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 9372081034554964132026)) (node (node (lf 10268893331) (lf 123155772080156) (lf 10268893331) (lf 10268893331)) (node (lf 137451571470490) (lf 130851279847436) (lf 137451571470490) (lf 137451571470490)) (lf 15504023779) (lf 70926621089857)) (node (node (lf 88253503491431971867082756) (lf 123159664394326) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11806208975238779568176) (lf 103365099356196) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1117020816129196200) (lf 3375425)) (node (node (lf 8560118005452542083208) (lf 1035937876733116456) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1835217) (lf 114360215797796) (lf 1835217) (lf 1835217)) (lf 62129722499121) (lf 3375481))) (node (node (node (lf 1543577607) (lf 1116999922857476160) (lf 1543577607) (lf 1543577607)) (node (lf 1387172460663054372) (lf 103363220307976) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 1135028616763703452) (lf 8781587036667273412678) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 141304224719069)) (node (node (lf 10404224882845128286226) (lf 136350717116456) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 35738221912093) (lf 6936714439023520940044) (lf 35738221912093) (lf 35738221912093)) (lf 130307497681061) (lf 1157564758855778496)) (node (node (lf 125906229436549) (lf 139654889193596) (lf 125906229436549) (lf 125906229436549)) (node (lf 1859779) (lf 108864268189756) (lf 1859779) (lf 1859779)) (lf 62129722712165) (lf 3162443)) (node (node (lf 7315365933) (lf 7084387488397454164012) (lf 7315365933) (lf 7315365933)) (node (lf 14765695186) (lf 127555966140476) (lf 14765695186) (lf 14765695186)) (lf 1859795) (lf 3539327))) (node (node (node (lf 1188972292462395396) (lf 123158389456992) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1368215) (lf 127552476479496) (lf 1368215) (lf 1368215)) (node (lf 140202833862815) (lf 9445732879214366670928) (lf 140202833862815) (lf 140202833862815)) (lf 70927023726655)) (node (node (lf 33537051025421) (lf 139649520484396) (lf 33537051025421) (lf 33537051025421)) (node (lf 139101174472885) (lf 8117504218126684389388) (lf 139101174472885) (lf 139101174472885)) (lf 131407277777095) (lf 3162395)) (node (node (lf 11745419399) (lf 7084324429206577840156) (lf 11745419399) (lf 11745419399)) (node (lf 128106595147913) (lf 140751448047696) (lf 128106595147913) (lf 128106595147913)) (lf 138554371768492) (lf 3277149)) (node (node (lf 130304812916909) (lf 963869283820683316) (lf 130304812916909) (lf 130304812916909)) (node (lf 8120885333) (lf 129757136912476) (lf 8120885333) (lf 8120885333)) (lf 16712114357) (lf 1597552))) (node (node (node (lf 94568470126724) (lf 1144052856904466556) (lf 94568470126724) (lf 94568470126724)) (node (lf 16711622837) (lf 8560181037701221892104) (lf 16711622837) (lf 16711622837)) (lf 6510321745) (lf 70927023841393)) (node (node (lf 12819095707) (lf 123158187999296) (lf 12819095707) (lf 12819095707)) (node (lf 8523358271) (lf 103364428267546) (lf 8523358271) (lf 8523358271)) (lf 66527500754985) (lf 3211569)) (node (node (lf 92919941079177) (lf 9371954881531346681884) (lf 92919941079177) (lf 92919941079177)) (node (lf 6376005711) (lf 8117306067439661121562) (lf 6376005711) (lf 6376005711)) (lf 1144045712696983726) (lf 3260781)) (node (node (lf 12819243183) (lf 116561655234644) (lf 12819243183) (lf 12819243183)) (node (lf 6376087579) (lf 8707655926492527198244) (lf 6376087579) (lf 6376087579)) (lf 136905574121656) (lf 107212987826206))))) (node (node (node (node (node (lf 286725) (lf 1035935127954047016) (lf 286725) (lf 286725)) (node (lf 1071961176731410598) (lf 1117019164847833190) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14967070931) (lf 8117459195324550135844) (lf 14967070931) (lf 14967070931)) (lf 8523833435)) (node (node (lf 11745353863) (lf 123155503644696) (lf 11745353863) (lf 11745353863)) (node (lf 16711622825) (lf 84671790792716) (lf 16711622825) (lf 16711622825)) (lf 141302345490653) (lf 70927023808577)) (node (node (lf 1335331) (lf 139650862661696) (lf 1335331) (lf 1335331)) (node (lf 12953575599) (lf 1441840) (lf 12953575599) (lf 12953575599)) (lf 13282196226605860044840) (lf 3473717)) (node (node (lf 97318121808009) (lf 9298275991627431346204) (lf 97318121808009) (lf 97318121808009)) (node (lf 1712209) (lf 8117459189826991996954) (lf 1712209) (lf 1712209)) (lf 70926084202601) (lf 3285391))) (node (node (node (lf 872488965) (lf 1116999922052169780) (lf 872488965) (lf 872488965)) (node (lf 106114751783085) (lf 1144050653250650224) (lf 106114751783085) (lf 106114751783085)) (node (lf 139103322218715) (lf 8560280138883256778800) (lf 139103322218715) (lf 139103322218715)) (lf 70926889361469)) (node (node (lf 14429642899) (lf 138548935098396) (lf 14429642899) (lf 14429642899)) (node (lf 35738222026781) (lf 90169349013516) (lf 35738222026781) (lf 35738222026781)) (lf 1876069) (lf 141304359002305)) (node (node (lf 99517413499043) (lf 136354475212896) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115557171377) (lf 127554355527716) (lf 106115557171377) (lf 106115557171377)) (lf 7449960547) (lf 3178821)) (node (node (lf 1342130966965370924) (lf 8486529186987256873000) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14430150867) (lf 130852890460196) (lf 14430150867) (lf 14430150867)) (lf 111225898279995991999184976) (lf 3539321))) (node (node (node (lf 1122439) (lf 13423370352) (lf 1122439) (lf 1122439)) (node (lf 134153036562613) (lf 6493947543058389352456) (lf 134153036562613) (lf 134153036562613)) (node (lf 69825498701855) (lf 8781641079862801956934) (lf 69825498701855) (lf 69825498701855)) (lf 139104664527069)) (node (node (lf 120407194837147) (lf 102266124582956) (lf 120407194837147) (lf 120407194837147)) (node (lf 68723570810909) (lf 8707601870102859120652) (lf 68723570810909) (lf 68723570810909)) (lf 1099008067021611234) (lf 3383707)) (node (node (lf 8412526040113556504708) (lf 9150539907251877609496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1468229559387799623) (lf 129754989428796) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 13429734148749317144620) (lf 3342667)) (node (node (lf 33538393350157) (lf 1026930677746794540) (lf 33538393350157) (lf 33538393350157)) (node (lf 1761367) (lf 120959567364166) (lf 1761367) (lf 1761367)) (lf 8121131093) (lf 13087637548))) (node (node (node (lf 756688309476966532) (lf 1117018065000661092) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 3825639449) (lf 7674584199774221926408) (lf 3825639449) (lf 3825639449)) (node (lf 1144037465621479638) (lf 9445732885811436437596) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 141304358887615)) (node (node (lf 103914386186381) (lf 123157382692916) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100905971869) (lf 8781641047976964751372) (lf 139100905971869) (lf 139100905971869)) (lf 1071984270166999238) (lf 3375401)) (node (node (lf 26940786663433) (lf 9297969746852769595420) (lf 26940786663433) (lf 26940786663433)) (node (lf 127556839325832) (lf 140752253354076) (lf 127556839325832) (lf 127556839325832)) (lf 110621361578709332567834702) (lf 3514795)) (node (node (lf 130304812884109) (lf 109964048597056) (lf 130304812884109) (lf 130304812884109)) (node (lf 8120967253) (lf 130856782774366) (lf 8120967253) (lf 8120967253)) (lf 16443547829) (lf 109964250251288)))) (node (node (node (node (lf 1106053) (lf 1144021519011135528) (lf 1106053) (lf 1106053)) (node (lf 35737416622121) (lf 9150593983432754987092) (lf 35737416622121) (lf 35737416622121)) (node (lf 16846119067) (lf 8781641061171104284708) (lf 16846119067) (lf 16846119067)) (lf 16980599003)) (node (node (lf 11678236806) (lf 94568469331996) (lf 11678236806) (lf 11678236806)) (node (lf 4094124059) (lf 103363488743436) (lf 4094124059) (lf 4094124059)) (lf 123709958095056) (lf 70926889590897)) (node (node (lf 15235063971) (lf 16913072252) (lf 15235063971) (lf 15235063971)) (node (lf 12819325087) (lf 1802332) (lf 12819325087) (lf 12819325087)) (lf 128108608430249) (lf 3408183)) (node (node (lf 128104447385737) (lf 900822191330246696) (lf 128104447385737) (lf 128104447385737)) (node (lf 184725470322766) (lf 8191345245313766752282) (lf 184725470322766) (lf 184725470322766)) (lf 70926084202545) (lf 3457393))) (node (node (node (lf 106501) (lf 107214866874426) (lf 106501) (lf 106501)) (node (lf 97318457409704) (lf 7305541231908302716936) (lf 97318457409704) (lf 97318457409704)) (node (lf 139103322218709) (lf 8781695110963702595632) (lf 139103322218709) (lf 139103322218709)) (lf 141304224768237)) (node (node (lf 1677910025) (lf 102265856147496) (lf 1677910025) (lf 1677910025)) (node (lf 68723570860085) (lf 120955675049996) (lf 68723570860085) (lf 68723570860085)) (lf 7047258149) (lf 141304224751841)) (node (node (lf 95119098552453) (lf 136354743648356) (lf 95119098552453) (lf 95119098552453)) (node (lf 9445602264933595545776) (lf 108863462883376) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 16040960235) (lf 3293509)) (node (node (lf 4094042157) (lf 9150620980841263448104) (lf 4094042157) (lf 4094042157)) (node (lf 14430134419) (lf 120958090969136) (lf 14430134419) (lf 14430134419)) (lf 1007715) (lf 3391869))) (node (node (node (lf 1237127) (lf 1008922877850550356) (lf 1237127) (lf 1237127)) (node (lf 516135) (lf 90169080578056) (lf 516135) (lf 516135)) (node (lf 105784551419033653416149022) (lf 8781713137456840015942) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 9445872513900345131196)) (node (node (lf 120409073901723) (lf 117659287601196) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115557187757) (lf 8707655913298387664908) (lf 106115557187757) (lf 106115557187757)) (lf 1099008066820260004) (lf 3260681)) (node (node (lf 6912598055) (lf 900812294920142876) (lf 6912598055) (lf 6912598055)) (node (lf 127007083520135) (lf 120959567364166) (lf 127007083520135) (lf 127007083520135)) (lf 130307900350637) (lf 3293521)) (node (node (lf 59927477723173) (lf 9371972904725949218860) (lf 59927477723173) (lf 59927477723173)) (node (lf 122609976533143) (lf 140750776959046) (lf 122609976533143) (lf 122609976533143)) (lf 8389566517) (lf 13087801408))) (node (node (node (lf 900812294652502150) (lf 1117019164512288870) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 8120705081) (lf 8117360100739585015816) (lf 8120705081) (lf 8120705081)) (node (lf 1144036915530088606) (lf 9445804943405474496604) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 1153061709118554334)) (node (node (lf 103364630364300) (lf 123157785346106) (lf 103364630364300) (lf 103364630364300)) (node (lf 9298023808194401697948) (lf 9445732841830971326476) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1071983720075411622) (lf 3162411)) (node (node (lf 57727649128457) (lf 9298023790048298139676) (lf 57727649128457) (lf 57727649128457)) (node (lf 876635) (lf 130857722298476) (lf 876635) (lf 876635)) (lf 131407411994799) (lf 3359079)) (node (node (lf 1062952877965025420) (lf 9371900858127027437632) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1549304248956272724) (lf 130857722298476) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 13872528070710125199416) (lf 107212585173016)))) (node (node (node (node (lf 1204359) (lf 107213927350316) (lf 1204359) (lf 1204359)) (node (lf 62125695672361) (lf 9372081013107238862932) (lf 62125695672361) (lf 62125695672361)) (node (lf 53332555767837) (lf 8707709976285125509168) (lf 53332555767837) (lf 53332555767837)) (lf 17114816699)) (node (node (lf 115459056910483) (lf 13423050780) (lf 115459056910483) (lf 115459056910483)) (node (lf 104466222637210) (lf 122055186694156) (lf 104466222637210) (lf 104466222637210)) (lf 140752589652176) (lf 70926889525313)) (node (node (lf 55528357437477) (lf 125358553464916) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325151) (lf 1949806) (lf 17114325151) (lf 17114325151)) (lf 136904835670185) (lf 3277117)) (node (node (lf 6789194545579406164104) (lf 864783494948585512) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15034097864) (lf 96768029491236) (lf 15034097864) (lf 15034097864)) (lf 62129722695729) (lf 3473779))) (node (node (node (lf 11074117765) (lf 1026927930309902400) (lf 11074117765) (lf 11074117765)) (node (lf 1387141674337476644) (lf 1114120) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 1135030266232520916) (lf 8781641074365243818044) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 139105067180221)) (node (node (lf 101165338640520) (lf 125355600674856) (lf 101165338640520) (lf 101165338640520)) (node (lf 35738221977645) (lf 130851279847436) (lf 35738221977645) (lf 35738221977645)) (lf 107598678076773038304280612) (lf 1157564759124410592)) (node (node (lf 99517413499013) (lf 17046683760) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620096901296) (lf 127555160834096) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 16846282987) (lf 3227975)) (node (node (lf 3020201997) (lf 6862999537914772619308) (lf 3020201997) (lf 3020201997)) (node (lf 696403) (lf 130853695766576) (lf 696403) (lf 696403)) (lf 2007251) (lf 3383707))) (node (node (node (lf 13356032135) (lf 1035945575126450262) (lf 13356032135) (lf 13356032135)) (node (lf 1515671) (lf 114358336749576) (lf 1515671) (lf 1515671)) (node (lf 123710025195679) (lf 8560280156475442823248) (lf 123710025195679) (lf 123710025195679)) (lf 9445872510601273245884)) (node (node (lf 981886983818403986) (lf 11543642156) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 139100906021037) (lf 8117459182130410602508) (lf 139100906021037) (lf 139100906021037)) (lf 13208364209916567371814) (lf 3244301)) (node (node (lf 15503532199) (lf 9150341751067296202780) (lf 15503532199) (lf 15503532199)) (node (lf 1035945575395639430) (lf 122059750096976) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 130307833233580) (lf 3178845)) (node (node (lf 97318390243469) (lf 9297996781644673400884) (lf 97318390243469) (lf 97318390243469)) (node (lf 122060220711062) (lf 140751448047696) (lf 122060220711062) (lf 122060220711062)) (lf 16980582645) (lf 15033983072))) (node (node (node (lf 147337511018500) (lf 138551552344176) (lf 147337511018500) (lf 147337511018500)) (node (lf 12953526453) (lf 8560136001704948105224) (lf 12953526453) (lf 12953526453)) (lf 6510338129) (lf 1148555359906676926)) (node (node (lf 120958896808076) (lf 13423345728) (lf 120958896808076) (lf 120958896808076)) (node (lf 4362592315) (lf 9445804899425009385484) (lf 4362592315) (lf 4362592315)) (lf 57731273498665) (lf 3309867)) (node (node (lf 89464347826477860678582280) (lf 1008892085954936860) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1925339) (lf 127553684439066) (lf 1925339) (lf 1925339)) (lf 131407344877742) (lf 3178861)) (node (node (lf 7449485359) (lf 9298276011418640646208) (lf 7449485359) (lf 7449485359)) (node (lf 6241869851) (lf 7674638258362913259556) (lf 6241869851) (lf 6241869851)) (lf 140754200461544) (lf 107212853608476)))) (node (node (node (node (lf 1597587) (lf 878307492533633076) (lf 1597587) (lf 1597587)) (node (lf 11216124826914795126824) (lf 1117018059967430756) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 12839492374438441861148) (lf 8560226095687728234544) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 2072701)) (node (node (lf 10671562903) (lf 125354795368476) (lf 10671562903) (lf 10671562903)) (node (lf 137451705688218) (lf 140746884644876) (lf 137451705688218) (lf 137451705688218)) (lf 15772459235) (lf 70926620958785)) (node (node (lf 88255274378863047984037892) (lf 136353804124246) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 96718788228421268288241712) (lf 108862657576996) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 1117020815994978472) (lf 3408193)) (node (node (lf 8560118009301034123400) (lf 109962437984296) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15034097864) (lf 120957285662756) (lf 15034097864) (lf 15034097864)) (lf 70926084153425) (lf 3408249))) (node (node (node (lf 2617319431) (lf 1135014321366990912) (lf 2617319431) (lf 2617319431)) (node (lf 103916265447589) (lf 108860778528776) (lf 103916265447589) (lf 103916265447589)) (node (lf 1135030266232471708) (lf 9445669823322025230406) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 141304224719037)) (node (node (lf 10404369013426501156891) (lf 138549740404776) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 68723839311917) (lf 7305649320498383061004) (lf 68723839311917) (lf 68723839311917)) (lf 134706081112293) (lf 1157563659344150720)) (node (node (lf 6641602578041397330052) (lf 9150395792063801491480) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 21743960068) (lf 114361826410556) (lf 21743960068) (lf 21743960068)) (lf 68727060930661) (lf 3195211)) (node (node (lf 7315234829) (lf 9297996777246626889772) (lf 7315234829) (lf 7315234829)) (node (lf 134155184283858) (lf 129754989428796) (lf 134155184283858) (lf 134155184283858)) (lf 137455329886418) (lf 13087473688))) (node (node (node (lf 1188972293469052934) (lf 1117015865977405536) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 104465954029718) (lf 129751499767816) (lf 104465954029718) (lf 104465954029718)) (node (lf 140202699612375) (lf 8707908152260916215888) (lf 140202699612375) (lf 140202699612375)) (lf 14093889002893577404478)) (node (node (lf 51129237069837) (lf 105564793733166) (lf 51129237069837) (lf 51129237069837)) (node (lf 106115557073053) (lf 8560226075896518934540) (lf 106115557073053) (lf 106115557073053)) (lf 131407277777063) (lf 3277083)) (node (node (lf 15503581351) (lf 7822194192156302082076) (lf 15503581351) (lf 15503581351)) (node (lf 128107132035209) (lf 122060555403356) (lf 128107132035209) (lf 128107132035209)) (lf 1957999) (lf 3293533)) (node (node (lf 130304007577741) (lf 1026919678603984948) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839167513) (lf 130856648556636) (lf 5839167513) (lf 5839167513)) (lf 16980549861) (lf 16644595832))) (node (node (node (lf 10470137988) (lf 85772107743256) (lf 10470137988) (lf 10470137988)) (node (lf 12953526441) (lf 8560226073697495678984) (lf 12953526441) (lf 12953526441)) (lf 8657838173) (lf 70927023841377)) (node (node (lf 14966579355) (lf 126456722931776) (lf 14966579355) (lf 14966579355)) (node (lf 8523341883) (lf 127553684439066) (lf 8523341883) (lf 8523341883)) (lf 66528037642341) (lf 3309873)) (node (node (lf 128104447402149) (lf 1035913683719208988) (lf 128104447402149) (lf 128104447402149)) (node (lf 7449747535) (lf 8191093043734633545754) (lf 7449747535) (lf 7449747535)) (lf 62129856946281) (lf 3309933)) (node (node (lf 131404458762415) (lf 1117009269243183188) (lf 131404458762415) (lf 131404458762415)) (node (lf 14967087323) (lf 7305757420083579682852) (lf 14967087323) (lf 14967087323)) (lf 140754200363192) (lf 878296496611885096))))) (node (node (node (node (node (lf 155655) (lf 107213658914856) (lf 155655) (lf 155655)) (node (lf 1450033) (lf 136352864600176) (lf 1450033) (lf 1450033)) (node (lf 16846151899) (lf 8117504231320823922724) (lf 16846151899) (lf 16846151899)) (lf 8523833403)) (node (node (lf 1294470) (lf 10201464856) (lf 1294470) (lf 1294470)) (node (lf 16711622809) (lf 1146892) (lf 16711622809) (lf 16711622809)) (lf 141302345490641) (lf 70927023743073)) (node (node (lf 303139) (lf 15034024032) (lf 303139) (lf 303139)) (node (lf 12953575583) (lf 1540156) (lf 12953575583) (lf 12953575583)) (lf 128108608659657) (lf 3506485)) (node (node (lf 128104984289445) (lf 7084324435803647606824) (lf 128104984289445) (lf 128104984289445)) (node (lf 62128917192783) (lf 8191246166121964421146) (lf 62128917192783) (lf 62128917192783)) (lf 62129856913489) (lf 3309935))) (node (node (node (lf 2483101701) (lf 1135014320561684532) (lf 2483101701) (lf 2483101701)) (node (lf 106114751783081) (lf 1144052852273938544) (lf 106114751783081) (lf 106114751783081)) (node (lf 123709890977949) (lf 8560289146082511536176) (lf 123709890977949) (lf 123709890977949)) (lf 68726792364093)) (node (node (lf 10671546503) (lf 139648446742556) (lf 10671546503) (lf 10671546503)) (node (lf 68723839311931) (lf 96766418878476) (lf 68723839311931) (lf 68723839311931)) (lf 7315693667) (lf 141304358969569)) (node (node (lf 125905692565667) (lf 138553498501216) (lf 125905692565667) (lf 125905692565667)) (node (lf 141300197728433) (lf 129753378816036) (lf 141300197728433) (lf 141300197728433)) (lf 8255299691) (lf 3195205)) (node (node (lf 1342130966965354530) (lf 1026913081534218280) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14698586323) (lf 140748495257636) (lf 14698586323) (lf 14698586323)) (lf 111225898279995991730552880) (lf 3187075))) (node (node (node (lf 10134560903) (lf 138551888470140) (lf 10134560903) (lf 10134560903)) (node (lf 134152768102564) (lf 7305604282303086018568) (lf 134152768102564) (lf 134152768102564)) (node (lf 69825364451415) (lf 9445723866517553774662) (lf 69825364451415) (lf 69825364451415)) (lf 139104664527037)) (node (node (lf 102814874558611) (lf 105564659515436) (lf 102814874558611) (lf 102814874558611)) (node (lf 68723570745373) (lf 7674638245168773726220) (lf 68723570745373) (lf 68723570745373)) (lf 9003074085041039229092) (lf 3178761)) (node (node (lf 8412526040113757855876) (lf 8265105198911463276568) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1468220762757849094) (lf 130854501072956) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 13429788193594314407980) (lf 3178833)) (node (node (lf 59927477755949) (lf 109962706419756) (lf 59927477755949) (lf 59927477755949)) (node (lf 6376054855) (lf 122059079008326) (lf 6376054855) (lf 6376054855)) (lf 8121131061) (lf 13087653934))) (node (node (node (lf 900803497552822404) (lf 1135032463510175844) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8120639541) (lf 8117306057544056471560) (lf 8120639541) (lf 8120639541)) (node (lf 1008928926708973726) (lf 8707908158857985982556) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 140204578824415)) (node (node (lf 121506572230797) (lf 12080513076) (lf 121506572230797) (lf 121506572230797)) (node (lf 139100905906333) (lf 9445723834631716569100) (lf 139100905906333) (lf 139100905906333)) (lf 1071984270166999206) (lf 3408169)) (node (node (lf 26940786647049) (lf 7084387479601361141788) (lf 26940786647049) (lf 26940786647049)) (node (lf 127557309112456) (lf 140752387571806) (lf 127557309112456) (lf 127557309112456)) (lf 110620845065368920025317422) (lf 3375461)) (node (node (lf 846773498580074636) (lf 8412670166292385923136) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6510256153) (lf 129757942218856) (lf 6510256153) (lf 6510256153)) (lf 16443416757) (lf 954870333587488792)))) (node (node (node (node (lf 1204357) (lf 878300894926897196) (lf 1204357) (lf 1204357)) (node (lf 62125695688745) (lf 1035944470044786772) (lf 62125695688745) (lf 62125695688745)) (node (lf 9224371956933029675162) (lf 9445723847825856102436) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16980598971)) (node (node (lf 10403111059) (lf 98966515908636) (lf 10403111059) (lf 10403111059)) (node (lf 11585104751533025091610) (lf 108861046964236) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 140752589668572) (lf 70926889590881)) (node (node (lf 124255955353763) (lf 17047289982) (lf 124255955353763) (lf 124255955353763)) (node (lf 17114325179) (lf 1818718) (lf 17114325179) (lf 17114325179)) (lf 136904835899593) (lf 3522871)) (node (node (lf 101716705222793) (lf 837761897184313384) (lf 101716705222793) (lf 101716705222793)) (node (lf 1513271053890756686) (lf 8560280126788628873242) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 62129856716849) (lf 3482023))) (node (node (node (lf 303109) (lf 1144021520219095098) (lf 303109) (lf 303109)) (node (lf 105564995961004) (lf 7674476113383164837896) (lf 105564995961004) (lf 105564995961004)) (node (lf 123709890928797) (lf 8560181066288524214332) (lf 123709890928797) (lf 123709890928797)) (lf 141304224768221)) (node (node (lf 10268885128) (lf 105564391079976) (lf 10268885128) (lf 10268885128)) (node (lf 33539064438813) (lf 122055186694156) (lf 33539064438813) (lf 33539064438813)) (lf 7852630117) (lf 141304224751809)) (node (node (lf 125905692598437) (lf 15435956326) (lf 125905692598437) (lf 125905692598437)) (node (lf 1153027620231151800) (lf 114361021104176) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 15906726115) (lf 3342661)) (node (node (lf 3288702989) (lf 1116985074618597416) (lf 3288702989) (lf 3288702989)) (node (lf 14698569875) (lf 122057602613296) (lf 14698569875) (lf 14698569875)) (lf 1666398940121808978) (lf 3416479))) (node (node (node (lf 1368199) (lf 116561319690324) (lf 1368199) (lf 1368199)) (node (lf 1396149973103722518) (lf 96766150443016) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 105785658228184424664121374) (lf 9445795924111591833670) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 9445872513900345000124)) (node (node (lf 837756402579759250) (lf 123156845821996) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115557187741) (lf 7305757406889440149516) (lf 106115557187741) (lf 106115557187741)) (lf 1099008067021611172) (lf 3326217)) (node (node (lf 11342766243) (lf 8264898035527627112476) (lf 11342766243) (lf 11342766243)) (node (lf 1035945575462789314) (lf 127556637229126) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 139104127639725) (lf 3342673)) (node (node (lf 59926403915789) (lf 900825490267832366) (lf 59926403915789) (lf 59926403915789)) (node (lf 122060220809414) (lf 120960238452816) (lf 122060220809414) (lf 122060220809414)) (lf 7852564565) (lf 1638595))) (node (node (node (lf 900812294652502148) (lf 1135033563021803622) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 3825541145) (lf 8560081958509419560968) (lf 3825541145) (lf 3825541145)) (node (lf 1843297) (lf 8707908159957497610334) (lf 1843297) (lf 1843297)) (lf 1153061709118554302)) (node (node (lf 120956816408716) (lf 12483166266) (lf 120956816408716) (lf 120956816408716)) (node (lf 9298023808194401632412) (lf 8707908114877520871436) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1908841) (lf 3195179)) (node (node (lf 89464347826477860678582308) (lf 954873082634993692) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 181426532859982) (lf 90170288537626) (lf 181426532859982) (lf 181426532859982)) (lf 140203773485231) (lf 3408231)) (node (node (lf 1062952877763625100) (lf 963875880890449984) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1549291054145634328) (lf 140753327095916) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 141303956283625) (lf 1116999920173121560)))) (node (node (node (node (lf 1335431) (lf 1135014320024813612) (lf 1335431) (lf 1335431)) (node (lf 62126769446957) (lf 9150593984532266614870) (lf 62126769446957) (lf 62126769446957)) (node (lf 68725718556701) (lf 8117459201921619902512) (lf 68725718556701) (lf 68725718556701)) (lf 16846250171)) (node (node (lf 2080579607) (lf 116558702215196) (lf 2080579607) (lf 2080579607)) (node (lf 137451705696443) (lf 127552744914956) (lf 137451705696443) (lf 137451705696443)) (lf 6913040483) (lf 70926889394241)) (node (node (lf 55528894308389) (lf 14227996756) (lf 55528894308389) (lf 55528894308389)) (node (lf 1581121) (lf 2097280) (lf 1581121) (lf 1581121)) (lf 1117020816129425576) (lf 3309885)) (node (node (lf 8560118009301034123428) (lf 954873083440300072) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15034097864) (lf 103365099356196) (lf 15034097864) (lf 15034097864)) (lf 70926084186193) (lf 3539315))) (node (node (node (lf 90169349832837) (lf 1035935129564659776) (lf 90169349832837) (lf 90169349832837)) (node (lf 11363716799950966136868) (lf 90169080578056) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1008927827197329564) (lf 8781695117560772362300) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 139105067049149)) (node (node (lf 12349284488) (lf 126455112319016) (lf 12349284488) (lf 12349284488)) (node (lf 35738221977629) (lf 140746884644876) (lf 35738221977629) (lf 35738221977629)) (lf 130307766132963) (lf 1157564759124410560)) (node (node (lf 125906229502117) (lf 138555109113976) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 130853695766576) (lf 1630403) (lf 1630403)) (lf 1126030764565946594) (lf 3260743)) (node (node (lf 7315234853) (lf 7084360466799689891884) (lf 7315234853) (lf 7315234853)) (node (lf 761941) (lf 108864268189756) (lf 761941) (lf 761941)) (lf 2056419) (lf 3441023))) (node (node (node (lf 1122313) (lf 117660831318102) (lf 1122313) (lf 1122313)) (node (lf 1564839) (lf 120955406614536) (lf 1564839) (lf 1564839)) (node (lf 140202833862871) (lf 8707854109065387671632) (lf 140202833862871) (lf 140202833862871)) (lf 2089087)) (node (node (lf 981886983952621714) (lf 136350985551916) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 139100906021021) (lf 8191246158425383026700) (lf 139100906021021) (lf 139100906021021)) (lf 131407277777123) (lf 3293453)) (node (node (lf 11745419427) (lf 6641602571436743295004) (lf 11745419427) (lf 11745419427)) (node (lf 128107132035271) (lf 127557308317776) (lf 128107132035271) (lf 128107132035271)) (lf 138554371817644) (lf 3195229)) (node (node (lf 130304007577765) (lf 9298023803242437673012) (lf 130304007577765) (lf 130304007577765)) (node (lf 999917328870719638) (lf 122060555403356) (lf 999917328870719638) (lf 999917328870719638)) (lf 16712114405) (lf 15302418532))) (node (node (node (lf 1206988891270258692) (lf 139651063988336) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 12416622761) (lf 8781496930589865377800) (lf 12416622761) (lf 12416622761)) (lf 8657838175) (lf 2105473)) (node (node (lf 1302559) (lf 116561118134336) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 1261594) (lf 4362592303) (lf 4362592303)) (lf 66528037642343) (lf 3326251)) (node (node (lf 89464347826477860678565896) (lf 9150593952646429409308) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 15705260226) (lf 129752707727386) (lf 15705260226) (lf 15705260226)) (lf 139654017663150) (lf 3195245)) (node (node (lf 11879702695) (lf 963886881912307796) (lf 11879702695) (lf 11879702695)) (node (lf 6376087635) (lf 8117360116132747804708) (lf 6376087635) (lf 6376087635)) (lf 1153058410180968632) (lf 1116999920441557020)))) (node (node (node (node (lf 1597603) (lf 1026927929504596020) (lf 1597603) (lf 1597603)) (node (lf 11216124835161333678124) (lf 1135032458745348196) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 12839492372788973043740) (lf 8707800048277673082928) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70926889607277)) (node (node (lf 10268893319) (lf 126454307012636) (lf 10268893319) (lf 10268893319)) (node (lf 1548349) (lf 84671790792716) (lf 1548349) (lf 1548349)) (lf 15772475619) (lf 70926084087873)) (node (node (lf 88255274414894044026257412) (lf 139652339056726) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11806492703664705601592) (lf 114360215797796) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 1925227) (lf 3440961)) (node (node (lf 8560118009301034107016) (lf 1117002670025932840) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 5839167571) (lf 122056797306916) (lf 5839167571) (lf 5839167571)) (lf 70926084153393) (lf 3424633))) (node (node (node (lf 4764803079) (lf 116561655914580) (lf 4764803079) (lf 4764803079)) (node (lf 134702859460773) (lf 120955406614536) (lf 134702859460773) (lf 134702859460773)) (node (lf 1826911) (lf 8191345269503022563398) (lf 1826911) (lf 1826911)) (lf 141304224653533)) (node (node (lf 10404369013426366930962) (lf 139649252048936) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 68723839311901) (lf 8117306059743079727116) (lf 68723839311901) (lf 68723839311901)) (lf 130307766132901) (lf 3252619)) (node (node (lf 8412526040113757855906) (lf 954873082366558232) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 21744091140) (lf 120958896275516) (lf 21744091140) (lf 21744091140)) (lf 62129722662957) (lf 3244363)) (node (node (lf 33538393350181) (lf 8412580083304722071596) (lf 33538393350181) (lf 33538393350181)) (node (lf 16376307922) (lf 130854501072956) (lf 16376307922) (lf 16376307922)) (lf 2007157) (lf 13087506460))) (node (node (node (lf 1188972293469052932) (lf 1135030264486920288) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1515577) (lf 130851011411976) (lf 1515577) (lf 1515577)) (node (lf 122610245099679) (lf 8781695128555888640080) (lf 122610245099679) (lf 122610245099679)) (lf 14093889002893577273406)) (node (node (lf 51131384569883) (lf 11677859886) (lf 51131384569883) (lf 51131384569883)) (node (lf 139101174472861) (lf 8191345237617185357836) (lf 139101174472861) (lf 139101174472861)) (lf 128108608413863) (lf 3490077)) (node (node (lf 15503515783) (lf 8264916049926136627228) (lf 15503515783) (lf 15503515783)) (node (lf 127557309112518) (lf 127558113624156) (lf 127557309112518) (lf 127557309112518)) (lf 69826572574823) (lf 3162463)) (node (node (lf 103915460010125) (lf 9298023806540972556346) (lf 103915460010125) (lf 103915460010125)) (node (lf 8120967255) (lf 140752253354076) (lf 8120967255) (lf 8120967255)) (lf 16980549845) (lf 16913031292))) (node (node (node (lf 11543879812) (lf 94568200896536) (lf 11543879812) (lf 11543879812)) (node (lf 12953526425) (lf 8191345235418162102280) (lf 12953526425) (lf 12953526425)) (lf 70925010313297) (lf 70927023841345)) (node (node (lf 14966579351) (lf 12885819456) (lf 14966579351) (lf 14966579351)) (node (lf 8523341871) (lf 130852219371546) (lf 8523341871) (lf 8523341871)) (lf 62129454227497) (lf 3375413)) (node (node (lf 97318121824393) (lf 9150620974244193681436) (lf 97318121824393) (lf 97318121824393)) (node (lf 6375989319) (lf 7305703371390492999706) (lf 6375989319) (lf 6375989319)) (lf 70926084202605) (lf 3211631)) (node (node (lf 16040468655) (lf 1144030867007455316) (lf 16040468655) (lf 16040468655)) (node (lf 14832853203) (lf 8117414159328276348964) (lf 14832853203) (lf 14832853203)) (lf 2056315) (lf 878300894658461736))))) (node (node (node (node (node (lf 286727) (lf 1116999921246863400) (lf 286727) (lf 286727)) (node (lf 26941189365801) (lf 8265105231896812109908) (lf 26941189365801) (lf 26941189365801)) (node (lf 14967070875) (lf 8191345250811324891172) (lf 14967070875) (lf 14967070875)) (lf 17114833147)) (node (node (lf 1425542) (lf 136349643374616) (lf 1425542) (lf 1425542)) (node (lf 9150449853405299277976) (lf 90169349013516) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 141302345474257) (lf 70927023743041)) (node (node (lf 319523) (lf 1638512) (lf 319523) (lf 319523)) (node (lf 17114341567) (lf 1622086) (lf 17114341567) (lf 17114341567)) (lf 128108608659625) (lf 3522869)) (node (node (lf 101716168319113) (lf 900815594260381736) (lf 101716168319113) (lf 101716168319113)) (node (lf 1513271053890756686) (lf 8560181047596826542106) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 62129856913457) (lf 3342703))) (node (node (node (lf 73733) (lf 1144021519816441908) (lf 73733) (lf 73733)) (node (lf 106114751766697) (lf 76974940848136) (lf 106114751766697) (lf 106114751766697)) (node (lf 139103053766869) (lf 8707863098672456384560) (lf 139103053766869) (lf 139103053766869)) (lf 114852675792889672658419772)) (node (node (lf 14429708439) (lf 94569274638376) (lf 14429708439) (lf 14429708439)) (node (lf 33539064504365) (lf 103363488743436) (lf 33539064504365) (lf 33539064504365)) (lf 6778806309) (lf 141304358969537)) (node (node (lf 125906229436579) (lf 139653010145376) (lf 125906229436579) (lf 125906229436579)) (node (lf 141300197695665) (lf 130852890460196) (lf 141300197695665) (lf 141300197695665)) (lf 909419) (lf 3227973)) (node (node (lf 1417261) (lf 9150611973642008690728) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 108863462883376) (lf 14295916691) (lf 14295916691)) (lf 111225898279994892218925104) (lf 3219847))) (node (node (node (lf 11208302727) (lf 139651400097918) (lf 11208302727) (lf 11208302727)) (node (lf 134153036538020) (lf 7674539163777948139528) (lf 134153036538020) (lf 134153036538020)) (node (lf 69825364418591) (lf 8707863110767084290118) (lf 69825364418591) (lf 69825364418591)) (lf 139104664395965)) (node (node (lf 120407060603027) (lf 13423181868) (lf 120407060603027) (lf 120407060603027)) (node (lf 95509714830349899919622172) (lf 8117360102938608271372) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 1062977070778040484) (lf 3211529)) (node (node (lf 3154452519) (lf 9150548914451132366872) (lf 3154452519) (lf 3154452519)) (node (lf 1468229558850871302) (lf 140750105870396) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 13429788191944845590572) (lf 3211601)) (node (node (lf 59926672416781) (lf 1117002670294368300) (lf 59926672416781) (lf 59926672416781)) (node (lf 122609976631495) (lf 129755660517446) (lf 122609976631495) (lf 122609976631495)) (lf 8389566565) (lf 13087703092))) (node (node (node (lf 900812293645844612) (lf 1144039662764933220) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4362543145) (lf 7305703361494888349704) (lf 4362543145) (lf 4362543145)) (node (lf 1144037465621479582) (lf 8781695135152958406748) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 140204578824383)) (node (node (lf 121508719730843) (lf 138550545711156) (lf 121508719730843) (lf 121508719730843)) (node (lf 7084401006900703232156) (lf 8560289126291302236172) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1044962122311188646) (lf 3424553)) (node (node (lf 57727649128485) (lf 8264979100320919928860) (lf 57727649128485) (lf 57727649128485)) (node (lf 745551) (lf 129757942218856) (lf 745551) (lf 745551)) (lf 110621361578709332567638062) (lf 3391845)) (node (node (lf 1062952877965025444) (lf 954868681635692608) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 8120868889) (lf 130857453863016) (lf 8120868889) (lf 8120868889)) (lf 9298276040562678857908) (lf 1008913529116033048)))) (node (node (node (node (lf 1335429) (lf 878304193461829676) (lf 1335429) (lf 1335429)) (node (lf 62126769446959) (lf 1135023662652325972) (lf 62126769446959) (lf 62126769446959)) (node (lf 1810525) (lf 8707863092075386617892) (lf 1810525) (lf 1810525)) (lf 17114816747)) (node (node (lf 14161207443) (lf 102265050841116) (lf 14161207443) (lf 14161207443)) (node (lf 138001528627387) (lf 114358605185036) (lf 138001528627387) (lf 138001528627387)) (lf 1153045214564942032) (lf 70926889590849)) (node (node (lf 1351717) (lf 117661971955796) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 1900648) (lf 12819226783) (lf 12819226783)) (lf 136904835899561) (lf 3359035)) (node (node (lf 128105521225897) (lf 900825489865179176) (lf 128105521225897) (lf 128105521225897)) (node (lf 1513271053890756686) (lf 8781641055673546145818) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 70926084186217) (lf 3359091))) (node (node (node (lf 9463472261) (lf 109964250579008) (lf 9463472261) (lf 9463472261)) (node (lf 105564995961000) (lf 8117197971152999383048) (lf 105564995961000) (lf 105564995961000)) (node (lf 139103322218653) (lf 8707755018878469062716) (lf 139103322218653) (lf 139103322218653)) (lf 141304224768189)) (node (node (lf 12349284502) (lf 13423149096) (lf 12349284502) (lf 12349284502)) (node (lf 68723570860077) (lf 127552744914956) (lf 68723570860077) (lf 68723570860077)) (lf 7315693605) (lf 141304224555201)) (node (node (lf 125906229469349) (lf 16643981424) (lf 125906229469349) (lf 125906229469349)) (node (lf 1153027620231151792) (lf 120958090969136) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 16846266603) (lf 3162439)) (node (node (lf 7315267629) (lf 1134999473396514856) (lf 7315267629) (lf 7315267629)) (node (lf 8043744303020015894674) (lf 127555160834096) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2056437) (lf 3539325))) (node (node (node (lf 1630343) (lf 1117009268907638868) (lf 1630343) (lf 1630343)) (node (lf 1564857) (lf 103363220307976) (lf 1564857) (lf 1564857)) (node (lf 105785658228184424395685918) (lf 9445804931310846591046) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 9445872513899808129212)) (node (node (lf 981871590655615122) (lf 125355869110316) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103916399665325) (lf 8117414146134136815628) (lf 103916399665325) (lf 103916399665325)) (lf 1892455) (lf 3178765)) (node (node (lf 11745435815) (lf 8486258964412544385052) (lf 11745435815) (lf 11745435815)) (node (lf 963880284776317062) (lf 130855172161606) (lf 963880284776317062) (lf 963880284776317062)) (lf 139104127590573) (lf 3162451)) (node (node (lf 59927477723149) (lf 109962840637486) (lf 59927477723149) (lf 59927477723149)) (node (lf 122060220809366) (lf 127557308317776) (lf 122060220809366) (lf 122060220809366)) (lf 7852564533) (lf 14228676692))) (node (node (node (lf 1155085) (lf 1144040762276560998) (lf 1155085) (lf 1155085)) (node (lf 8120639529) (lf 7305757404690416893960) (lf 8120639529) (lf 8120639529)) (lf 6510338141) (lf 1153061709118423230)) (node (node (lf 120958896808090) (lf 136351925076026) (lf 120958896808090) (lf 120958896808090)) (node (lf 9298010295745849426076) (lf 8781695091172493295628) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 62129454243941) (lf 3244331)) (node (node (lf 89464347790445215167578120) (lf 8265096193911231774748) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1794243) (lf 114359544709146) (lf 1794243) (lf 1794243)) (lf 140203773452463) (lf 3424615)) (node (node (lf 8707709976289488437388) (lf 1116998268758130752) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1794139) (lf 140753461313646) (lf 1794139) (lf 1794139)) (lf 136905641238713) (lf 878296495806578716)))) (node (node (node (node (lf 1597575) (lf 107214061568046) (lf 1597575) (lf 1597575)) (node (lf 62126769446953) (lf 1035953266137808996) (lf 62126769446953) (lf 62126769446953)) (node (lf 12839492374438441861204) (lf 8560181059691454447664) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 16846119099)) (node (node (lf 5838725143) (lf 117658213859356) (lf 5838725143) (lf 5838725143)) (node (lf 1126004373065261210) (lf 129751768203276) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 7181492323) (lf 70926621089889)) (node (node (lf 55528894341157) (lf 136353669906516) (lf 55528894341157) (lf 55528894341157)) (node (lf 70922862567473) (lf 96768029491236) (lf 70922862567473) (lf 70922862567473)) (lf 1049465172316979368) (lf 3350935)) (node (node (lf 8560081976655523119240) (lf 1008916278968844328) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1712328) (lf 108862657576996) (lf 1712328) (lf 1712328)) (lf 70926084186161) (lf 3252619))) (node (node (node (lf 1105927) (lf 107215269527616) (lf 1105927) (lf 1105927)) (node (lf 1387172460931514421) (lf 96766150443016) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 1135030266232520860) (lf 8707800060372300988486) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 141304224719085)) (node (node (lf 1269787) (lf 11275206696) (lf 1269787) (lf 1269787)) (node (lf 68723839311925) (lf 6493992581253686394892) (lf 68723839311925) (lf 68723839311925)) (lf 128108474425509) (lf 1157564759124213952)) (node (node (lf 125905692565637) (lf 139654620758136) (lf 125905692565637) (lf 125905692565637)) (node (lf 1728707) (lf 140749300564016) (lf 1728707) (lf 1728707)) (lf 1941613) (lf 3342663)) (node (node (lf 4094009357) (lf 9297969755648862617644) (lf 4094009357) (lf 4094009357)) (node (lf 134155184283858) (lf 120958896275516) (lf 134155184283858) (lf 134155184283858)) (lf 2056403) (lf 3473791))) (node (node (node (lf 1188963496369373188) (lf 1026943873429831776) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1564823) (lf 122054918258696) (lf 1564823) (lf 1564823)) (node (lf 123710025162911) (lf 9445723872015111913552) (lf 123710025162911) (lf 123710025162911)) (lf 70927023726687)) (node (node (lf 1286173) (lf 138550008840236) (lf 1286173) (lf 1286173)) (node (lf 106115557138605) (lf 8707754992490189996044) (lf 106115557138605) (lf 106115557138605)) (lf 128108608643271) (lf 3326221)) (node (node (lf 15503515811) (lf 6862963500321660567580) (lf 15503515811) (lf 15503515811)) (node (lf 114912455614601) (lf 130855843250256) (lf 114912455614601) (lf 114912455614601)) (lf 1135037413930598572) (lf 3244381)) (node (node (lf 103915728511117) (lf 954873084245606452) (lf 103915728511117) (lf 103915728511117)) (node (lf 6510272597) (lf 127558113624156) (lf 6510272597) (lf 6510272597)) (lf 16712114389) (lf 15436636262))) (node (node (node (lf 95118293049477) (lf 1135043458626453624) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416622745) (lf 8191246156226359771144) (lf 12416622745) (lf 12416622745)) (lf 70925010329681) (lf 70927023841401)) (node (node (lf 10671579287) (lf 117660629778496) (lf 10671579287) (lf 10671579287)) (node (lf 4362592287) (lf 90170288537626) (lf 4362592287) (lf 4362592287)) (lf 62129454243881) (lf 3178801)) (node (node (lf 97318121824421) (lf 9298167905236374257692) (lf 97318121824421) (lf 97318121824421)) (node (lf 5436465223) (lf 130852219371546) (lf 5436465223) (lf 5436465223)) (lf 139654017630382) (lf 3244397)) (node (node (lf 131403519221927) (lf 1008922878186094676) (lf 131403519221927) (lf 131403519221927)) (node (lf 8255168603) (lf 8191147092427720228900) (lf 8255168603) (lf 8255168603)) (lf 140754200461496) (lf 1135014318951071772)))) (node (node (node (node (lf 873787397950718084) (lf 1035935128759353396) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11216124835161333661736) (lf 1117019159479058534) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 12839492374438441811996) (lf 8781587024572645507120) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 70926889492573)) (node (node (lf 14429659287) (lf 10469900316) (lf 14429659287) (lf 14429659287)) (node (lf 35738222026805) (lf 8191048000041778364428) (lf 35738222026805) (lf 35738222026805)) (lf 15504007331) (lf 141304359002361)) (node (node (lf 95119098552483) (lf 125359358771296) (lf 95119098552483) (lf 95119098552483)) (node (lf 11806492703664705568816) (lf 120957285662756) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 7449976939) (lf 3522881)) (node (node (lf 1342104577880981538) (lf 1135017068535447592) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 6107603027) (lf 127554355527716) (lf 6107603027) (lf 6107603027)) (lf 62129454063665) (lf 3449251))) (node (node (node (lf 4764917767) (lf 117661167542358) (lf 4764917767) (lf 4764917767)) (node (lf 103366442524836) (lf 122054918258696) (lf 103366442524836) (lf 103366442524836)) (node (lf 53332690034775) (lf 8560280150977884684358) (lf 53332690034775) (lf 53332690034775)) (lf 141304224653501)) (node (node (lf 87421711769747) (lf 95669054717996) (lf 87421711769747) (lf 87421711769747)) (node (lf 33538661785629) (lf 8191093036038052151308) (lf 33538661785629) (lf 33538661785629)) (lf 134705812644005) (lf 3318163)) (node (node (lf 8412490009117514285188) (lf 7896161310237346398232) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 178127595274244) (lf 122058407919676) (lf 178127595274244) (lf 178127595274244)) (lf 68727060930605) (lf 3260747)) (node (node (lf 26941055082509) (lf 9298023798844391161900) (lf 26941055082509) (lf 26941055082509)) (node (lf 134155184283858) (lf 140750105870396) (lf 134155184283858) (lf 134155184283858)) (lf 8389599349) (lf 13087522846))) (node (node (node (lf 110512261111941) (lf 1035953271707844708) (lf 110512261111941) (lf 110512261111941)) (node (lf 4362543157) (lf 140746616209416) (lf 4362543157) (lf 4362543157)) (node (lf 140202699612319) (lf 8560289170271767347292) (lf 140202699612319) (lf 140202699612319)) (lf 141304358985967)) (node (node (lf 51131384569869) (lf 102266661453876) (lf 51131384569869) (lf 51131384569869)) (node (lf 103915996946589) (lf 8560280119092047478796) (lf 103915996946589) (lf 103915996946589)) (lf 131407143526599) (lf 3227941)) (node (node (lf 8486285992611741450374) (lf 6862999529118679597084) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114362699792520) (lf 129757136912476) (lf 114362699792520) (lf 114362699792520)) (lf 62129856897071) (lf 3277151)) (node (node (lf 130304812884133) (lf 1026922977138868282) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510272537) (lf 127558247841886) (lf 6510272537) (lf 6510272537)) (lf 16980549813) (lf 17047249022))) (node (node (node (lf 11544002701) (lf 116558433779736) (lf 11544002701) (lf 11544002701)) (node (lf 16711688377) (lf 8560280116893024223240) (lf 16711688377) (lf 16711688377)) (lf 8657838161) (lf 70927023808625)) (node (node (lf 14966841503) (lf 136352327729216) (lf 14966841503) (lf 14966841503)) (node (lf 8523341855) (lf 140747824168986) (lf 8523341855) (lf 8523341855)) (lf 66527500738601) (lf 3391797)) (node (node (lf 128104984289447) (lf 1116978477548830748) (lf 128104984289447) (lf 128104984289447)) (node (lf 7449731143) (lf 8560081968405024210970) (lf 7449731143) (lf 7449731143)) (lf 62129856946257) (lf 3244399)) (node (node (lf 16040452263) (lf 123158725001312) (lf 16040452263) (lf 16040452263)) (node (lf 16846135515) (lf 8707709969688055742500) (lf 16846135515) (lf 16846135515)) (lf 8523849851) (lf 878307491728326696))))))
set_option maxRecDepth 524288 in
private def p22972 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x364e0968196977f35645dd8d93073211b41b48367177d364e0d381c119ae2c626b0c33706e9354e3118aa7040a06b46b04bbf976e354c5df861f176d361e3ac87830e5135de1fd84349abf033c6adc0130109347601580750dae1c5c68e4cc58c2219ba5bbc6250a892dc6011816b00e6331410f46eb9aee1baa54ec24f04051de625181408c47188c583837d1619188e6bf8b0706fe081431180d7153a12043bc8d5d01ae27c420380fb019e03440098091011a022c1e8820108d6199414a4a9d840a35d43bc80d7153a35744f84a9d880e03ec06884671ade357a4f8c9f101be037454e49f1955603645b8477981ae1de44f880fb1ab527c65ed80dd16ed1de65ed80df1565188e3cf8d7f1b2e35643278205065e188c5f68bd9062e361a311cd590c9e081419781c50ef22fb45ec83170c4627c23bcc46d06d20d9c6c985450ef21e0c3ac841b17ba0c5c4f84d97873235fa6cac90311f21a0447f4d938c4218945ee4d91800606823cfcd751afd1dbe3cf876e9b1f0e8c2dd4d8d81de01ea6c5c4db0be2096a6a9cd530a89362612d85f10d691e463c885ac8e230a2c1b387109b0f188c4804d858116004c06a4d83802a04fa6c0c091011a0f42388c2c701761b643884d7f960e35f61bb8b0896a70df41bb8b529a9300ac2548cb49a7f026c69f46c98056352403940b184fa0ca412b80b080bb1e5c364805b80ba000402d4d7b84ae0ca26bcc0a707a135de3d287229aeb12041cc4d73829e080a6b8c043005e019a6a8c3750a6614c42dd46f19aa20a2c37886db017535be33484669adb19842ba4d6b8c1a0a526b4c3390b75359e017807a9acb09f41944d5186d235426b1ccbf0ee535860f588d29abf184c14a4d5d80f601fc01981e69ab70214005807a9ab312141cc4d578086021a389c779058e1e0c3894d558e2e1b5a37cc6f904391bde37587a50ded1d563d387549aa71de4658841a9aa30a2c0d14d4f87f6198424184669a9b11fc1c84d4b808602126a4c6d70e2e1d341c84d47804601ca6a2c391043e1bec3a54d4386d231626a0c4d90ae5318e01180588db71e0c36d462f8c5e18ec2dd4c5980e6320c2a24c5188f22f5237dc7610df511ee23d8c5118af11cc23c8c6298a311ec62b846f18b111ee23a847f08f6314269fc06700ca0a040574d3d829231ba3bdc7610ef502ce14080b29a770dcc2324d3981460f3a69bc283033534d613b82428e871d0c1b64d33871234c619d8d2f8e4a1d1a696c02b1a5701cc1c48d298dae1c5c3a64d2786160a4a195c30706553496369805919ff1e5c36447b199fe1ec23bac7a70ee9348e1428c949a43026c05747b38f661ec268fc257066134763968d1b876a0cea392c7a70e4934660158d1300e1345e28989489a2b01cc689c33b0dae1c5c396471f8e3e1c843d747018f3e1c02387c7b30e1d34460a984e69a1f12d42dd4d0d99ea08da685c28319dd342628785f49a0f0c141984d05862215ca383c0df16811b0636087069a07181c33542d985b209cc680c5df048533fe3d987988dd31e343744cfd8e3a1e763cf879c99f7176c3264cf98dd21e343d04cf784e6090a67ac6ff0f352be657c80db167933ce360871e8f1f176413c85f48d871b0c3c785ac99e3126427346ff8f5a1bfa384c6c30e120932373c79f0dcd1dae3d9876a99df174c2fa478b8f1a1e2a676c5e304890c6638c831899d7036c5854ce98c2616ea673c1b3036a2b2a672cbf903762ada671c76b0f661b8a670c6070cd9337e04c80b082bf04240af4a2387460ef2329c401019d193e32985af0c9d13363068298898f17544a1433382ae127c27240b5898e16c426640ad816a094c056432f8666093c1974a2193de288433e8a2299bb1aa466dc3070cdd1dc6193832104b51afe35f877099b3078466bc03300f933566598cb70eef1ddc393c7970e4d334e13d819b04aa0caa668c27f0bf50d4619a835092930a0c2fd43c18952163c50d43b9877216cc1e049478b5e16dc1db419d83a601f20cbc19704a206724a1c2830bf125064a08943128e0f5c4a44ccf850a17ea4a2c2850bf1250649f894507b2250249fc3dd07c624fa666c15b199712642724cc98baa17ca663c0a708c20c4c1e785b70cdd331636887a70df1330e042808700ce0194053830f050231f2660c593196532fe3d286ea997b1b3c391833b076232ee03a8cb981ae10e265bc4a9004e0cf265ac0730d7b1b4c35e8727067932ce254854299631e0c3ac4caf895e0cf2656c4af005a0cf2655c02502d20162654c6bf0de5329e2958374823b00b419e811d194b1cac370c7610dc1328e20185ba9943190c2dd4c9f8a56154a376c7a70dd932762038374990300a46408072993700b40b28c99807a016264bc52703e6068264ac5d30bed324e0c88066992309f41984c8f8f5a1e42397c7a50e5d32362c08542991714842a14c89849a1bf43d98708990f060c0334c858dd61e943674c7f8626181c63f46d98f4a1b62641c77b0ec21b52640c11b0da61b7e3cb86de98ff1164350866e98fb054c12d4297861a184c14b4c7b824204c400f4c7984fa02ba50fc56f135b056c27549ab935a287c27e89aa935b13bc27989ac98ef054c2724c7589de1254259417f831e05fc12d4c7380a20d4a638c25f053e0c6a637c49509a504ae08f812b003d24ee12f82691275) (q (ReplayFast.packedGroup 6 0x1d1272dc745070d3966366874c9c97392c1a34e5783662c62728c169036632026f0c63d0865046e082811a8c470ddc0118e511bc2188a72ac7330e91188e01e86c70e620d1c27b86229ca71dec3a5838a9ca3008c727c7911c9b34a40394e4b89e632626a8c3351aa1392625485930a85391e0138d1a9c8b14ac2ba4e398bc638e2626cc4d0e81390e19e872b0e5a1b84366811b000e0162720c59319a938fe1e2844a994b329408d4cc1835e33026eac37f1ba938f63c28e3b81fa021239ec7330e7938e609a82409c6f352c1878d569c6b03fc6a54e338a4206bc0d04e318a4206826fac0d31bea033a717c0490f270d443c9834e9c5b039403d4e2b84ca17aa714c2590405382e70586528ea71d3c3a94e27886e10d42ee86090b75389607d8d4a9c471d9c3134e2183b601f269fcd3f00c9387e2578c8c9c3b147c1f787389c37029c1e94c8d8a3e3232660c521198138661c087389c2f07e40454785810a1e140434e158d7a01d2709c309052938460ff820104b530e60218c389c1f03f407f825a8f0b0c3c3c24c878062010c6434e0d87560f42705c0f91c130dd406986150529381e1e383ae824f049c00f4e05849e0402701c52703413806025804d04b5311e1bf8c468de303e4378472182921c8469e4dff802a05026fec335194d37ee029825a9bf30c2c14a4df78a5632726fac30b1ad537ce0b48c989be306ec6a44def8d7a01c26f6c1db00fd37ae0df80729bd318f464a4dcf8bb2373a6d2c0311b49379e1e2837f09a20d0a6f2c02b037e378e2558cb49bc31b440394ddf8a5e377629685ba9bb71ccc3ab4dd9878a0d12650c375086e14bc6504dd78d9616ec2978374896f14ac25e84b69bab149c39d4dd38b720f3a6d8c37f1b6137460b080589a8314ac6a04dcf84f217da6e6c019027d372e13c8242896f12dc6e24bbf9a8e2efc6314dc9881216ea6e3c76d0eba12ca6e2c5511ac3190c31886cb1ac216ea6e1c3091ad5338e29581d50aa51dfe07a8ce28efb15943be877f0dda1ccc64b8007068d370631b85ba9b7f18f42a84dbd997e36ee3678074861b0c3430986729a1f12ec687473f89661da439f4db98d3e1932642cc85034136de1d183ce9b230fc46c84db5868a36d419d4db1895636c26dac72f0e4536ce255833c9b630cf426887230e5e0d1a6d7c4bd0aa536b6225875f0e6936ae39786c49b53009c3938d1a9b4f00cc0e980789b4b062c0314da3874e024a6d0cca90341367e33084629b3b096c052c0a1014a007a6cdc105034136662dc84ca9b2311bc20c4d818a421cea6bfcb89067935f625785428e871d0c0d047598eb2018a3a1c6f50e8535760e98d53830a08c269cc6730d6912de08584b69a1313f402c4ce383e2022a661c02b1a35323e084801e98e70fcc05d4c7189c2057a626c7610ac9311e2688346987300c40c18062986f008c0384c2f83fa021a49fc02b06751eb60bf822e8f57071c6a344b7896e135425047a7809e022a3d2c613061a0a523cbc4d906a105f60be818d04b51e5602780848f27010c661479186ee0e2a3c6c1a919cd1d8e1f4893e8e2f0bcc63846f58e2e1bd239dc7a70e751b763b186dc8ed31e343b447838f5a1e423b3c7ad0f551d763d687668ea31e0c3a847338f2e1cca1d0c7a507411ce63d287388e9f1e943ae45ad8f2a16b239fc7930b590e863a783a086db1cfc1b6473d8e7a0db239dc73b06d91d063a0836c8e731ce41b64bd1875634e25e6c2831a110d4e19a8352869b0cd41a64bc1866a31ca49dc26b12750ebe19b83ae869f0cd41a744a186721282263c50f098d1e063c0875f8f061d7a5c4c7250d8d1b2e1ff86ca96df0f141b683450e761e9c398478583ea096a3b0c7610f092d5e32b856696a707f42b94a53805607342578cb48eb301143ac479f899e145a3acc04704b51c86671816c8a870cf43bb85428daf0f6c02b46cd8e2e1b32036c6d70e2e1d341c5406b80d6002c036470b890e0e62311c03d18c50b1e16386231675093612685ad191e1c2a311c62306ee166461741458312096a09ec145001e04f238ac04d03fe021a378c0f704b51b2e1fe85ba870b00ac65a42c7858e2d4c163862316920ddc1bc8599188d0b1e31182c7186e0ddc61c42c7870a1c8416380d71abe3132163c6230e4206ac1c282c701ea03ec5e883670d962dbc10786f0858f1c5431187590cc21c841c2879f08da352c0d58bc117a20b1a3cfc0850016198423384071b191c560d58385040a1c523acc7210c462d5c3cf47218c460ddc2cc8bc68e2b07ac388c0f311151c360088374870b35f41c246f3849a1c8438643859782120c31183770b320e143cf8d4f01fe03ec1498b89051623aa365c71116dd0b1e365837706ce2f3420d875b0ec21c54163828905162dbc20380d51b0211aa365c37706d20d9c10b820f179a294c20d803d0eb61d643b087830de61b2c6c8805897a32f443128bcc989b2f3406e8b6e9897146c28c849909d530ee2f686ba98732f442cb8bd2986f30e461b85a1189930e62cb859918752d5e1bf8b568f3f1e7c61b837b18951e7e2c085991871188e3118b071aa61e7c06b86231afe08146ae80d71abe35d457c4d5f880e03ec6af4af995f22a9a3cfc623160e0df43cf8b3e9b2f05ac02d4d5386fa2cfa5dfc6c70da31e9c368479f9afe354c311879f177d) (ReplayFast.packedGroup 6 0x15c2778c5911de1015e01e80569dcf0ddc7734e1f8382387a7bfc40101ce10e27bec1e300f93dee29585729ef3352c7528d569eef16c42ea84eb0a2d3dd614285f69ee7079464f4f7189a224b23c9c02f0f251b7e36f86ee9edf1b5c1a24f6d876a36427b5c42306e93da60bf82309ca336a436947a986f211c41c44629820a12ac72843f587ea1b0c3d486289ecf071c6a44f6586ea35a619b8d689c170394200807b001a00447054f63804e34ca7b0c3670711246644183e112313d7e2eb85f29ebb0dec2bf838a9eb70fc41be87389eb315cc2bb83130a6611643374f57807a3762652cca506793d560218c2e85a70b4c6e14cf59e9a33d43d74c8f866a014c6474dd986fa376204fc09f015d15b62b683749ea718043144af98b8e180429d862693e327c457c4c6f8296157c6374f5184de17aa732c2670a02171434c8e649e9f16fc28085ea863b09ac2df82a50c020c7438f86269e9b171411a4f4b8bbe09027a4c6ad04fe32527a3c1b515613d162e985f29e870c443384f418cfa17fc32e4f3f86120a6a79ec3090ae93cee3d9865a817b32fc36c81a3033e0dac00480bc867f128c1d8833e944717945114f3984ea178c09782449e6f128c5f8479786aa1e5a798c5d91e613cd6182832c9e67167c1c54f3184f217e2797c2790bb2090208cc10502313cb631f85549e571ecc3714f298c921552793c335066e3af2792c7d3003d0cae13f86a706553c8e68b8ccf00c53c8616d832e8eab1d5420d4e3f87e238fa78fc21b04ce0872040c0e901013c760828c969bd700a46f54f1b89ba057a78cc0730da21d1c75c4f178c8e16ea788c3fb1e21118e20184629e2b013c00f4f138476062409d4f118902119a040c03301013c3e01981dd00f902060ee80809d13149c7444e59807a39643c84f0d84ee08fa2b4c10d003d158e027874b0ad21d841b585629e1701240334f0986e2007a783c1fd1d09360e0058d829be700946f94f0586fe3b9a3c3c5650dea1e1a781c35700920d4272cce5900b136ae005807c993300f464c8dab188d3c0665481a49dff03946b34efd84ea08fa77dc4c1097216ea2b4c74b0e8a1d843a7844d089203d41e1808b06a607c426785689df3013c26f83509c97009c3a387450e921c943978cff1c960cf277bc59f072139062908e409deb147c292873e9de714ac73e8cc506e93bc65048dee9ddf12f40f08c9e8e8304fc09e810b0db708f42dd436d8a4206e4145836d0e821b6c65480bd00123a5a776c1e300fd3bae0218d3e9b5b00f41e28dad06893ba6013833a9a7f34fc6a54e6f9cde31ba773c03d068d3b960b280589dc7071c0394ee18da23b7e0d68072872b12041ca4d43838e350a6c3c33b1b0e105a76ec3a31db7029c1e74ed98b620efa76bc4bd0ab11e4e02483570f253b5604883ae9da712141c94ed1805e01f2767c63f0ab13b361918ecb830208c26f0c3fb09063782764c79508ae24126fdc0fb0f2901460288dfa9d8f026c232438f88fe0e3a762c3050202094c1964ec3866a0dd2760c04f069d3afe13e832c9d7b027c1e8475d8eba1e6a75dc8a1112a0f6444b4dff801637fa75cc37b1d6f16341c54df981a637e406749df803205024e3c2a111c1017602e86d292b31164189867092af03a40404955879e1d8a156c2b9057e0ab44e842a992ae0a8c4aa829f12b10a8e4ab82a3055226d24ccc9df133a13d44cc49c383aa39fa4dcc9c5138613ec4e349b386f211cc1c4495792ae26cc15a89b89d6b304c5654c3b8c7230ea4ddceb5137e26dc14f89ba9d6b3ad44dc82ab13693ad615282b7136535fe0138d7f00ad3ace04e8099003d015e01380569c5700ac0394def89520cf268ac4b50d952fc60158dee839f179412241cd839e07345f84c139a2a304c0e48bf89a2b070c0df8bfe958306f45614a1d8142007a50acac1095e2bb2505c47306f20e3a504cd2f0715281e1b985508f5f171471546c18d821eba501c79d0f1125ee27c897a8e1f1c3c3d449df8a0213dc50149db805634524a0ca1d13be0aac4ed476392821d8c50383df07b6282a503ca0907ca28523b1c3e70ec60f845034eb18a0a33c2757c51f06f61ce2756c0f50786113a72ece5d07193aae0e385810a893aa61f883790e753a9e36986d10e4e1d1c19d8389076211b421d4ea5861e080a751ccb1083d3a860178e209d3f03a40eb807e9d3b1d3c3914e9b9aaa1e1a20ecd8708393a661da84198676361c20c4d299a520e3274bc52103493a5601e83449a6711e41da8d329d2700ac0384e91829213cc0b849438a26250a747c15b09c93376303845519b93a3620380d09d17007c0aa825a8c131824305837485fb0bf432d4e8983e6068a743c35900921e5a742c04f010d3a0e2ff865a9a6b0b8c69a4e818b321e4273fc52b0aa932be303866e8e431b4c3688727195e1c8419e4e7d87f60dd273dc37b0b0a0e2a73cc03d188e161473bce550f2139d618986729ce711f42c483869ce30ebc6ee419d8066067269dcd3b08c60c4c3364e6f820e052c0d04721807a1b1c398805700b20d1c13687209cdb14ac2a84e6b8dd21c0a372c16d0dca12ca734c3730aa5399e63a86e58eba1b92732c5eb19fa0c6a731c40101a537762ac85530c123772730c5b90a69397e3688e5f0e8e0e2272fc03d0d9e1b4c3978cff00ae0f7c1a24e5d8e72))) (q (ReplayFast.packedGroup 6 0x151e19e87770a8d3a8e3978f569d030c5c5e94e338a0a0d4a54ec4d50ae1041e28f837f0e7102060838a8501022c0a442cea30e5112fe30a8298858f0d3c1a984d906c902060408a9d162102065888a33058e3a042cc83911fd216641c58fcd0b320e44442872b0ef60204720859907160de40198f1f1c660e2c1bc8d4d161e2c3425f8b14910b166477480ad07ca2212740ca330e8e3a0439290319c8e2c2a740ca33162202043a387251dd20ec43ba87450b323c7c74083791c67186c5828b0d0c420fec7198b149d031dd42908d811e3e0fbc30d8439086603945828af50c423f4c58a848316190b1e2cc90311d020e2c1c882c7010211e45e15031960e40863a387251dd21d2467f87450e5e0ddc74a83db00ad3cae0138d5186ee34ca25fc04f09b20d4c1d183fb1e5619841e58d510aee051425f85ed0bca40da281c3e70a053c7e29081af0a891c4e18b87129d5f147c2a24e33890610ca714c6650c31371e2f785149ac712546e384d2820f041c5844779815e018a083cd63020e2c443bc8b029b4b0fcc75747798ef22a762cc90308ef300bc0218da50ef2355c54e80af1917095c7144779808600bc6d285991aae352c0f8809b1e3e062c3bc9021015e3bfc13b81af1916128c0a0813d0206077471982c720691de678f8d4b008600bc6d2809b015e062c6ab8043005e369413b82850ef20ddc583477980fa07c42cc81a70ef20fec81b84a31917148464585430ee6000c65f8e32a06f050400e83750ad614523bcc5990a4240d4719800302061de42a1503599521d2c7f483869b4b01946d2835ca06712bc65250318a42408c580502f860a0b6c1944b9f895e12a45cf502d876a2cba35cc66109061ae254ec251153940ae15b8cf4a05312bc80e408d811a007a813ccf90bd5408e01684af0382150a810ce370202352a807c02d1a653c7e1ae900e9a5f34bc7cf4e9184b209440574e6f84aa0402083c107152d33060c3817904b5041e544859920460ddc0838aa3141232b2083c055198213b42cc902306ee043c1c587470e961d143978d5703e21d8437d86ed0eea148471981070e76001c74890210acd041e29081af191638cc10d8f1f000e041c0b883470dc61dac73750258136096a811cd63151933066608a889ca71cbc6234cc19ac62a5455483770b32394c6605021888a0d1280fccad0e5632a429081b51b35407628f85429ac72a145818d631621406e1da89109ac7355c0f8900f06b2358c395877b19822c3a6b1cb0f1bde000c6608d631c6540661848202a023149c8084f41803204ea795c0ff04021e9a6adc0fb1ab60352645c1af19153a462c0851f0ec21bec3bd81af03e632342a285670aca086c10e8f1f1e823cac748501783e23a12389c1c50b2e18843898544a02b026c0468652a0273abc3a2414582f605120afc4db02bd387e0f981af1c06358c70f4ea58f2a3a94742501183e61592807c043005e34fa7d2c0e30201379e2958fa496432c8c58d8b211bce2c9a806c043009e0d8a805c1f901120c141164ceb99d62bd2093c139024d374609e82d9046137360068dcc9b0700dc6e88d82a01326b41aa84e4a00f034c0488dde9c77012c71d4d8581f63612802c33506c21f32801c3730aa9400602687849fff07e40444ffd809e0d4a7fdcb0b01be2c127fcc3a3076d0e3e1bd8589071d3fde68980749e0300ac06c828b1e0201d2630c37b06f23182634c5850b1231a27fac1d91fe719242ac4ff180563936726838a9fdf297c23e8a549fdb29742c48a5e9fd70dec1bb8bc89fd311e45854fe7895605f60828ca480bf3a140fc8795008606340be805f06a20d3c0538c7c82fb06340c88e8503f207d43ca83351eaa010c7178fad06a60ccc0be4fe586ba019a7f1c1d91e51380e0828e029fc315441b984329fbf0dfc74a4fdd86ee3f6e01e8e4a9fb307f42958d6c9faf06cc5cf4fd583662c727e9c3f90e7138661f885271c313f4601e8c469f9f06047dc4fcd86f62c4a7e5c08501ee1e127e4c3b513b53f1e07d80849f8b061c0314dc9881637227e1c6bd1f8300ac76f4fbf86f234ca3a6c3730aad1bd637a874c9a5334a40384fbd86ca0d42036c07306f601b27ddc011003a04ea7dcc23b02793ede2d785b509913ed602787951f5a0d4a7d9c04d010d3ec629684e49f5f03b41734fad814e096a7d5c2e901820bc27d4c63f195d3e9e07b817e9f4b13645a94fa389563e0a5abc22b045a09ec0cc4a1d87022d5a0bec04302fa017c50e4fa1864608c27c9c02b1f261e42732c33d1a5e1ea2652c02d194936b610b8e64863b1a3c18e42ad86fa36b2151c2ad054539ce1bd8e729b6300b46d84f8b83aa3e2a649c35b192533d61328cf49e9f1a2c7a74e41835e39020e6c1c703993e7e0168db29f3b00946d94daf83aa36ba7cdc3051d7d31be2778c6e9e9b09947a64f4185f23d0269ec4f31a79348e3558d22839f09dc0e74d358bbe34d25e6c5d517993e6629381a4927324dc481868f12713e5e7c9838a9f2b10047614f939a5e0cf2780c6d50a4e3c027c8c355072d3e2e0c88031097a04f4671813f0212042c2ac863d1f1e00547c54f8f86b213ac6e785149f173e2c0344f8d86b60e5a7c5cd230a353e263248f7e9f0f00ac75c8ee19dc21d1a7c2cca91d2d3e0e19e8d2f1cf5112e1f8844a9f0306cc3a14d059a0a) (q (ReplayFast.packedGroup 6 0x2c02837c19106b9321e04d8100933341bc4cc8c871eaa3f5c7ea81b3164e161448350718b721392837cd571332321c7aa906d961e2c040f88f9f0e56417e6548d899c062c4a375c6eb1f3d28063248d889333011c4cc81f5162206440218067002201ac7aa8085013628040578ec120bd26660c8899900d53c5e22b83ce8c6b18d478b42cd81aa033c16682d1046141ae3258bff8b6214d2502c1bb17fd280604d80af04fa0a14118851b0a960dd41d4845d079d2666021808b045e229604d8c78834b06dc52740bb9332281450084f9133502e644f88910d0e2292004c0b9017600241b581a497ff06dc5ff5069876a2d7a833c18102ee096a5ddcbbb01be2f6282cc3b516b9412639986eea0830cf42518558a02b07546e84e8b86ee0e220acce8b02b2096a7e7c1b300e5395e0db8e569f1f0ed45a84dd1830a12f46e88ed69a8715648018d43086d3cde0db8b469e033b0c1b14ebf8ab2154c64f8231045614b47a489ad0a293a5e0828f009ce307642ac86451bb9397e1bb8e5e9aef07647674d5386e610e23cfc4a30f3d350e06b8f369a4712046bb4c9382b614525ffc1b317fd27b65ec80db16e927667348e708e431c8423e81b317491c860d98b9a8a8706cc5d0406d8c92155a023c0fd1eaa06ec015804720c22c4a023cb0f0a8603f40c88721006201b41ad8c9300d6011c022877f034e2764821851a93b30a14057477f845608c418187711d7d01b6584854301fa06443908031209206ec7aa806d160e30e4021802b162615fc7fb8b0b13b201d43bf86d115ea1d1c5058fc71619276606b80d915ea357c80a8b0d07a602bc1e2827d04ee276415a89ec80db00ac0368b448eff00ac03a86cf0db21b5465480bd0efe3a5a5ccc3070ae9150e0dd838501fa150c0e88c3909462e622a1c1bb070a150c5cf4b9980863f3c057809b0109150e07e8721190e0d6c58480fd0e4207442908d531eaa06ec0158d230946350c5cc85429a4703f43908c871eaa07446a98031032204fc09e810902163e3a5ccc59517dd1c8607e81911eaa06ec29b802b14a62e8c0368b9906b61c82659c0d719650f062f483c08e430e6c0358d23070a1c84483501d864a08c26a9c3251aa53c2e1ab8f0a9a47348c80e46d780960c1436b40fd81fa28ca818c0d3012216ea6f8c17f045503f66f880fc9e3712145ea4ef5893a0dd26cfcc950bee175c21c4d8b801a00447044d4d864608ba1a2d01f174503f658781bb01fa3e441a246d7a08a05021a2c02b00e61b4c39389db20620e6424086d319fe1b3c397820500561b5c5868345160d1c8629d890a8daf1b5c58340fd81fa06ec6a48b0e8ca71ec45ef41f7809e05dc0fb434580561c82163c0e70ca503f658480fd058e06ec5288d4d03fa14841bb802b00e6393c69686cf0b2a0d14236872f0e72297c52b83ef0cc241046cf4d4d81fa416452e4cc78be2383a07ec2c7005606ec039820509da01b477a8a53172e061407e415f809a057a07ec02b00da2f2403986d10e8e1b4c393838509461ec47238d4d06be2c545e28bc30a2e146c6a780ff01fa362a163c04f03760e14251802b00da294c833818520d23c6c3d3906b09b20b1c2bb8515014e0c4c2308cc7020217c4378506b805601b45894e9785163a5c00480b8a0d300ac03681fd1625419e0278ba303fa136404582c70aee1ec42308b9ca0cb40843c846df864a08a2344c6551b2a1a0c344892282371b7c08d50639fa61d12830c51f095215ec2a1505f850a312a375c6eb1c0541761b18396a0b7186c7b74fdd9fba1e42826c6212099416601581bb00d9415e0e88fcea0ab1d843a58f5c9b7736ec7234547895e151a829c35f118d0e1e23b8386a0a301441e583528e0f1c1c5ae4c118b1e15ec6085013a0263d72827c0df16c541362be8eae996b11fc3644c71894632d20fbc1f718e1335628f857b19a9412e15b88c08a8b147c2bf85449a63372406a438b9a620e2a824c3591e153fde01583b501be3fda80ec5190bb6146a28cc51b0a3212642654ef580563bd2390c37d0e4136ee7518722817b0a2c06c80bd1b753dbe0158433086e0ec406b8ff69bdf0ed45854d898802039c21b4d85807a3dba6a6c5951a9902060408b029a8715fc80e4a098afe0dec504406d8afe01b2659c07509461af202ec16500ba37aa36bcfdf007a1b5a040c08116111e0e1b289068823101c6c24081810200ac5888ee30da21d1c75c8b1301022c440e389db00563b8c36887470b320e4423f8e4d1a86186c208846d07620de472786d50df61e0c583804f1d0e0b1c74281f1043a0c5458687951d0a0c3c053871508c211742198d8917b91ec61bc84731a591e0e0408b1100563b8c36987271bde2c3a292c51f0af632ca1fbc52507ee1ce229cc15b09d110fe3d8865a868b16442bf802b070a01cc4ed8d2d095a129429c86cf0e721cbc1cf83f7087e1e0c1a283430eda010426950478e5e3b9a77ac3770e41148e2918ef49dc33b843c8504584e6096a821c4a3070941061e18577207f133c1a1503d809e0d44752ce8502b63a9220ec3b5083a391a7e9c3811fa5041e72383f3020e1c8a81dc28b1d1140e62b78514a053147c6264e5b8afe40a26d2c4791b4a15fc1bd8e5aa06f07cc29381050e8505f625581a902f940d613f85149fd30f1442447778606080a040c0811611) (ReplayFast.packedGroup 6 0x5dc0c08e0f0109362e1e785b71cc1345624e84e49a27178c2dd47739a662f62292d0610a4a00047298772999b12ec68a4b218362366a115c185097a3afa07ec05f1466362c6668b0901fa00f458080251622076c293807d00fe002c6d88b0f04563a7c5858d13161a3aa470c87470e4639cc19e8b150e87128c6bb422b83b600f46d88b0f00fa002c006807f020a149c1bf8b0503622c8458580ef1a2608ac3a18b0c964306c401280e515ea0a2c59086ef0e4e1ccc774833d1fbe0ec425183c30ab2190c4ec4d8b961233345048b009b13017c51a4d139c763f1c71e900b02fe256c0774ccd833a03f265ec2d9045103f658480fd1509119620380fb08c903f607e8c991cf22c3a07eccbd030a00ac02f80fd06fe0d0458881d5097a3b5c09e835f1a66146c5858dcf0be237a265ecb01197a2c2265fc63d1fc132f6542805f146606cc0168cb89977128c7f04cb99cbe01ca659c63d0ab1326602f8a328ebf397c7e7473586fe0f147ab86570e6a1d7c2244c478362311a626c40701f6033a115c22d0456022c1828fa69873009461c4c4785162c8261cc16919312eee39e8f5696db075c071807e8e870fc40f8874296cf09bc0b64b258bbe091a29ac527020a3e02262c333021a374c1a9449b893614d42d784c4800f149c36a86cf19521cbc00347878a4e1e1c70140078342001c623480d901a04544084b21820a3e624adc1d91f411c860ce8b0080bf017c4ad8b011a96074c390405f80be2a124adc95b1aae07c480f8b1095fb12ac6324afb805a3e8a504ca0919592b360168e5a940306c456649998ee208c24b8ce190e45256e02f8ea115090b3616680f3019d1dfe1f78c4c884f11c45564245876a2a4202fc4271a96011c02f81a70e42150a0c6c2f11f5603b202fc427031a017c7c68d5703e2352c0238f5512b626645dd8ceb1872074407b8244884f352c3bf818d00be0e5c1dc8f8d1eaa355c0fa835709d20e640fc806f1402395c2138e2501da33ac0d98fd7163e2c6c59383b509a225c2213c4270919280602f8f8d1eaa41b46ab4427864a10ec6bb863f098e3edc69c418d831a069c6a584270e4330e40c18720884f063402f8f8d008e150c0d38e570c923fd47f19003094614b426485e1084d06360c6871093332c945b586eb16cd06366a5818d0eff30e40c181d50e43026c63c8230831b017c7c6802b031a07643248ff51fc6400c251852d067a132439685e11aaa32ea0c6c05f072e0d5c6ba8f8d0e16352c6ab81f903e200ac7aa818d00c2026c7cd8231020210046668cbd197e1cbc4cc8b12831b017c1cc8d5703e200ac7aa877f0e4210040c680d7085e01d465e86d3197e1c9c19e84a30aa214746cd8b268e4300ac3908b448eff017c6ab83991aea0e5c1ab8f8d03e200ac7aa877f080206342178cbd197e28020c6cd5703f2010c57d818d1b16018a57dcd4b1aae07d43784a018e5e26667018b208eff1dfc582495b805601d48348d12870f166c1c3477f805602f457b86eb15f510a621485568e4302f457e405f80be1c460238b10886b00ac3929040884f32e45f842459d9a02ba02fc05f048a069c6ab8dd1187207e40fa8999084e0d743ca809b1d9a096a213c1a70306374461c81f5084d017e4cc805f048a395c0d38d5703f207d41188323086a38ec12d4435848a395c7aa8fd50876124421a8721077237bc48844359cae00ac7f18ff514021474251833d0e4606cc5d18b9d1fa62db2122c999048a017e02f906e848b010c12281d5086a1c444ad8ecd1f951c460378ffb0e2110d612281d51aae07e40fa89991eaa3e2c21a843b06ba1dfc3ca8ecd1c1d1dfe1ae8491196510d61228f8b1872355c0fa899903aa109e1ae879501361dfa122cd5703e200ac0218f55084e021407d8435048a36246758dbc92b701bc1dc8ceb01da37bc4ad42458086021407d8d5703f207d44cc8f5507f619247b78457048a0d7419a83531f620dd2122c64903b200ac1ac8ebf04623f8c25184bb064614bc19e829b0e5a355403a80d7048a0bba21ac4270086021407d8d5703ea07c44cc802b00de3d547b2905f01d641cc1fd833b076210d422b835d06a60cd477a84e49ecb355c0f88f5520be26641ac84270086021407d8d571eaa0fec0f8802b00de03ac839833d0676128c1d88ebf087233362a686310c863d92213cd571eaa109c8364cb38f2a19245008f6f02020dcc129806d199a3ed221dc1d92039109e6ab81f100563d5421381d904620c94248843b1b121bbc3938def067510ee32490031edd109e4cc83591aae07e40f8802b00863d5482f8085084e3afc11884a3096a12ec19e87230e5a355403a843b114a018a21dc0d7001a004421d8f3504a604043658e08887718f483a8554884f010c0428f551aae07c482f81f90446109c04d8101015e1004142843b092241e47b7833906e2153c6e2443b805618f435a86730b6e16bc2da852f077a37146598438884f355c02180851eaa07c482f899906b207e40378063002241dc248907906e610041fe810101d60f34129843b084e37a43b1443b8aa210ec25d83bca0f30dd42a68f6ea0ef088c02180851eaa07c482f863d20ee0dcc1ff85511cea143435a50779eaa07c482f863d002200ac1ba8cbd20eb147465f8d9b1601417e0158ffb160201d482f86d4a0e71cac6548d899b12)))) (q (q (ReplayFast.packedGroup 6 0xdfc39e49838406022248ec657078a24724bfcd47190632324a9c29f19e923c61328ce68d23239c14f88f08d1b1a344ba895312e51a3634689830d2225fa845c6191ad142261ad80b4917b19dc45e4d538aaa132a5facd531e512b1e56381ad03662fd2839c3070d4e0cc2827cceb15092ae63088ca2821300c40844a21835e2ae22a1c1bb0a85158618283030ac107065108ae103822af27fcc36f003d3d1e7a38aa29f6306fc3d84b73835a2ae2084c17902112ade5b98bd701b62aba514ca29159205a455b4b6396c6036c54d468d8d1a228a146c2fb05192b1e56381a915793db63a684669e731f643e2820d0f8125de1f187da92df25bc2e189748ac3010c04542fd8ac20bf24b3c50d1e6125764b3895d12ed2dd65ec8b4301ba2dd2628c47318a1323e5a38b3f08ee2cea05ec1b70179286e1828100848709dc121495d855e25724a9c68b12a504fe5508ad101ba2b7a084c109027d26ae07e8a5092fb2acc07e8aa892f7036406f8b8c85530aa44a986910cf225e24a9c9830d2e25da4a8cc8f09c9253e4a9897b129e13d44a8497b8a0225ea4a9c95312fe13dc4be49a5894626ac4d24243848616cc0494a19a09e2a6a4d5c4ff09f620124d2c80710e213f443149a3934626ac50d89a5143105460268084829b05440a64ddb9eda376c6ec4d2f806601ea66fcd2f136514ce299837498ff341465746bd804e1af46a3487b8a561c540fe8ddd1d6202242ba8c7f0aa119062f98cc90ba615421a5c12920e5073e45081cf113626fc44f414d829a007a0e7c8a1113e0d2c4448e0d1f621404451888d0bd6177c2e188950c82073c7fc46418c8209dc43d83e91132225e21583b88c83222444f81351116084c16c8231166e177c121864107710d2e45087bd1e7222343d784ed09ea224c44e815319e212641a4834b112e3aec1f085e110f61324140806119be31ea7fcc87b07d20f8444c889708563fe24dfc5c109f617aa307c60f0cd50d9e1da83671a6510de1fd863d1bc210dc1d889be81531e5405480849c4709fc6cf45c58b8a1ebc711879aa10f421c611816514fd421e0b3816914d541268248f56a10b3d5c5e15083866a0d8a840c4fd20f541fe2dc85b508193b665a1828b16e912a65cf84a917c9151e0168546942f1ac424649a98b723b624d3c09b08b204024c8c4f709de26424d2c4f7134d268e4d18a17134a13c44d44a1789fe13e450b471f8e3e17aa4d1c50109ea13ec4d14a03940617aa254c4a909562e823dbc55d0f6d41f62ad89ac815302a41e947b78cb616943c587b6a0f70454591507984aa093c0c950779dde2e9283acbe902fa2e9257cc1691fcd26fe06b8d18936f341477949b58402022a1d3c3a7074a034a15cc2b9136a0b1415f89d4936b0ae44df82c313690ae615c82bd056a26da3b7c76f0f111c7e50185a48e1f1a4c152831b0e3e2be2146c6010c4e1c3c146507384ea3d2a686c27504b533f62828cca93a30b0415789d099cf171468687ae99cb0c6c67e87ae9573339c67249d385420aec15989d2940b2d0c50281b5157129ce5398dd382ca05ac5914a7394e6059c530417b8556374a0afc17b02bd3b360e88ecca013056c804431d85e60c727e8c1a91e39398625c8e6092cb17444b24f4f83aa3b5a706c26f1e9d028e0518e0c8ac70e042b14e2786e6389a39ec5270e7a3f42837c60f06e93d0e4ac8f4301113a761be8e9ca0db121459f4fa18056393a7ccccd91ce53cce6978f329dcb3e045a34eab804a3b926d8c4b51b61398608584df1f3137c6617804b03fa402c6f84a1399361b1c3628cff0e4a1cbc3a4833b1d2a0f5c1c44a118b0e3982507c5711a0a33124f5c51f1d5527a630f8625168d279e4f389e913d61a4c50949e98cf21a1c4f449e7941e279c33e8a10919f234c46b853b119d070e0e18ff698270ed40d689da944b19542244a0d8b0e1344506498184c226020e6c1cd182528860df81c7181127ce7c58202927324e44f98a21144a3e824f9c67f0d0e19e44f94a258d321a0c3478a24942b285425484ab158541863698727198515ae2b5815b1a293a761e2846f19863a74225505f84a2345281bc0e31abd40ae7e380fb1ab6013480c80889fc303ec2334fdf83c63f5631f8e7e9f9f114c1cc4fc3804601d224fc157093e139a7dac1a9206d3ec628087ae9f4f09fc2ea86b10bed3e8e347902a930308d4735817092cb098c11c42a9930225fc340897285470aa4151896512be0a844b0496585660a9c4b2409d813602740424fa18cee24027cdc689124d3e6629684a09b47028405f8da29c9700f41bb8e4b1e653e2e043830f0109114622883749f0318f473f4f7b81b601c27b2c3ab0146024a7aac5d70bed3d4e45b88ad041e22a273bce771dcd3c5618383010c31325e02783508007000c64b4ef583aa061425e813c9dd300ac2518fc282fb059c0be4ebf866a3c52754c52b1cf93a9e1e287d09cf306540314e7380be0202730cc9703e61bde37b821a9cbf00ac5f8807301ae3a9a1b3c3670831396e0178f7c9caf05940d488a69ca70e0c0404e198b3e05ac72c48e191c223a4155890087bf0f7c1c44de99b021cc26eec1fd1ef5356e2038d5a92d725ac15589649ba7172c7a94dd1911e223414f88909b7b377432185588ad3013c19a8ec106a22f4426e85689b6312ec6eb4177809e) (q (ReplayFast.packedGroup 6 0x3e3e2f184ca9e471dac2be8d3c9e2b175c1db4ebd8672175426547f78672130c265850f1f751fd658a836f066e1fdc21c868f0fea0ef62eb83bc9ccb0f6c42a4e4d86e22e661818b98902314ec40849a590c215044394831934a20c2406c339003a004405a84c3047a04ea124c011002e0cd40bacfe5200905be0ba824902dd04464068111022620726fcc6931085151e42685dd0a8d34c61b8850f0aa1347e34787da88ab11541e644f990d613ec42f44f789ee13e44384d1189de13cc4024d038c0e35a2677c25f211d338633b87da96b7175426444f989f220124fec37106de09fc78a832c9383270443988710d1e20da4fcc46d1a5521e64fc86870d2621e24fcc8750cfa21ca4ebc6870fbd27064e0883b0d1620e24e0c6990d2621da4cbc7db0d161f72004c28b00111eee68887d687bb0cdc19a87db07d20f743dd8ebd0fa125de2c68e4c900f005c04344f789ea13dc403415382a613aa4b5c7d70aba1f7a414c81b055620a2418c8611002140443147e190721f841f0883092d3004403e82db00f5241e5f4907717dd22163e3829f0f91213e3e587dd056e1f1a0b1c5cd02c61cbc3a38884811b09bc046484b866a0d7c3e6484990961c3442747e58022005c791470d866e0cd41f483dd0fca3af4424453392ee3c92099c4050a65048e0918133003d1b2e1298d1e8c1725ac14f82b712d113362008dfc846f0ee41d74131826237e209cc0271cc904c60488efa817702ec11b854f0a921b2c386863f027204c40198ec3204e03cc483860b099902ee25e80bb00620d8a11bc70d0d5e08da386c70d046f0e6411b460b8c1642ca1c3c379070d26562cd8b368e1b1b2c677848c87270a5c2714237817600c425e8364817704c411b80bb07261aac3864907854633821c9c549097a08dc0988907115e14043208908852f43246788570817702ec11bc4bd161d02ee3658139097a15242a783b9017619047a4863f046e0e4c59d8f8f1382275c15989e0846f02ec14b8f490d960ee409c854f16160ed44e089d713f227dc4fe89e10b3e11c417c82b3046d02ee36583b9026202ec2678393132e2d6c4ca4cef802215241ba860908063bea5adc0310d960084251833d0e461c9c3978749076a28f473d8ee713662d845a58b5b21a637f44cec4051df5265e1dc8996932b26744ca4997932e3e3c4cec9f90a0227ea386c8af133a241a365c4b90bb61b2c2a4870c933b1404484494f884610bc6fa48bf91a6229c10688be852f181c09c81310066004400584b9097a15242a785db09463bec4ce894f06ea102414b8cc5062626d214bc63f0c7a1a8c0788297054627c45f88a8a99c308c48498b28929f181c019800d19c2340c73a8673061a18fc31e86a31a62434407889f10546253c568863d0c7e181c019800d1cea0c3469889f117e1338634f8cef049e3382869c00b069e0ea46fe499d95720dd24cbc99d132a0f8c4cb42378d0e097c18d871d0e321c043d982370b521972868c2550cc61392862c2812189192e30385d30d3e192a132c265137d433e18a82171ea5409e7fd8a849fc318343284e6b835e2a92046d02702e90116022808c8843101c7f043bb8bc210841dd42f7860a0c0c0444095812a0bdc384417184da05c473589649e8f08947a350cd87ca276a7c2c2351f0a31d2865c693042e0c6a78bc0a71e2d0d2e170834a81830b440604c6f82523bf2113c27b044e0ca23b7c4fb022e33d22d2c27305ae0ca22afc55f18de1dbc2d2405180a20d4a700ce01011543262b8815b0ae92dce01481c900e5127e24f84e70672007a561c52b0ae1046e08d8fd09443355c0a78f788f1b28845b9878d1585431e6b486cb194d42f685a8ca6a0c30dbc85e4d87876a361a771c02b20c23b8a862c14f2049430e0ef8558a18311fc77b50bf80e61b443a389b2a17b42d42a850bb837e393285cc747034e10d285bc54906e92fd63248bf4a16b0ff46d850b388123bea858c105042e3292855c37103c642ac2aa50af804e3e5a856c62b0c6e35a2855c6330c8a35a2721c0271c8542a612a824f033531c601586491e5215440d38c709c9314840d78e489db7117476d4b67828e08345b350a78a5619027b0c7290e4e32c43a48f61082d397623883f11cb908ae7c8822aa14b167c2c88b291d422d0a851c3a908b61032336c6a70cd93d1e13d814f0325150e2a18f46a143039c731509f878e0d4a84ec40306e9426e44f8215112110de241843686a33e2c080405380a613841a8478789a207cc3c34d9187e2364415e8416910b3ae46b18ee68c4b189472383b511090eee1d283baa133128c6df46f78dee3f4284bc4791a553ace75980ae96ef14840dc8b769fc714ac7f1487b87320e5c0fe8e8510f5000e0d680031dbd24fe1da893f0e5a35540158edf160542561b28ec09adb14ac2458d6d092508ae0ea822a8daf07f40af8185185e0224117800b002a1b5a849c889113e085c4484c8985ee322484750918d3e32ba2fac27f0be936761878d9ca04b0c3c812508f8b960adc11a4f0d85ae3c326e5c5d91b9503060608d26a11b3acc63c4f858ed21c0a566c60f1a06155239ac0e91dd911d623a87348a8f10ac1db411d837204142578521195a151c08e872b05563e120e5c1cb15993ef60d98fe699cf1484267837b0afe1592646c4f50fb1320e0278fbc8e7b) (ReplayFast.packedGroup 6 0xa0c17d83990fba025424283710aa21b6c157c4f9055e21c236dc6db0edb1f5429d87d88db70cd419b83cd18923a9c63642af89f221a42788860831b0e5c1ad8765100e053c17d87dd012a1c2c1cc848502ea0dc400b8f790ae2197c04286a501ea0abc787876d0db604bc0c646db8672007400883370db6050a3b6c10f066a04a409681df0e1a13e4186853b189231945768e9d18d90abe087839706b61d94403814f05f61f7404a83710d6a0abc094812d0aa21c3427c830d0a762f92157c7a50fba0254385837106de004400d807d0aaa03cc06982af13e21fca157c36f00360abc0698b4313e214fc3f7470d90d220dc43888610e1a208227cc4f909de13d4431476587321f7404a8807029e0e5c17d817506e20c0c354857104050bee19c83350ec902ae05582fb0a1f181421fc43f0f5d0896287822482a70ce419a81528ecb142c273471f84a609640cd43e390920f8c1f383e510b50f8e3f383e30fd90f5619b8335014e0f52387c5cb0b7e208a386c4f11f45169e4b48d648a7b00740088017003614f22afc07d0a831e343e1453d87ba3c92259c337066a35e2186c8651066218c7d1881c859f0bd433a87dd0fae1f6c3ea87cb0f8616fc1358541092a17ac3ae84b2844b0dc419c87090baa04b42aa84c28323064440a8811102506464d2853f0a7a21920bac1750fba0b3c0c8884b09da02543ec8675040a0e0c1cb85110a26142c3ea87db0fae14ec2af85a70f8a1e24112879d0f9609ac4df42cf866a017c82e9004849714ec3ea4175840a1f043ee8175028f1f6c3ec83351c1a14043cc87b3028e1db402a884b072e0b3c1b14147812a19d419c83350496051c0a487e30f8a1f5c3ef89ad0ab63a0a167ce0d0f4633cc3d0878b0a0216fc13780950cea0e0c1cc83970e3e169c242855b0a761f54282896b0d520c343e587650f9105d604a8675040a05d427687d902de212c1c18399072e1ac435285090f961f7c38687d682df13b43e08011002e0154033850d0a121f543eb85c70a7605bc08981150f861f1c167810f1e5d0b3e16b82cf0f961f2413382f30e1d05be733816e82eb004400b833502ea3cc43e387c1003a004400b83350fb20e5c1b18063128a17543ea814121011f8e19c8335028e05243e28a1f0fad132e19c85bd0b8e16fc26588628edb09bc3b647b7856e0a9440c476d82e633e4706476584ce0bcc15290ca8e1b17fc17c87b68e130ce45ad4097812e13dc28088688dfb0dcc69d416d860e05b2371c5d50fed0f8e1f1870c8d87017c510467b835640ea33cc337213919b62808b668cb30764796465580be28e2121c2bb13a107fe015833c81330264121415f83fe057a310c3a91db5025630d80948c3b094c82845d79d923b022e8c1b71d2d0fde1c083f688ab0dcc80341718fba025658a8171012910561f087ea812f0ce419a84ed09ee139c4354095812a2c544cb8870812b025413f809706720cd420a89fd065a095418383011c9a35a46e78827105a13ac2de85d50556211c68b83bc882b025413f809706e20a743e687e51a2e14242868dcf0bee16f42d783bd060e41cc5a9866c8223044440087fd022e1fea1dec875101621bc43388270a7609841cec1151f0902567f28095073a206c2e58b15106e20bc3f28d170a1a13b428487ff106620d41308115029214ec24a86e50b16358a1cecdcf1fc90c6604b87de855f0abc3f782b1101d0abe16282af0fe10bd604a87ca82e31a2c3ec414b82961f1204bc0970fba338458a416d86e20dbc180908a815719fc33c8876812f2c5400e801102da0bd404b81711b9e0c6441285d119a23e9c27680ab10890c6658a82f5012e05c42e4867902da00740088cd11f4e13b442180ab9a2e14240a080aa82e3214433c884c81572c54055886510e62094404886d04c204542ae8d3d0eda1bfc11c40ab8caa0dc42b886790bfe2084430880510d2098408a8495029202ac7938855073a1b0c37e8765046a188425940ab904209843f5896502e22c9c37e865901561c2217ac2f50cf219ec42c42f590e61a1442e416d812a2c5441d8679106d025658a80950caa21e204ac315162a270404a816d108a14343f2416d812a2c544328873012e21442e688450fca345c27685091012373c4368267042e05244128495022a05b43728f230dc5025e19b83bc812b2c548478095082a1f8c04b82f5162a1a4c19c833510f221344308455143e1724421885510d2345c1ce8d11092a20146e78821022a33bc37e87030d861da430e84b285eb2c5434985d51eea21e442687eb08aa399204ac7e3162a025417a8879162a1a4c4ac88430fca14247ac42f5a11e2c5204acb15012a423a04bc3370bae20f43fa83b6812b1f8c58a869306720cdc43c88170ff2115417a8855012e20fc4308bcd0baa20147ba8ce904ce051c10587eb10560a9404a8318907f2c5434988431a2e20146e78267028e208408a8c88907b0cdc2168f148fc7347c58a44398626269a20acb15062a270406b8b150d26007400884390772373c3f1883d0a1a144c4308141109a20844028115082a2c7a41ecdf916291f8e06b843907721f8c3f2c7e521051f8e58a8695108220f44238ccf08aa1f8c1ed883e88730dbc19b83bd0871423e84788730d3a2172847c6930d2a216283bc5dd066e0eda7f2c9c11629115619b833508a9))) (q (ReplayFast.packedGroup 6 0x1f1c3ef826112d633d42ff8aef14a6171204bc4a30222045c008824904ca069c04b807b070a05d456487d90fb6045c28087c0812f045c124826502ea128c0888339066a035c04b90ab061a2b24125c24b09ce1c54271430d834e0bea04bc1110492045c13282db05ea1aec35a82d101ae069c251817506de0ce400b801b066a02d42618f0f0b5e0c3406a84591cea021c38a8a1f012e0bec564430d82220bd40f786bb0d6a005c21c808485f700ac70a426586e215544064249849207ba130c7dd0f8e0b0c3de424982ea2ca4088811706720cd4124824b09ce09546b2884e849713dc40188690a0221aa124c17516520cd44278d6504aa39346158cf11aca0c1c13241ef822e004400b8063031b420c1cb9004812f025c27b88028223045c088818d0baa004400b806700c614344a2418d822206341cb850d21050636802850d0f9904460888117003a00440a083710aa205d40b881cd17f105c608b81148223045c00e801102820dc42a88111053a05d4112827f06560c64358817103d601ec817818d022b1f043e381150fa906361b88551031a07363b687dc831b0dbc2338017003a004400d8c0f0fbe3c940b9c4430f7d05c608b801d002205041b8855102ea01f40c881cc8223045c0ba837102e615547dd86e303de06441cc811117f20894358817082e71f741b8818d03de0e5c1258551073211b408b817506720cdc19a80950d4a1ac41128b29049209842dd85bd0bda420c02a82cf09c60ef40b988011006344429d8c2882e70bec41a881b132205ca17dc5ff012a19d413382f921961c6438d87b30ece3a0c313855d0a76217a167c3710022005c00d83352192127c2b8426182ea0dc41b780110b4e1862125c50d0e11092604a8675100a208443a883704c2172c2ff82f906361c7438d87010ece08d431381150a6e3af443042258f821f6410b87ca83df045c0088017066a212c02a806706ba13b428687dd0a1207bc3e087c70faa1db43eb82610b960e720f7c80510c2208443481150b8e05244c0417383de172c130809510be215c0a486a50d6205cc1de88330dce0be438e90ca83df045429d8bf8831b045c00e80110282175400b818d04920e5c841894500c5063608b801d0022050400b850d00ce0e5c42541178fba045c0c681ef022e0b7c3ee41ef825a1db20c6c18d022e14dc3ee8175044a07bc16f4225831a045c29b81750022079c03e418d831a201c7a3814f02ea09ec0ca8011002e0b3c2888764831b045c3ee818d044a1db20c6c24b04a60c340c682e9100e1f7404a86b506221aec08b8537002e021422c82fa861b1f7408b853702ea1c3416fc2df0fb1092e40387dd012a1ad4188814f02ea06540c9824b04b50b7e29f87c284971f7408b8011002e021469f809d096614441258414831b045c0c68c6f05be14dc09481750022168a12ec3391f1d06361b88339032204bc2f18d52822f0dc408b85510aaa13e40c682751c7106361b881170fba02542658551044a1ad427c87a50a82063427c8b3b02ea2ca43ee8371022e154411284cb100e025435a83110aaa069c251830d066e005c0f280851ae60974259865f1a1e364c20a87e1214a42c459144f9900e1f7404a84cb06e2045c2a882250d6a0c4419a8339143e19d40ba8017053a02146b984b30cbe13e412e84150fb61f1c36d88f089f30ce419b8d12822f132c18687dd012a004400b84f90abe094c127828304ea1ad435d808508b20bec03e811705e10bee0ba870d03d23e94175411781ae0cd419c88070fba0254265855f05061ad450f827502ea1f2c3ec87c305f61f1c10a811717e22b2a2afc30d02ea00442af8807029e05d41868193032a13e42658011002e07a403d80e90eba144c3b2c25d00c91d763ee8095031a201c0a780170d760214707848a8e1b00442d3c2d10b4701ec0f444f9861a05d40f384f88a831edc41444f9802201f40e6c1cd0f85132e403814f02ea0c3413d819509da3d1c3ee80950cea0dc40088017099615442aa8d310a221f6c0328f0d0f8e13e414e82cb0b8a18043e444f98606004400b80650b4e0792265c27b0606132c4b48328899707a42a041cd968607345608eb4861b1f7404a867506720cd408782cf044a04b409787d90fb61f0c3e382c119ea13b427a87ba85f71f643e587db0f8e1f5c27a8fa2859f0dc42a8818d02ea0202132c96b0fb1097600b825c831b201c00b818d04bb4314042418d8fb21f74403814f072e0bec3b28335031a0d8c27685110a260974265810f059e04a418685c7012a19d427c88351072206c63a875d04c913e62e3893b09f221ac41182b71f0913e62e380950cea17ac7d187a1103e1da463a44cb821e0644094870d0a760c3212ec7d9072e0cd40c683630a261f6c403814f02ea06340c9825d0fba0e5c04a833506c6144c1b885110aa2132c3b286b5062213b43858399090a0e0c33a85eb0f421e2c27c89470ce6156c12585a289f3201c0a78175031a064c13a87dd072e025419a83630a2614443b286b506220ce419b85e70b76197c101418d8eca0cd419b83990fba025424283cd100e053c1cb82fb070619d40ba835b00c206340ca824f04ba0a0c13a86b50e1e13e48448fb70a6e19cc2ad84150fb61b6c50185a28db713d442983e10fd11056438841510a913e6403814f02ea0e5c1ad818d032a) (q (ReplayFast.packedGroup 6 0x256183827f0d4e0cb200ec14f0ae5006e1298d7a802f172c67786c10c4d00460088b15015602543e587d9002e1a643ed85d31a05005e0088b1501561f2c4eb87d88023004404a8339066e19d435586a102e6005c267801b04d600742ef8097022e1f643ef896b05f2045418d90ad0b7617f4306865b0f921ed4150879d0f8605bc0884117899e0ce427684f7055e04bc26441158e321ecc38e879d02e60be400d826b002e025400886750bd616a42e1865b0aba05c204bc01d02e602540558096803b004404a86a10fbe006c00b84cf02e6004404a86a10cea0be400e818d032218143ec87c712d613d421f401d8036005c33a801d0f8e04543da879d191a1eba08ac17305f2006c1358017099e004404a86a10cea1f644b587c909ea196c3d78ce50b561e64159876b0f86134c169814a803b05cc17c801b002e133c00880950d5619d43e3826b06720a7c38b8ce50e3a13b415787010bb613240878f4c8037004404a86ab0fb5005e00880950d561f6c3ec801b002e1f5c00e811702e6004404a86a10cea0ce419b87df0f8e1f0417c87af1b5a1e8415988850dd21f0c30682d30b761f142ed81150cd9045e00e811702e6004404a86a10cea0dc419c833702a6141c2ba862f02da1f1c3ea87c305661dba0b6c173012a0b4c11088851651045e0b98011012a1a8433a80ab044a06340a981910fbe1f1c2ad82f30a1d025e112834b0319007600880950d4205cc2ef8339066e16ec306817b0bfa19d419a801d0f321ecc3ef82fd0cb641f43e2401d812a177c19c83370b7618b40b9826b0cea17ac2e189470f9d005e00880950d42005a00dc011012a1a842768017822e1f5a008c01d0022005c00d8f2502da2c5404a80970c5a18e46b440c18c0e174c6dc4097812e030400e801b0022005c792807d00f602541cc81750f8e34d41a58063109505d605587cb0fb21a7458a8095002201f403d82e5038a0f742e98174838b0254008807d00f60b940c8829f038a2cea0bac0ab0f96025419c8337165216ec14f860d0f91030605587cb012a004404b807d00f60b94102819d1c4214f4797864f0c96174c3e386750fbe3f8432883990fb20be43e485fd0399025e055809506720cdc06082050f9614f42e98175162a1a7c1cc87d90fbe0be42dd90ad0c5e17f430687c9039a1f1c13c824103de025a088c1110fa907be0c281832009025e19b80950a7a174c0ba8b150672081434f87df01561f2c2dd85fd05f2007400d8011002e3c9404b865d0f7233cc3e08267063d073614f871716762d0c38c857f1e7507162cc90ad1685064604a87c90fb20b4c10787c482f70be4179882c818303040bac16d0fa5030604a8339066e2c5431780c1012a0ce419b81750c1a16ea0bac17502e605ec0c6c7c3042a1f620bdcb290f860a843e44175962a025485681ea81a7071458840c1812a174c06087db0fa62c54055869b0f95030604a80c10c7603ca060c0950182034c2ee85d307c5034e0ba80950f7a0ce419b862f01a505d63e9816d162905ce05587ca82df170427885ea82db02ac3e5869d0fb1030604a801d0022005c00d8f251e4e41dc3e883d70f9d02ae04a80ab0f9e17740b687bd0182004403d8339066e05bc2dd8635128d05be19c833701a60cba060c01102da01ec055809506720cdc06083250f9e1ef42ee80d38b760dbc00d860d0c5a034c4f840c1812a05bc2ee8d03018105c619b854682df02ac3e7416d812a02ac19b87cf0bba10c41df414784fa409208bc339066a0b3c27140ab812a0ce400e8011066e005c00d80ab162a045c30381471e4a1f6434b85bb0ba61f6a0a3c095022e33743e8860706720cdc2dd85d307b21f6a08bc0ab01832c5404a87df0fb219fc7a487da8157025400e8011002e006c35786ad0a65025e0b9843d08820f543e840958182025479880ab012e045c3ee87d902de212a060c09702e102ae04a80c1015614dc0e68111826a0972055c175012e02ac17a8399090a1c2c19a8337079a044460a8ea7184104460ba8095012e02ac17a8399090a0cd419b83cd06e204442f185e50aa2306461383b51fd1044605582f5066e1c2c1db83b50f9d030605582f5072e025c04a817506e2155406086b512ce06445d840c181560bd41cc8097022e1a940a340ab86e2025405582d70aaa025c0ba87dd05be2ec2055c09504e6045c0ba8339066a0ca412b825502da393463c85e30bb213ac28a81ee812f045c3e08095022e08940ba87d91e72084c18185a50f8502560c687dd012a19d4088870f022e089404b84ed06de006c3e087d90fb61f1c7a882130f361f0c3b380ab12d20b6c16587bd01a61f24827840f02f502ae08b87c102221f6c137818d0fba1c3c3e3809709da025433a8f510f361bfc0608235021e1f6410987c3044a05d412487c90c0217142c0859901562cec3ef86a90731092604a86750f4a1f7c0f385ff0a6e1712060c18d022e1f043ec82130f861f1c3ee801704c20aac3e480c1010906360888171822e051e3e081470fb9025e0888117012e20c400e8011028205c459140978222045c19c83350fba025412580970492045c1128011002e0634031827d02ea099419483031e71099616d82648493045c0088017031a019c19a835d002201ec08b80970cea0894088837106720cd41cc86a9052e0e4c3ee87d90fb6) (ReplayFast.packedGroup 6 0x5ec7cf8fed02be2962135c26b1b1109b60e482fa84d7015c02f8a5b06ee015c1c18a4f14aa072469684711fde295c7ec81cc84cf24fc5524261927e2e6a0dec05903ca015c1c18a4d1496293c0de905284831d1c3ba8b7680b3015c64c8059070607bc1208081013b004477f8e37008600bc6a5871519b23aa40808253013a052473c424183de00bc1c182411efa0202120c05903de0e0c1208081049700446a58ca70186359a120c24103dd09265ca817d177109060778d66846b185c14c41ef80ae28ca02cc38300b214dc04040599fd6015c02c838303de3e646b380e91dfe2bd45898b03046a3f4433d8b9480b33fac02b805914a22e9c5e48bc7178633645cb8fb507e60fc457a8e25178901661c181ef1f3201641208b030a4e163475c8e5d0e8e1bb46ea8fd107e62e747128af484832eac5cd8fd1046b1bd475b405980b2403c5ed41ef949a297452d8cd91d6e292c3a386ed1fa106163a58eb882c7063c6a64149802214ac6538ea9046a42d426a85511b7e31fc5614059974633645f54057960e015c02c803d06ee32b4257824081fb36ac617405980ae043c583814900b2092c02c814900ae043c0b18b07007a07bc07e82491bba133c77387310e6e1b443668d4719563f5a07ecaaf156637cc6ee86c5099e411a02cc14900ae00945838059030a2ac202cc05902c603f40afcddd09aa08d207ec1630292015c01280fc80b3052402b810f160e01640af824b95622f942a1862282bf092c02b810f02c62c1c01e8ddd02be133c77387370d9a32ac7eb8aae84972c1c02b8163070607bc4be824997ce06cc31140598292015c5838059156200940c2ccb9021e150a07ecb0707061d7c4be405982c6052402b8b0701fa01640d3815f86ee37742678ee70e621ccc36887491a8e0e24555842708fa3f6455a4059804a00f40fe8ddd1c8a133c26d8ee70e621cdc36887250d9a01640b0822920820c1c0fe86a30c0e19bc15f8323204e30dc542414982be015c012810f160e0614125816303b6015c08781491cfe327c3218248830b057c588816303b6052473f8c9f0bb618c425a90c682bf057c02b8025021e2c1c0c2824b97ca12a4125833c830b057c02b810f02c6076c0c28e7f193e176c124c4c9093237720c2c057004a2c1c1bb8d3304c1057e583816300ae00941bb80fd0ee6076c6f840fd960e058c07e8057004a354458340fd870603f45ed414982c6025e0f78b1280af057c0a4802702c62c1c01e8377012e015c0c2804717ca07bc311859b04da069c5f681fd036e2d0c36f816118c61b1c36287250e5e07fc2778ee6830b2ac47788aae80af081402b8fdd008e2aba04bc15f0292009c0b18205160e0e0c29b8057030a03f40ea8027012e09246718e7f098212e431890c684930ddc5f38ab30b363f6c5f7838908da05ea04bcb130492025c2678ddc812f00f477380970e621cdc36887250d9a30dc0ff833b1a12104c5eb424986ee2aac557859b1fb62ad41c48fd9084d06165838163040a0524013853700ae057c5518b230c4616142cd81a717462e947c0824882bf058c583838301fa052413782af04ce058c0c28b0706ee2c440238ab320ca165455a826b0712011c0af81fd05a60b3c6a78cc70d710b4e19083271c02383c167c47315590afe7078e0084cf058c0138b0706ee099c02382a0855f09bc80a8162854334cc555427983aa3bd47a7818503fa32f2137c149004e058c583803d1546011c5d081ef1746377426784d51dce025c11a873117361b443928c3708260cea136cbeb1de22f9a135c02700aa0e0c3a387450e4a1cbc19e8ee706be1e7a133c3770ee50526390816280af0ddc7cb838b0f223f7473b8e59092a17343a4814919fe1b94136805682c72c0c133859902c62c42133d065160d058e0b18b0283c3069c0f0426583ca39a2120cd7f0e461c9c397874907be3a520b1c163160e090464d86c50e5e3b9c2678cff0e921b1c3928165004a0ddc72c8eb907121684008846d067a0cec25183b1197e2fbc29589b71585058e0b18b0283c33e0459b4163960e09040f080271c32058c1358aaf0a5606b477086bd0b42128c6df8be882c714dc0b1802706ee419425b825d8b4216345598bef02f606b44fc4163804e386401e8aa31f8206b436786d1177e276c0b186bc83c3090458380271c3241942c685a1120e18f413281e11f023b5c12e426596462e8c2958551096a08d2120ce5316062c1c120826704c909ae1bb8e1904ba08545574267804e0ddc54281ad212d09965558bab004606b465c424184822c1c132802506ee34cc012837714262eaa132c02704ca35445d58e4b17ad09961bb8eef1ec62e6a130cbdb18722f5a12ecbb31c322f9a125cb891be509267958b9a8483009c5838d5106ee2f6c5d590211d6d08d6008852b217a3712112c479076a3d847234215835a25da0f7c38301fa2c1a0e6c05f135629720e2c1f302ca06a437b419185c23d2a0c6c14f0442064a0bdc63d1a86069c7b78e5f06e642620bac3a9075637f44a841738bc2363a0b8c42d08560bc20b7c28b16f5057616182bf11ad055e008815702ba007a0b6c011198a41bc3374153925213fc497414b87e22dba08bc04f1d0a07c46738352822b374c612816b02d22fda088c59316e102ae0118d251f85025e1bb8e8b1caa0d1a046c5010119))))) (q (q (q (ReplayFast.packedGroup 6 0x17478380231f7e02740398b23044a0d9423c85d6844b16945fb4073809e1364561835300e619941e38d0f1f92069c2ac861b044901ce6098bf680bb027402b83ab00e601741e6833914fa29fc6f38fb114d50ce653f84d915861984540847f1bce29ac20a81bf0d9101761d5853d07ae027402b83ab00e6116419c846108da0eac0398057013a3a140f88ac71a8e276c36a86fb084211fc59b83e500b9108601486611586108426c8b8d210e308c05e821918620c5431f86b688c330840df90cd00b91166314845888bf07f417e87a708be391222cc1fd1bce1e9c72285a718bd0f5e31483aa86d311841a9433986723a12039c3ab00ae11e474281f1036600a403986d51952366c1b48d2a867307c401481050366351c69583390da90eae548845907e211c41bc83d700ae013c3d487450e9e2a5426c83ab1585116623c805707ae099c04e85a908b205945524459813a1e5402785ab115e22c41b2848b09b2116456145ab813a065c26c8ac306a6118455645a98a5607f46f385750f4e2b9c2d3c46121290eae1d583528b370f0c22443d788f2015c13381691e0e3a140f88a890b3e3bdc3a586fb07ad0ce61b48da084cf027451342619b521bba04ec05f013a0ce42cd826704c22c747438de516a9166e130805f16590ce61308a8e859f04142cd426788822d24130c05f013a099c16783391d0e2c8c13082df150e16965ce81ad0b49098613382608b4b0de419b426180be098454343398882099c58d42cf80be2e4a133c05f04ce027604e833884cf169401480571d0e017c2d382df04ce37ac36987271b660b3a2d3c5a50052015c2d38deb037e1b4c3938db30b510d461a880848b533a1c32945a780ae3a1c02f8bad19be2eba2d2c0571d0e16940be8a948b4b017c54445a380560d9a2cdc4ab190116662cc8abb036e2fea2ccc1b314011656596817d16a915ce1f3891084db0364136456d8b3e26522afc62106a5151e2d08cb48a870cf42518f728a8307942ac453f8b4225ca29ec029036642fa299c1690a6514ee5628bf31f7a306a0cac0d9032914ce0d88fe6832b12ac17d414d829a0652287c1df1f7113fe20082fc89f304cc6878c9e86c30d844c544f783c63ca227acc9f18e20792059c71f016513c6099834a89df3dec57a444b86fa0f14237844a89cf11bc6c844db9f6e136a271c2f5091d136e83f840d0b66132226ac6650cbe1232269d07f0309132e3508cae898703cc4448c6f11190d061a0905c897329cc59444b796763a045d444b5852e3edc221866e893f22dc45984fb117111a62348a7b093e29a2259c3ad0125127e0be8a6289330be433780f9136a004c066447d82fa2a1a239c3b9048a2252233c661090a119a234cdd3183605a45f944519ba628a2221c25519e23412220c393161110fe2958f81141e0bf221ccab908d1109e0ac8e00882b29ac2d08a808827377c0c243e393e6021a1efc64921850f7600689de86eb14bc1ba415782ae127a1ebc1a904350f5625181fe879b06cc0148de2877f167c85d43bd8b1224821dbcc0d1d9e2ff210ac02b04290eae1e18a24873b123c4824377805e0dda1c9c34100ad0dde7be8d8c86eb10140c2411d98160474619433599b22d7a132c1df1d9d057e295815f05fa0994666833486e314ac6df436f805e0d7e71a80431aae080c6b9825102aa0c34031435d8ac2089a07ec1db01f90d2e6518184867300bc6b3824b1efa03ba19bc59f1fe1015e02b8b06866b19242a8432b83a24072091c1d90c6639fa008c011024501160088044826700440994321802242da18fc0111ed5029600880a4863700446ce41598022056218cc01121190c360088eb2829b00440a642fd8022329a17cc0111bed0bd6008845085bf004475442d7802236c2093c011024d0b4e0088dd6857f00442b642af80223bca13cc0110c1109be0088e7c84bb004470441ef802232820e6c011193906f60088c7a830b00441ba412b802204aa00fc011003d037e80887610309015e02b826f008e015c29b8e5280af015c02f81ee80af2c4402c805704de037c3248377037a069c4ed8d2d1cbe0ec42368cba837b10d43a38e8b08da350a0d2c1df1dad037e15f82ae812f1d0c19e40038da21bb40014057837a016402b838304de097404b8e7314b5025e02f8057012e069429581d50056037c7c08daf14be393c2cd8a5881bf015c52781d50706295406f8bf1094607340fe82790ab214ac2ba81a514b20d8406089b884bb2c4412e82bf05a62ca400882d31d522eb40db87b085a714ac01581ad1dc2167c2d08385094636fc25b8be8857f0afc13342cf927e2f5a15fcfc10d9e1cbc0d689db00560ddc6958ee10b4224fc1bb8bdd18a219841eb903f15850976157802b04ba2ca45d981b700560ddc72782cf1a5509761bb825d1dc10abe015837705320854133c26717550a6649f8bda84df0164542426b835607cc293877c837b06f402c8057150a09ac580805f04de296a135c05704d506f602c8383150a2c040de8e73055e00ac1bb8299057e0b4c29582d716e61b4c393833d094607942a942d784ca2ee2169c25d16050b3e2c4846d02f62cda15fc1b31c9d0abe7fd8def1a3109960088ca7216a099214ccf9f0e5a35542558b731c562bec7c98bbd034e166c772426f949e07241bb8b731a5a3e84369846d0e4e) (q (ReplayFast.packedGroup 6 0xa9447f416f917622f445c4169862605b20afcb3703562d1a0a9c4051c5104fe48589090cee243209cc139054e271a09cc8df056623a208ac8fd11fe19fc48140fd893e054c28084fd125503a64708691054a0adc46f40db8d76197c6e040cf827e25ec5c080db1861007638f801d0335005e446888f114622443058601002d0276189830f0ae9007663e801c80e7227c446889b1122173c12f82390e061bfc3b4879b18ea22742708d3711421a640e7402581e6009400781d5013a01cc2ac40399b92033a012d027004a00e459d409d8bbe33dc7658d00812b15c41a4846a80db01b44dd824313aa0a9c4ee407797e22bac5728139146101ce0ea84c1025e33dc1184039801e07544458039111a0b0415388a31ad6223a036c31513a626ea029c8e3119a0b0415389251ad623aa01dd02701e60d94449403983f63914183822c804b017c0fe87a71c8a0c4c012807303fa39143d3805f0b4d009600781fd1c8a1e943d3831303ee075407d86f1030208a41938095091e32bc01c902701e6009462b895c807307f43d38e45062603ec6578b47004b409c079868c801f00e42208b490a56003c0f08025001e37f41ff852b1f2a00ec0f180e90c9201b4029829b00a6093c1808ced05e1014e17782ed04e633b201dc039163a00940078039167602741348469032e00ec7c081b1096e0cbc4c2403b804a37f4295800f1f2a08d401c8b3b013a09a4234819700760094007852b1f2a00e404e826908d2065c1b2804f00a63be4760894b021a3d9403b801e80770d942958ef913163584158899e801f00946fe803b001e078c7ef815e801f0094007803b80722c7401c859501fa009201cc039029200ea02ec401030900ee220803b1636009401c852b09ee00ec04e84411476009407e811506f205bc0b48f3305fa00e427f8235013a065c01d8441165201745be416f804a0bf401c84ff046a0274220803b01fa065c6168b87182e0a2c0b28360822b0bf401c84ff046a02740cb803b05be110459f8b85022a01761458360807700e416f8dfd07fa00ec12682d706e100ee012803904d214ac16f803b164601740f18fdf12ae01b401084a30ada2e741bc8f9680bb00ec04e8a3500762c8c0128dfd0a5600e47ca8235013a09a40cb82df162e374c02e837904d22c5c2cf80271f2e128c1b88b950356099c5d2405d967e05bc455403b813a009401c803b04d228dc0be8a408077009401c8735004a00e404e8269032e00ec0b4805c807700ec012852b00723e5404e8269032e0b7c1368e57165206c40cf426d8076009429580391f2a0274134819705be069c0cf816500b9067e5948b3716fe30941bc8477020a0a2c1c487470dda405c0cf403b804a00e41b88f810946069c01d81691c8500ee7c081a706e2128c134803b1c8509a66fe82df0a56076c73f8f811ac2137c507415f84d20932099c6450aad016630b8294801f37f4027800f02bd00e602b803900b200940f1813304d314ac0c2840309f104ce012852b00b20614099803903c6027473f86450696137c2b8845b06ca0d3202cc057004a016401c424d8a56136450740599bfa3f7c0f1852b193e39fc507864509b2137c2644039807201640124039813a00e46fe82f9009e057c1b28ec108ba1e520ffc7a51e7a0a5201cc0391bfa013c0af809d06ca3b0431087948073009404e81ff001f37f4204840b0a56350426c8d0f040239a42a88ac3052a00e4007849883ff314424583651209003e6fe80390a56153c31b800e82bf136456183530c22428a02dc247050d00ee6e98b32801f372426f84a1001e01ea01cc0c30f2900a60fe845f0f4e39141898cae804b00a40128b1c805300942208b49005200940ff809d145a13646a081f1009e379c0af8353158a2b641e181651c8e0ed408281a90e561c8c3968ca50df632a436684b1094e366c0cf836b0a520594755821900b6001401c803b04d20bcc1d0824c83ff14ac1368c71004a06cc0ff426d805214ac26c8d05158609b46f381e51f020aba167cdc91bf906560ca88c084db009459d81c903ff3f245a8419591860a7c462405d86ca22ba014c025013a00a402e8a2d15b6065456281a915f228b20cacfe30a662cea02ec09d00ba0094014819514d206fc23482cf14f5065653d84ab099a291c7f1826d16750176314802516a900a60128a8f0052027401283cd14f500a604e8f07004a11a40148f9d0e5a35546f5853a8053314c60d81bf1ca2351a012c441004a2c6c0128a8700ba3c1c16f852b18e23dcc25181ff0e5a355471581a70aaa10fc26f8d60804b01740af809d088200940148a2b00ba29e40ca8a671bd6167c368874705be282c53b4195813a00942208029145601747f185991fc629bc53c84ff032a2912133c31708ee3512014c02504ce0174295802903c313645618d05067100a602e809d1e0e009426682df147e0de4014852b03c229b42558bf101b231c459441e18a5606fc1c284a309e900a60148a43077e2922012c1e10882009454641e180ba057c1d58379004a017404e8f0708a22a547ce87270e920e1c2558f3303c2390a1d5c02500ba0b7c549402580ae01747838024867314ac0c282af199a0dc2012c0250a5631c40d98d470da61c9c2a1422586ca0d3a039c101014e425202ec09d00ba28d402e8b1f00ba2a1c02e84411636) (ReplayFast.packedGroup 6 0x3c01887788073003c00b80690052077c7308039198201cc2ac86450c6616ec0478e69046d01ce02480a7010900e6007801700d2099423d848f005200c40ef810900923984287813d1b9a096c11e8e5b00c6026c2ac82e3007201ca078c00f002e077c03482650075033e2958633051e054a05cc9230ae6220a034c0b9001e00a400b81df1faa14ac06780690306061c046cb99066101a6007801703be3f5426080cf0bea00a4018852b011a095c1278307060615e402483b9015e01a41a48126811b003c00b81df1faa130406785f5091e0234365833104fa37f40788efb07520e943b140f18b6e251c4aa408d801e005c0ef8fd5005211ec26080cf0bea123c73082cf00aa043c1028ea10246270c66d82dd0772413c4a6897312de25e44ba867f0119033e007801703be3f542478e610052130401882cf0a56332406780f104ae04a43198efb1a0a37f40ba83a5024104a600780d1002d049e2478121815e1d8a078c00f1cc2130416780cf03be012429580f10c663ea477d90c904b6023c14d8ed1024e3eba078c0d1001d033e0ef824f0476033c319829b05ce336407640d183be39fa067c1df05d20a6c30b8dfc818f0f2c047823681830f2c7634029801e005c0ef852b0aa600a405cc00f017237f205dc19f01761a4c34c8934817723fc34589008173100c4ce40b384f6143a01dc78f129204f2014c00f002e00a4059803b03be3f5402786cb06a101ce82788988077003c00b81df1faa1224007801703be14ac2a98017001e00ec0198f7c8077003c00b81df016601cc7ea84a3007502ce007801703be39842958dfd0812102c6e48efb026501ce007801703be14ac0398552813b36543448f9b0d3624da039c00f002e02743198efb00e637f204ec3651216241434a88f28053003c00b81df1faa00a44e14019803222fa01dc03b16c62bfa00cc019116e081c46e4077925e24cc33b8930804b23e44908687124d007634b8685126d006610982091151005e0078cd9001e007402480250a56005c5cc8076802f005c00784c1003a00c400c89450092131c0314019801e00740188017004a409c0798019013a061c090830c813b0ee484980b2803303cc8138049001e00c403183b9037a00647b28eba803304842608e610a56372400c407780620ca46b28fc4803b03cc00e404591fa23b41528930807701dc5ac401d8a56003c00b84c1004a00ec0228cf7003a027405d832104f204ec77d80150752089204ec00f0076005c260804519ee14ac012801d013a02e40ae88e7058a230205cc88d11160b04451409d9652409c04e409f801a3d0204ec88b113e084c4444045801e005c022832104f23bec039c3a92129011600b809d001e04bc6e580250076011481381fe808b400c0078073008a1ad432f8130813b0094007803b002e130473080b9013a0c841678234813b027459d8b29013e08a42cf87828173003c012803b002e130473082a316520b3c4f8809fa136222a022cb3b1652424c067859f00890076854827b0039027615c822d11220acc446407396762ca45a381fb0b422f34022c8fd11a6084445b403b8a56003c00b84c1004a39840968125026a04dc2a782cf03ee27c46fe81951d7e0eb400d80928033061c01880451982027c04e80d0802f01cc024800f004a005c01d8d010032156201dc031030e09dc0314019809200c40948138802f01cc0078031002e009401d8143003203cc007813d0ab2342c734852b1bea27c40fb888b113e226c44688a1111e057c34b84fb054e30c456885a3167500ee00780730092005c012803b065e02e406380f0817314ac0f089f103ee227c44882390d321a4c05c88a10182228a0f0c00f023e061c0b080311cc214ac0228cc1013e02740688e8d1b9215442e98239022a409c27184c31122223c14f81e084732d1c50c8dd0827304e4031407381e601ca08ac11504721a64343893684870f9c4644239925e1a0c4994073807614ac012800f2152007413a801719a6043c29b902700e508b6462904b11ad089e49c80e9168d07fe44888a30576222a0fdcb3b16522d1c2d0819f926224bc34788fc8163067c45d403b802e009401d409f83fe184c14890c904b500ee197902701e6424c444889b0076227a00bc017016201240fd828100c2027c1a741fb804a04e400b4195a126073c5944139a04e03cc09c9093003631e209cc3b9016740b444a40b1804a005c81380f3113602c4059889f1112424c01dc4fd1665005e29580170c56003c01d80310092018c0c38d0103fe18dc0328943004a409c07981390d4608e419441398cea043c44d889f11222284446888f09f6254a04ac139032900ee00b862b0cea0094007810f0a56409c079889b113e00ec854801d050609d413d88a1111a224427d8cf5053e07fc447403b913e226c31b8e610a56222427e8b3321260b6400d8dff03f613c41a84017801e281c2ac803b006201240318065001e04a408f803102f2061c295902701e6025411689430b5e07fc00b82270d4e08e61818574802f19d4007810f0a6e005a116c6bb0d66198c11340958a5635b4245831b0cc20252063c52b018e04aa114c707152907ee29586370c5637240ff9030818f031c76141f78f4a3cf414941e196762ca4647853e839f182c4af8963054a25820cfc8ab063a22b20cdc8ef126a))) (q (ReplayFast.packedGroup 6 0x318407581d7047a369c0718b610726009c28f857f1eba42bc3a28749094633fc82b8d830f0a02140538207187a3f4c5c140eb98c203ac6d381d301ae04745b08da703a600cc0138ef10a3e15fc7ae90af0e8e1d2425186ed19fe360c0438f8b010a3f2c0f881f501ee02fc0c0801f027a040c8228d5d186206e40d0411d98c20e4c0f7822d171e2e0c0278795040e03c6053835081d70e4c08e81791412147c2bf8f5d1632300c603874701d63a143ca80f10eea1bb42a281f103ea03dc606861b03461dc41448044826f025c0138239026e40dc09d823b847605160a28e8503e20d1211dcda514122bda09bc23b004e04dc6af423b8476009c04781fb177908ee6d28af48473025c11c81d7047a2d84013837b0afe3d748578749094633fc82b823a847b2d845048b1e847308f411c80ef1b4d08f61c980fb0f2a2d2a11dcd831c7908e61c9811d1412147c7ae8b1918061d1c075804f1d0a1bb47e381f103460a2c5bc422d87f2404c1b68c3283df2e2c61e8b3f05161e540dc8d27118505e608e8a090a3e3d745bc9063180d04ee6d3813781ae023a04bc097026e011c09d81790706003c0138fbf17c105e602b8383012e04dc09d800f02f207f402380270f4e320c07a80fb09c227b42778e0f17e21b3c36c84a315ea12a463990571db105e60bc80568277011c1c1800f07263c1c6204137812e04dc09d8f0707260e0c0078ad506f20fc43d487471b022b5a09dc3931e0e2b4a09bc383001e2ac402b8aab026e07f43d380fb0706009c1b28ec108ae11e4047813b156d04de09b817983fa013c0bc87a683930fc439e409783de08b404b82291625025e5af8b6107262d2c04b81c906f6009c5eb8bd51cf616147c180f11fe2128c5ee81b70471072604b8dfb209e3a4c36887471cf62d7204bc37b012e40541c1801d004e314469683890e8e1c9419e84a317362f740e482399aee2eda04bd0150a4e025c07d87a703e22c7c0d9c1b3020a3214715409786f6009c5cd8af5036617446968e2b176e11fc3698bdd0e4e025a116caab153208a61bd8f6283df011c54c8047004e0dec150403999060d9419980391d8103ae0da81b9163100e602783fb078e0dd40c2852d0ad6377c63b87a70c8603ec22b8209007207bc6d1817301d63c2401a81d90279089602782d7078e38cc760413987f204e2109c2591cdd08261fd83c708ae0b4c3218432840f415408b41ff861201620fdc0dd15e907de31081e19d4a0d4a0accc8b009e080c128815b06a62f440ac419f8f2a013c0cf41758c2a05d20cfc35104b2029c1a984e51a2a134a02cc2950c2a01620cac04f1d0a1e540fa80f7098906261c1801d168d060e0ed80ef00fd05e626c83690aed05d630b81848263010c1ae813100c5057e712837682bb00c46608062813302641ee4153803e16e4086414587262d3a0a1c63f034900060008dda827716444ff413986fa2eea09bc393151904d670d80a8826726244c6829f132504c62b08d64825f15ac1a94129805e0d64717412783d2234a001c1f3035a000c37c4009836e002200ecb0d003a2c22012c60f0cd618440c2401d803a1684012401d803a009633a8491025d00760938129001e162459a858908ee19d4007813103b62b3439a8e2100fe002c072801d085e15640428ec504622f3449c401d9c42002c33a81db159a19d400e802504fe3cd470b832c8263003c54c412f88ee2482094c37908ee003c093812f02522cd41c9838d01e22caa094c477001e04cc09440f1809e195c1bc847701e104a61bc8d2d026204a2099c65706f211dc02b804f071a03c63a280f10ac61d3c0f884cf0f4e3ab41a9412f824e16241bc8477001e34b41c481a70e8e04bc21a413183b200ac1c68d290e8e035c3928ff5067e2fd2097c649025306dc5de41278cea123c09184770779048e0078b128243380c55f40f1809e162423b83810cae1d2c3a285630ec21d3c2678a1d06a60dac2cd40cf801e2cd2063c0c7019e03c460d41098a5a13aa078c58b18b902367a980f1219e0232078c8fd04162372014c3730051036e476893105562392067c5830b3a307a063c5a10ada1624615405980b2061200ec0c7003a24bc3408932818f249c491867f124102e60d480b88077332401d40c18806381a05cc5870f0d02ce12c9000811f11e41b3408d841a236a039c5b10b6a1932007c441001e2c1a034c31101110146018825904a205e463c8758802f235446b867711b1003e007801700d2136456186070a56341425e8e6100a2187433081450a2a373c2e98dff213e16ea028c52b09b2341456184bd1a82398465784cb21221a8c81c80db031205141e4805080d3005c295800f097a154201cca230865005e00780170a5639846b08ec300530ffc1fe8efb0aa1005e007852b002e00a4018806904ca00e403980b3011e060c046408f83be14ac09e8dcd05b20b241dc874d02a6381c3a04073801e09942498e6100e619a4067808f0b760f1c231408f83be08f432282e906163db2039c00f04ca124c039818703be0424730825b0ab2191431985bb0806031a039c00f0062077c0248e610a1e04f411e8063015e34841e58439018100e6007801700d2099423d848f005203c401c825700e6248c047806112320f3c1d180b8811f003c00b806904ca11ec1ce40738072093c12b80290092) (q (ReplayFast.packedGroup 6 0x22b4563803100a2051c03141678ab63b447c68d5715be059c55e80311e162b4c29c8f70852306b451742739dfa08fc1398230838b162c0e2426d8a3e09b2147c27920d509f60488dc9082509b62be8a1c84d70dfc7da42698046394476f426787023ed2130c2611fa108e60ea823880a7106c029875a846b12fc11a8184801303d4004425f8b66366212bcea3160d0906295845303090346295824101a212d2126c52b030a359c21281fa84830a5c2218cae847b0a5c337821504aa33c209bc0eb026d08ee6e48ec2847310242058efb1cd108b66878e70845341b45a3413185b604c202dc05500b508961be8e3e80130364004421586e6283a059c251016508262048ed4840f21ec00741fb8732003a0fac397001d052e1be814a83df0dfc13541d3942a244a0e5ce9f1c1506e649c806d168d06ae4e78987042e273205cc37f017101de2c180768347034c826403980722cea0d0c03918b5067e01c8c1c831300e456c417b807231520bcc03917a5056601c8c1a827700e45e7413780723012094c03916a1037e01c8b2c819f0e5c02bc039161101265478039870600e402f804900ae033c09d800f0531015e09b80490706033c09d800f035a05e42a38bee8093033c1c1813b001e00e4024805702522a62067c03900be033c7c38b02819f00e402f804900ae04a4552858d06b2325c267837b01bd01261c1813b001e01245f38049019e00e402f83830276003c5d981ad1f820cdc4ed86d106f20ec43a38be31dee11e48608bdb1bc22fba067c04902760e0c0078039019e05640bd40cf82fa0e0c01c805f019d05667cc8a98819f033c09d404986f604dc10a8383007201247cc8a84809304dc1c18039040a015c024813b001e3a147c58189005e0dbc0ac418988fa2aba09bc137160505ee09d8383001e2c9a0bcc3830276003c3d8843717c505161da83ec8277394c09bc05f0071048e3578230823b03ac60141178ad60612075c167020a06a4508405b840a374c0cb88b680a71dec78f403980720e0c0758205010100e6519805700720e0c0914039807216341bd90af0946014c02d8537022e069c7f9405b8072016c66c813b035606a458c41178b1a0dec8578eb90e961d8437d8747004e04dc1c5405b8072016c0a281ab1515014e1c1800f00a600e4013853707060dec2c68eb9215e0e2c3a3874b0b9a1d841148179021e07cc29390110e76133c1cf8c97022e04720bcc1c5163d05de1028ac680a7014c5b04145807204ee013853706f6163475c90af07161d1c3a586fb0ec204de3768fd10b9a149c09b839f0e7504de0f99011043613cc08e405b80ae00e40d680391a8e1b443a389db076204dc027813b040a0e0c0078e8500b60e4423681450c923e247b78c8b07f60d420a2c05b1fe20de465a814480b71e547428d470da21d1c4ed83b1009e08141c1800f0b4226cc0a28f8918e2322c752852d00b60d420a2c0270706003c5f18e8503e2013c21b8fc7168e02f45c8413b826e014c1c1800f16c1014e0138383001e014a09bc38300723a140f8802706f6163475c8f19215e0e2c3a3874b0e9206fc3b086bf19fe04dc276816b1b2e320c2678502826f173429b83b3023b148c39d85670aca180c24a873e822f13b41b24113806a007a075c039146503063b88f68812f29540fd8a4e811f0dd407d90371ab6384c044407999160d4201cc0391605016e104835280a73f34699403980a600e402b8e9f07063c1c0278e850f2a3e2c70581f500b6076c03f80790202029c5e08ec119fa32cc762808f0ad610a40c2408f8a1608c203cce21001a076c03f8e8504de023c1128dbd0ab210c4060405b833a3a7c7838e0b1d0a07c402d8af5160a025c03c8747071e2fb40e58ba4812f0d145f540798dda1c9403c8c471741016e74f8e0b1e0e06741c1805b1d0a07c40278f8b0f2a04040538b1100f21cac3b081170689016e74281f5009e3e2c74f819d04de38ec71e84830ee202b402d808f8ad6320a02dc17f0be230ec02d403980a6023c01c8a850706007458a8383001e025c1bd837917c5025e31e817b08da0e2485c8d2c8073015c1c1800f007208947fa8097150a10dc5828b0116e61b443a38b15071e2c4a04bc22507f606141ba81d502ee3d3c6598dbd1b9a0f1c060842b0df9023e5888047150901e66568b0080a703ac03c809700a6023c1c1848b18a20ee480d405387262d2c19a8e8503ea013c7c58795011e0e0c029829d03ae2d7c77680e30202067c053834f06a600742458c510a1633f4466891f1162044c1db40539d0a07d40278f8b0f2a023c1c1811d01ee1bc45ec81db00fe030c0c280531a2a320a029c3831ed20c9c139847b091e014c0c4408f80ae3a140fa804f1c7a0e0c09b808f03ae0c8c09d81451906332c74785b91ce22daa0a2c04f1f1638ec7b4413b845204da047c04f1f8e009c0c18b75011d04de71d8393026e310462181db1c42336403f800b18063e2c71e8fc701de2bec1918f69187d04de09b8b61009e38f419181d71d0a07d40f88f8b1c760e0c1bd8b5f1ed2320c29384cf199634546bb818518d21dfa09bc04f1f8e04760c18bd880f301e4075cf0700ad01e604b8027026e03ac08e81d7027608ec07180790016021c0f882290689047604b813701d6009c09d8097026e03ac0a28a090afe3d741208b1881d7) (ReplayFast.packedGroup 6 0xe8c7134167838e416c62c415f99aa001a0aec46f1d3100a618f802882b7013c3cb415984b2012c1f140ff81fe3ffa0aacd43034e38ac7b786d306e61c9c1ea855082a7039c02c412f889a113c1f783c3025e3c0209bc6570afa24ca05cc0fb1ab640dc0ff8088812f101c07d8466811f0fec2408f6e800b0014661407980aa02b202dcc8b01060d441f180bf02aa007a01fc31102d9006e00d852f04f2154400d852f007e016c01c81850c22102c13c8cd906ea3edc1cb83990aaa143428281db0ae204dc246804d0d6a0bdc039405b8c6614bc0f18554807f006c2da85af0b6e0b4a00dc01b007e1cd401c403f80361cd4705870b007e076c02f82071bda0e641cb80b31c4235d4217800b0ab202141a88cfd1d8a029c5e082310a22417201fc01b0e6a382c01f802f008609341af8136807f006c39a8d75167e1c2c5a38e0b007e3e441cb839900822bd41fc8b39149e11d45de40418a560bf438a8215063e025a01fc01b0e161cd41978d7516522d1c66c8197097200fc29582fd03f608547a9831f0ade190449c403f99b2006c39a870b1aea382c25c819716520cbc01f903d01722ce201fd00d00f23d4a00dc03f0082006c02d8b2919b2092202dc08f0305006e020803f19b2006c2958b3f167a016c5948b190caa2d047ce89711689016e1f88cd90a5608140ac815300b630d41338b2282a708141f88cd902a60e047da8a6082b314ac0c44153831229d202dc05b02fa300202dc58700b502e65de8b9501722ee2020c03f00ae3e347c88041011e2cfc0a28bb68083015c00d83991f223e3401f8cd90a56010421e822903062ca457a815317fa30cc0e28a7082a70fcc5948bbd172a09ac5da4041803600fc0204145949e36ec5da40699cea01a4339404181de14ac6f6807b001604da01fc057003614b429583731dda3df4071800d0016021c042803f06a2029c645839720120d4c02082370459010672d8362807f006c02b8f7d00160214043852d0a5600fc7c88e8f06a6115c1cc403f80ae3df400580870036021477680e31e7e003472d8373007e0e641cb845707720d8c1d7822c807f00fc7be800b010a00340f183990ab2115c322889713b100fe2958f7d00160f8c128808503c633642a48ced1ab2341c174401b80ae33640c2803f0cf210240208183165209240c284090cf2006a04bceb10aa1006e66c8b3f1f1a3e441cc846d165206141f780ef00f601fc0058087010a0d4407a8253003606348498097055a2ce209bc079010d048e02781e080e70f8c0258101130501060f183990aaa18fc246403f830a00fc0208b3c807f061401f8041026e0fbc66c81451f220e6423681231a1e154430d80730cea35643558229081a2d141c0815301f2030c03d800b010e0f8c6b98c9282a702140448151002600dc80c8203019a41e406b8515099e1d543988347176901ce1cc8f91026e3364246864d00e6114c2e9808902a226b410190790a29048e1cc839703b6154c2aa8511024633ea0a2c185007e04dc1a0814503b638841cb80b320ba002c2a98cfd0abe1e520a2ccd900822ca40a2804f03ee1e520a2cbfb02fa30b209bcd4b1ace3a840218d5702be030c03c40419dda3df4071800b081a3f3c042403f830a07ec01f8eed1efa038c005840d0482021201fc1f503f6081c0c2803f081a10f46ac824105ea08a419780850ae240342848114807f081c5948cd9049600fc2a88d0f049100fe0568b25039a1c540fa81fb040e00fc1b1848d0c6e1a8454e85ba807f3e443ca8197091a1bc435586af050d00161e2837d076a11bc1f887230e521cbc3a78751196237641a1822508920fac0a28417000a00fc02082ff0bfe16fc1388f5b07421bcc24b85ac80030fc40008418823306c408c412787c2235208ec0a302a60f42063c0c7001e04740d0859702b104762ce858f033d03ae075891707c221fa075c3db07b2221a003c007165e017c51e409981661bc407b848d03022662028c04f1f161e5405983551d82029c1e78fad0ee205fc2d985b70be208c435a851903a21942003ca3d000e16040288043013200c4102855b02ed02660758099026e03ac04c8043040a156c6ab8f8b0406056c7818525023903ae2c08537040a156c02b835b0d8635c409340999c3e2c8a003ca3d02ce0144108809918ca001c0758c08800f02640bd8d5703e231940b3855b00623bac1ab8c410a72134446884d103de001c5a18e2b03ba2b8204cc0570086059c102855b1aae1b0c7c58c8b0406026446982050ab6010c7c58d4b02ce05740c281911f6e153c1cc89310312114c1dd81e50ce6136c48a829d126602dc06585c9091a23b433a828c8323156c102815d1aae010c7c5820302b60944361892d116e1544494819109e641ec472415d9aae010c7c5820302b607c4361851d0a9624b445b8929031213cc56f81b3164502666ab815500863e2c6a5803119b2057400f88d303be0a440c2854b01320c6405f902721250a4606484b28423015c7c68a3c8313010c01781779aae1b0c7c580631d22080a0b3c58700ae3e345ae41478be2146a028c051028e059c0d48a6482cf069c66b8290828f08440d3855b1da206b40c48d571f1a2b7c0a380311dd60d5c569853909a21b0c45a4147834e3b440bb4051947a06b42ad86c30086069c76881891f16355c6a5820502ce)))) (q (q (ReplayFast.packedGroup 6 0x1e54742803b0122031400b808300a20d5402383530ad602cc3b890090b6a1c2c0c280cb0b6207c40088b6d033a19441238b1101d2407c58c4021870214d2008c0a3009e1e54742803b0122031400b808300a20d5402383530ad602cc3b890090b6a1c2c1188399030a03241998ff90042032c06183ef08da069c2d880d50656004481386511d32073c6198bd702be2d0a056d06913b5011e04880170076031402883cf069216cc2dc80470475014638580b31d82325c1e7805120e1028e00b870b018a017c5198b0d160e36ec5854083802e024405d80b300be3c1c0fe87710f5a417200bc0c5002e020c0c881fd012202cc05d825b02c637c4044803b03960e5c1cc81ed1eb2141436b40839e0e01da023c04f1b160d4a00bc017017603143388091007602b404181cb1f220f4c06080a3008e2ab2051c0c1026e028a060cbe1014624745e340a381462aca056c0c5032200ec0e58bed008e2a6a048c04b01ee021200bc0170f2a01de02f905c802f03dc00b805d018a00ec059805f1b1601da00bc017033a024407b80bb018a19c401d80b304b63b3432780f3204e2c5424682a919a237bc4f34017812203dc02f80ad002e020c1cb900d00ba00ec06081a10be503060e5803b010e1e14110822303da0a1c1708f7e810703140c8401780be03dc06280b316ae020c0c880b301760314338803b00ba072c1cc8d150f0a06842f980170646027e08a8b14802f01740d085f30936060c0c08247037209ec4d1809f002e2c5204fcb2303622812048c0f7018a02cc02f8db700ee12344d4839b09ca027c1b1407780ba417468a8ffc807702ec059805f040e0e641cb8091018a033407b807700760304246805d1fea3e242968d1502e6417404fd00d06a5026606180cb05cd01de205819e8077033407b80c5017602441cc820701660264012848d0396100406e81d520ce00ec1189045013e04f412e894f0946035c58780e3156a01dc55940e381c601dc58a40e3838a2ef206ec0dd040e02ec04880c5013202cc1cc848d00ba34540e58b07009e031405d8091040e0d4c5e880d481bb02ec048805f0681035602f81950225026606680bb01220e5c1cc846d040e02cc02f870b06c6403474281f1013206141f7862101920d4c67e83330aa6154411c801f034e186c0108d8717ae2e6c3758bda81330e5c02f80bb01220d8c806870b019a03dc062839908da081c0598a3306e614b468a835317a20f3c12e85b301ae026426480f303b6156430d8def1616107c6d48756812b03a42a6809481330334062839903aa0262066c0bb0122063404240c1840e017c0cc9067087502ee0fc80f9011102467c8822b0176021407b80b300be096c0bf80c1019a0174296852f021200d4086801f012209f46878dc6819b030405d808501ee02cc7c8822b04b605fc4ad808703e203141cc820700be28cc24687711ed2069c0668a3301aa03747fb814481bb3fec01180750d9e1cbc84240d5967e3fdc5ea40cd81ba391c3958ca9019a048457440cd9b762aa2060c0bb010a03dc059825b02fe256c06283991c16076c060848c8177012c059825b02fe256c0c180bb0016388400980c504563e441cc820700be28cc24687710be208bc7b481f10106069c06a80cd06e60fbc204840b01ae343c28a8551099e186c20e80dd1f861b445ed87311e0a2f0a06ecadd15a62af45678ae30a4e412459040bb92b6060c00980c51f2204d41cc80b300ba1004731810901aa10b40418209045e0b5c81a40af973e2bf460440a3808e2faa00ac0a30086025c3c9802f1c7600546b380ef1e1e017c1af8715023a35641bb8ed105ca04c4775908906b60ee402180af00c6037468b80eb121e0f9c48d40af815e0a1414080bb01fa2da206ec04300c6220468b80ea81470e64585801515ea025c2368485162a0fcc51980271d32361c06e861f00362c4204bc01501da413c239802b1bde0cec3968d551a323f0467580c51605005600a80c5205500566fd80c505f2038c03781bb03ea028c62681ef02a603cc0bb80fb080e03541688e2501fe025c0fb83631c763f1c70883d100160054789825f119e2c420fbc9c516062c442cb8b1483eb06ec20380fb03e9038e0dd840701f6038c0fac2bf08d5038e0518c4d03ea038c54241f5837603ec20380d5040201620ddc0fb011105de58881bb1cd5054e20380fb09023c4413784651ade0afc298841102a605da0f7c2f9018a020207fc2d51b85031602b80c51f8e012c009840701f603fc05c81ef02fe0b320f7c18d1f8d03166ad8d5f018a313407380fb080e060c06a41a58c9206920dbcb0b161a35d402b4009836e00220ebc1d71b1905ee290859720462e6c7878d2f176e035c0bd41e5863e15420f0c1c712fd059e2c0816683bb0d5c51941d186fa37a47ab416d82da24e20e6c20b133507160db82fa82cf147c0b3415d87e20572065c30b019604020d0c5af17fd01461cd8f070f2a3b040288f170b6e01a2097c6570702013c3ca8e851f2203d40f8812f0f0209b20bac1750535067e2978184833302cc31f81d90cb20c9421d900b0a5e06641418d38832312341cc418da01a0e5a0c4c4870c7a0552084c52b0211060e02c80f906120222004c02b00ea02f436a86cf03e232a436c800901110606147831e82fb01fc217806c82f70a2c38941779a46) (q (ReplayFast.packedGroup 6 0x1c2c6ac8027005a02ec6978f0f01ae00845ea8bc306fa0f1401e8def1b690086013815d004102ee5cb8b9b1b762e72029c01f020a00447c88b11017e0594580839908da34bc7878cd701ae03640728121017600442cb8af501ae11b402981b702f610f4217803b1272373c06d8b04817f007c1cc846d072e04147c88b11006634bc7878cd701ae036407280bb0022165c57a80d708da014c0db817b087a10bc01d89391a2e26c44c9867d135d014e1f9805281772bd45e58b470a42189409c81b6806700cc58840b985964282019c02d160100865ea8625167d007e00f8021008600bc042807d1c5a052a010cb11023a2c3a00fc01f017600540a680111ba6028c1dc80b51bde12a44d0401f9e1e048405c8015072e0e648068087010a34bc66b8f0f006603bc06180bf030a007c095856b024a2c3c08b80208173335c0198043010a026c7c580511a5e035c05c8d590732040405f801f0256055c09280631a420a144d1905916ba11b45ef8001169902e67878d2f017203ba05dc0fb017601f4017814500210536021802f010a3e2c03d807d01363e92029c9e900a5052e7c5809b1aea04020a2cdd30146229a096c0271d31047e0a2806281f700440d78b10814b04b428380a2814306ac05081cd13c50286106820f131d026e12980a101360294031811f01f5039607280b881e703cc813888a8123024438a825a826f00d42b44049809200546ba80488193094412780c880cf00c409b813300cd0196021808680ab019c862806480a30774028403580aa00d2053c055014d028e02a80a280cb0194519406780ce28ca031c063146501ae0358a32828b061c519406180c228ca09bc18b146504ce1ad8a32805f00bc5194031806228ca021c0431465010602081fa826319d40b6412f8a6e068a091cf771895025e04b8010823706a408d40b981720642090c18304690476720801080cb010c03240678086019a031c04300c504167c68a32818f19d4063402da03e06d42578105194a00b42908d7d041a004208bc16b0021045613d80c082270dcc66681e50731043617e80fe80e7009c6a389db0d9e1b4c3978cff1b090026004807280b7002402d41078012048a07fc00907c503f6004877681f700240a640f980121502063c009018d03de0048c9081e300246b940eb80121b2a074c009166d038e004902c81bf002480c40818012020206ec009191503660048f2081ab00245d540cd80122cc2065c00901bd03260048202818b002419740c180120cc205ec00903d502ee00481e68167002459540a78012064a051c009032d026629c8fb309d1025e0df88a681130a14812407780120562026c04d029e021a02fc0091549013e2378aaa808f00241288255066100ee0b4803f0111008e0048b0302d62c3a010c01116222c3c4d18593160a285c798813280230024581400b83d20026034804700222bd401d8057072e081c02f8a330016008c1b180090042005c0c7808912b607c405e804f0a4e2ef2004c00b008e004457a803b03f2402c04481d901ea025c02780d900110086005804700222bd403b805700760e6423680b3040e017c519825b0096021c04281f101ea2c341fc82ad179200845cb4097808e015c01d839908da081c02f8a3306d6025c156852717c5011e02b80b300760e5c1cc820700223e4402340978076081c2938bc880ef015c059803b072e0e6410380110456011c01d8057045601da034c08300ad01467608c971d0a1e543108116809f004457a805f14662ed409c8b3e80771c44005c03b0016015a01dc04f040e00ec558400b801600ec588404f8076013c02b800b1621013e01d8a9700ae013c6ba8096809f015c1cb83990166004402f804f008e0d8a027c0571f222a3402b804f0e16004402f8a3315262acc57a83f908ea2ad2027c057009e3e445548aad00be28cc6dd8aaa809f013c0288a98809f015c1cb839901660044023c04f0f2a3a1402380f106a501465468aab0022017c5198051153e0724550405187e600f4293873d02962b9a005c19d00220e6400d8ded1c42076c041829d001603bc11a8273010a1c2c762817c808f33f468a81e500d100ee01d8099008d00ee028803a8133014402b8d75007700ec54940518076015c059801100be10f4028804f1e0e1e541a88017014e3b045e08355099e33f468a84e50b6217e404c870b07323c0423683ef01462bbc1e08af28147015c1aa8e8503e2017c1c0812f15e215ec8144099802210f402b80510f2a013c1a880a71d823c1c5e080691d09014601d8aa900a20fe402f81d11465014601d80111505011e04b803b80ae00ec1cb8011010606740288b191d3e011c0058351010a029c0438c2f00d22f0402f8a3316262bd45cd8107172d020e6ba801480d3402424e84d280a301440ce801100be28cc57a8b97173a148409c40518a6e004414e823507320e5c0ce80b3009e3e4478387951d0a0d4459180b5173e005c0538bc1047e402468a818520fe108c3858c11128100ee02b80511aea00ea028c0150075011e00881d700f900ee0da81050022407c81981f102c2021c11780890096286a00bc2531c09004602b80a3007602440628017010601441aa8e850f2a013c38580bb01661dc412d804706a640242b585b10b6a01a400882831a1a088435a818501321942008c0a3009e) (ReplayFast.packedGroup 6 0x2a12005c00b004e008c06b801d00e2045412b86ce804b00a4589815b161d008e005807900120064012800b003a2a140d380111c561b5436786d30df61cbc67f8b110e160e5c58a8597004600b2014c07b02290096008807f004a21f40d68a84804b009400e801100fe2a140d6888b0052230438580c5118a0ad45824029803a1c2c008807f150a06b46e788d507ce00f2012c01d00fe00940148035114e1c2c6e78053162a2354462869911a500d60058a85002200244638b110f561b3c397802380160074011835501860452014c00b003a01fc0148a850022009414e88c100b200d40878165012e013402980a701462314178824f050613b446a88f107d21a0c46688d90902132a01ac029004a222c460840f053a098c11987050dba038405b803505e2191c01b85f711aa0fa44668171048500de00e8037114e0a0c46a83e107d2232c4668481002e02a201bc8c50022085c4694035803a02fc13f88d507d20f841f388cd119623242408edd015100a643e8025801203ea00ec0090101006600480208017015c082800b00863e2c0328d750e1600fc66780f7013d002e0218f8b010a01940048021073212042438051026a00640788063003a00c40054019873201442408135090e010c04280090042007400580190062026c1a8401d801203ec43e88cb00da049a00cc0431f160024010800b001e0242009c043016a06f40188062801f00c408f4009801e0a7400d8a85011e004433a8057001e1924004839b072a006400e80251272028401d80291d82003c32480190cea015c1ca839b003a009449c8dcf00820a7400d81a500263d542fb80371efe16cc12a8213012600d421340139d82015c1cd800f0c92093c2f780c9008e022c00982c702ea0bac2168425075e104a023c24f00ae0e54007864902023eac02e854b018100de01b85f6807700a4760800f0c92006433a8057072a0e6c00e80251272010412982590bf617dc0d28037814e048a014c05707360e5400c801d00520f4c70d804b01ba022a014c0570082003c32480190cea0e541cd801d004a24e414e801b192e00a40d284d7026d00a6320905f0bf5007633a800f0c920524853809c8033015c1ca8675001e03ac00c801d05fa052406883fd079e3b0200ec057073600647d38675072a003c3248025027d006602b8675072a003c32485510ab239b41b9860f01b2388c09f4009811e0104008867500ae003c3248d75073200ec004852b05fa39fc7368149214e15c401480a51ba605ba004c08f008e015c6ba8041002219d4007864900ee00740d280ff002600dc17b805301fa002405c8018806f03fc01b86751aea00ec49c808d1b9e037c17582e901ae069c05581651601011e02b86751aea00ec007864904a20544023821312723d547c4401d80ae35d433a800f0c920072020c67500ae003c324810500ca35d41cb81dd010e010402380fc803b00740238086811f015c0078649011e03a42438154811f02540d680570312015c007864917de023c0a48e6d01a2128c35e8050812b016402b81ad001e19240478b650a4e07cc71581b30daa1b3c5d28ca91fa6077c1ef84c11d122bd42aa8ddf05123e2407383a680b31c2c02b401da01a0d44200810c801f015c08a800f016200748308184803b015c0588105008a121c0a4801d1b9e0164062800f0a3a0dcc06381f1019217dc6cf84bb01ae15640d38095019603e204ac01b02420252065c01119b2009c5428b130b1601d474d8a1c818f015c0588011008a121c00e80c5011b0e5c289808c8183094414181090a2d02c602c8057008a121c062843d001e021a050c5fb12920324050409d826224e418983111e86199c3d3852b05fa08f47364087872e00ec8068939010e429c06485fa80b3015c0228487162901161cc8056801f18f40628045001e18f402c801d192a032431e804500b2007464a8283011a032a02cc0391e8a05e40658317018e27bc2f4813a808b0e6404e842305fa10bc321863d030a0c84062854d008a3254128824f00b21154004409d8902015a022c63d193e0094022801d0c7a327c2a98643092210bc1cb812100ee403422a8350808b02741cc8178803b033c02b870b06aa00741cc8481026a0114321842308560c7c190854d0a2a0134086801313b101160a48105090203147a1893916ca04d42078121008a01bc79b80c0808b031449c8b4708da004429b8045044e066c08382170162039413a804d19b2029a083c8fb120623dc2ae8445088e0ab4627401d803a041c1aa81490225041e00e800f022e0d240834117801e044e4d68fb309d50076282852d1b7e044c0bc852d04de0074089c1130309030655a8bef01822f2a08acd75161901ee7e086d50ef606b42c08eaf0c36147c4ed83b10d9e3f4c03d8af5090e3dfc58a812f160903be5ed8bd502b64212061cf57160d01ee01581670702387202dc087010a00bc03d807d00b6026c17e80c306a1039655a84871555036e1da803d950a06b401e40c1870201ca036c0fb004205a43c785f30bf60a0c13f8f5f0baa3d1412780171efe02f402c806d027a2d0c5a38b9f139626f433e89c8817f0bdc06040bb9f163eb4042405385ee0452003c00718cd00061da8a9300022a3201ec9db150900b610d8c6303e200dc04340218102007e00f839908da04147c88b1100a6))) (q (q (ReplayFast.packedGroup 5 0xe401f8a8519b2006c0088037010e01142368b0d1c8e1cac370802707e205746c38b010586059408c401f806a015a005c01f0015019e033805680a3014402b409d83ba015a027c13300ad0026004804e8137041402b40998012416204bc15b00ad02567698056812700241224003803e000a048c00909a9023e00480ae811b002455b408b80120702043cd5900ad005600a80e881070024071408180120ee203fc00901d901f600f88f480f7007c47e4079803e231203bc01f13c901c60048bda80df002400a8ae480db00540048c6a80bb0024555405980120352029c01f13c1012e00f821c8093007c10c4047803e087a020c0150012311201ec009178500ee1aa8056806f015c01b839880730024037803d0021006600c800901f602b2017c0431f1602440114007801207c4017800702061c5418d402f801203ec7188c64804b18ec2f3402380863e2c07f80f11d22018a00fc057003e0a7401180251509008e0048023002206b471586cf0e5e020c00f802f007209a40774039835a38ac36987270daa1dec3678083053a00e428f81e113d612b42528e47001200545ea838107ee0fd439c4039802a00240d68e2b0daa32a41348bdd17b2050c78e8b9a805f00540048011004606b471586d30e4e007c5878cb71f3a1af42518e4717ba2f641328b9a8047004400f8023005e0e5c01ac105008602140ee8035013200245898def07722c3c5068b06806b00240fd8241091a18fc7748e6c805f00240118011005600bc099803517b239245eb403598260042017cb1100860214032802f160200c402a402f804601940f885210365008e00f8a85005e008c03e4005800a02ca00fc01100ae002401a8029073200ec01e800908da007c66c8041008e00e45ed40478012009c01c8b9b02ca3f4408d86ef09561ccc5eb8f571f222f0a020c041006e011c24282611739011e00a80091e362f72020c01517de12145f1403987e200e201dc03b001200f66f7803c807700a401a839908da00ec01fc009161500ee01082fd07de00e6013812d057a361a01bc0090106123201ac009005200d400c806f01a602f40794035819e015c014802d006a010c0ee808501ea00dc0248aa9076a2ab42738753089500de00a81050086016c66c8d5920e900d600a800900862f740948aab1ab2041402d402d8012070c5854029802a002401c8b47176e00a40128aa71ab20e5c59f81dd000a2ed2014c02500122edc1348aa6804b006c01040158012015c00a800900ae19d40c8402383c6008200ec009209d002e0e38110801300245888009001600660108a848017002c008801d1ece0092005c00b0032) (ReplayFast.packedGroup 4 0x22a005c019002a00dc013800900060004003804f012a007474986d50df6321c00d806a800f00140008007001a002c1da808f0709002e4ed8000800f002400080110006001400a802b00160034007808d00ea1b5465480311a3a001c0348016801f3524000400d800a03ea005c00516210006034800900022a4a004c005004100060048003002a024c005809d0002013c040800d114a01f2006c003000a003c031800d0062004c0e9400f802a000c002804d0de2003c13d80b5142a01da000c05d003a0002005c037002a000c005808100a627dc35888a513f601ac49e804d04f60f8405d89f4800b033c01a800500b2000c00f802d0051001601b8003006a026c0288087007200140664039801600dc001809b010e016c06d40358016000c01b809b010e016c02f80db00b9009e0f880108033002c7c5401580160212008c00300c9002e02180038022006429b8021000600647718a848007009c54280110006006400581c70132276a001c003004e2a12001c0110032071c0018035007a025c03880190b0200ec64b84dd1d821eac0f086d509461bec023804b02c207c40a387a71f5a0c1403d4003804e00d400c8015008201bc04b806d0b02000a01ac1b7003214dc010801106fa2a140d68072804f006429b80208037058402440198032)) (q (ReplayFast.packedGroup 2 0x1c0048005002200dc005810b010200c402a809d026a082409280bd004a18bc2dd86b501221aea000c011002a000c000800b00623a44812827700aa018400690430281002e0028032800f000c0048007009e0074040807f0016020c4b6400b800600240028001000e019c015801d1d261b4c393800b1a36) (ReplayFast.packedGroup 1 0x6002c01880050002047a002c011000e000c0174001802a0044001800d001600c47488089204a229413b8023000201e400a800300d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22972 : (runProg 6 (evenMask 217) (s22972,get4 s22972 0) p22972).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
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
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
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
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  intro h8 h10 h16 h21 h34 h36 h38 h44 h71 h72 h74 h80 h85 h98 h102 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6173 u10 10) u16 16) u74 74) u80 80)
  have u89 := (R (R (R (R Z6174 u10 10) u16 16) u74 74) u80 80)
  have u59 := (R (R (R (R Z6175 u10 10) u16 16) u74 74) u80 80)
  have u123 := (R (R (R (R Z6176 u10 10) u16 16) u74 74) u80 80)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s22972 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4292,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z1194 71),(R (R Z5779 u36 36) u120 120),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u101 Z2311 101),Z7520,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u57 Z3112 57)⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z4743 u8 8) u72 72),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u91 Z1428 91),Z6873,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2463,Z3270⟩,⟨⟨(R Z773 u80 80),(R (R Z4857 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1580 91),(R (R (R (R Z7188 u10 10) u16 16) u74 74) u80 80),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2665,Z3566⟩,⟨⟨Z1026,(R Z5189 u120 120),Z1026,Z1026⟩,⟨(R u37 Z1972 37),Z7349,(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2863,Z3822⟩⟩,⟨⟨⟨Z35,(R Z4456 u120 120),Z35,Z35⟩,⟨Z1228,(R Z5869 u120 120),Z1228,Z1228⟩,⟨Z2356,Z7673,Z2356,Z2356⟩,Z3173⟩,⟨⟨(R u91 Z550 91),(R (R Z4765 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1502,Z6928,Z1502,Z1502⟩,Z2537,Z3293⟩,⟨⟨Z913,(R (R (R Z4885 u8 8) u72 72) u120 120),Z913,Z913⟩,⟨Z1641,(R (R Z7210 u10 10) u74 74),Z1641,Z1641⟩,(R u37 (R u21 Z2710 21) 37),Z3620⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z5384,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R Z2086 u33 33),(R (R Z7408 u16 16) u80 80),(R Z2086 u33 33),(R Z2086 u33 33)⟩,Z2879,Z3862⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4564 u36 36),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1355 u89 89),(R (R Z6760 u10 10) u74 74),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2388,Z7784,Z2388,Z2388⟩,Z3200⟩,⟨⟨Z647,(R (R Z4800 u8 8) u72 72),Z647,Z647⟩,⟨Z1518,Z6955,Z1518,Z1518⟩,Z2585,Z3339⟩,⟨⟨Z933,Z5022,Z933,Z933⟩,⟨Z1765,(R (R Z7244 u10 10) u74 74),Z1765,Z1765⟩,Z2771,Z3668⟩,⟨⟨Z1108,(R Z5464 u36 36),Z1108,Z1108⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R Z7453 u16 16) u80 80),(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,(R u57 Z2948 57),(R (R Z3988 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,(R Z4680 u120 120),Z187,Z187⟩,⟨(R u27 Z1396 27),Z6795,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2427,Z7835,Z2427,Z2427⟩,Z3245⟩,⟨⟨(R (R Z694 u10 10) u16 16),(R (R Z4827 u8 8) u72 72),(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨Z1544,Z7024,Z1544,Z1544⟩,Z2639,Z3495⟩,⟨⟨Z989,Z5116,Z989,Z989⟩,⟨(R Z1867 u98 98),(R (R Z7281 u10 10) u74 74),(R Z1867 u98 98),(R Z1867 u98 98)⟩,Z2815,Z3756⟩,⟨⟨Z1140,(R Z5708 u36 36),Z1140,Z1140⟩,⟨(R u44 Z2233 44),(R (R Z7480 u16 16) u80 80),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z2980 121),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4308,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1205,Z5793,Z1205,Z1205⟩,⟨(R u101 Z2320 101),Z7554,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3136 121)⟩,⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),(R (R Z4752 u8 8) u72 72),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103)⟩,⟨Z1447,(R (R Z6905 u10 10) u74 74),Z1447,Z1447⟩,(R Z2482 u108 108),Z3274⟩,⟨⟨(R u65 Z859 65),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1590 91),(R (R (R (R Z7194 u10 10) u16 16) u74 74) u80 80),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2681,Z3572⟩,⟨⟨Z1030,(R Z5348 u120 120),Z1030,Z1030⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z7367,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,Z2867,Z3828⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4472,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1249 u120 120),Z6719,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2365,Z7682,Z2365,Z2365⟩,Z3181⟩,⟨⟨(R u91 Z558 91),(R (R Z4785 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1506,(R (R Z6937 u16 16) u80 80),Z1506,Z1506⟩,(R u34 Z2553 34),Z3300⟩,⟨⟨Z920,(R (R (R Z4890 u8 8) u72 72) u120 120),Z920,Z920⟩,⟨(R Z1653 u80 80),(R (R Z7227 u10 10) u74 74),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u37 (R u21 Z2720 21) 37),Z3637⟩,⟨⟨(R u21 Z1096 21),(R Z5408 u120 120),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u121 Z2102 121),(R (R Z7426 u16 16) u80 80),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z2915 57),Z3873⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4592,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u27 Z1364 27),Z6775,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2403,Z7791,Z2403,Z2403⟩,Z3204⟩,⟨⟨Z657,(R (R Z4804 u8 8) u72 72),Z657,Z657⟩,⟨Z1527,Z6978,Z1527,Z1527⟩,(R Z2591 u98 98),Z3353⟩,⟨⟨(R u27 Z945 27),Z5039,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1799,(R (R Z7257 u10 10) u74 74),Z1799,Z1799⟩,Z2784,Z3691⟩,⟨⟨Z1112,Z5497,Z1112,Z1112⟩,⟨Z2211,(R (R Z7459 u16 16) u80 80),Z2211,Z2211⟩,(R u57 Z2952 57),(R (R Z4004 u8 8) u72 72)⟩⟩,⟨⟨⟨Z191,(R Z4696 u120 120),Z191,Z191⟩,⟨(R u27 Z1400 27),Z6821,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2433 u103 103),Z7839,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3257⟩,⟨⟨Z717,(R (R Z4838 u8 8) u72 72),Z717,Z717⟩,⟨Z1548,Z7029,Z1548,Z1548⟩,(R Z2645 u123 123),Z3512⟩,⟨⟨Z1005,Z5136,Z1005,Z1005⟩,⟨(R u37 Z1880 37),(R (R Z7289 u10 10) u74 74),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2831,Z3780⟩,⟨⟨(R Z1144 u85 85),Z5723,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u44 Z2242 44),(R (R Z7485 u16 16) u80 80),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u44 Z3069 44),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4348,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1212,(R Z5813 u120 120),Z1212,Z1212⟩,⟨Z2341,Z7566,Z2341,Z2341⟩,(R u121 Z3143 121)⟩,⟨⟨(R u65 Z450 65),(R (R Z4757 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1489,(R (R Z6911 u10 10) u74 74),Z1489,Z1489⟩,(R (R Z2486 u80 80) u108 108),Z3278⟩,⟨⟨Z894,(R (R Z4869 u8 8) u72 72),Z894,Z894⟩,⟨(R u91 Z1597 91),(R (R (R (R Z7199 u10 10) u16 16) u74 74) u80 80),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2689,Z3598⟩,⟨⟨Z1034,Z5367,Z1034,Z1034⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z7397,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,Z2871,Z3835⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4524,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1253 u72 72) u120 120),Z6730,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2374,Z7719,Z2374,Z2374⟩,Z3192⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z4792 u8 8) u72 72),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1510,(R (R Z6943 u16 16) u80 80),Z1510,Z1510⟩,(R u34 Z2561 34),Z3309⟩,⟨⟨Z925,(R (R (R Z4899 u8 8) u72 72) u120 120),Z925,Z925⟩,⟨(R Z1657 u80 80),(R (R Z7233 u10 10) u74 74),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u101 Z2738 101),Z3644⟩,⟨⟨(R u21 Z1100 21),(R Z5414 u120 120),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2117,(R (R Z7431 u16 16) u80 80),Z2117,Z2117⟩,(R u121 Z2932 121),Z3880⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4616,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1380 91),(R (R Z6784 u16 16) u80 80),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2411,Z7803,Z2411,Z2411⟩,Z3209⟩,⟨⟨(R Z668 u69 69),(R (R Z4808 u8 8) u72 72),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1534,Z6988,Z1534,Z1534⟩,Z2600,Z3373⟩,⟨⟨(R u91 Z970 91),(R Z5084 u120 120),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1814 u103 103),(R (R Z7266 u10 10) u74 74),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R (R Z2800 u102 102) u120 120),Z3729⟩,⟨⟨Z1132,Z5587,Z1132,Z1132⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z7465 u16 16) u80 80),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,(R u57 Z2956 57),(R (R Z4020 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z4712 u120 120),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1404 27),Z6833,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2437,(R Z3262 u123 123)⟩,⟨⟨(R Z722 u74 74),(R (R Z4847 u8 8) u72 72),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1552,Z7033,Z1552,Z1552⟩,Z2649,Z3522⟩,⟨⟨Z1013,Z5160,Z1013,Z1013⟩,⟨(R u101 Z1899 101),(R (R Z7301 u16 16) u80 80),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R (R Z2853 u103 103) u120 120),Z3799⟩,⟨⟨Z1148,(R Z5748 u120 120),Z1148,Z1148⟩,⟨(R u37 Z2278 37),Z7501,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3096,Z4144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4424,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1222 u8 8),Z5854,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2351 u38 38),Z7657,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3155⟩,⟨⟨(R u91 Z541 91),(R (R Z4761 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R Z6915 u10 10) u74 74),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,(R u121 Z2516 121),Z3282⟩,⟨⟨Z904,(R (R Z4876 u8 8) u72 72),Z904,Z904⟩,⟨(R Z1627 u16 16),(R (R Z7204 u10 10) u74 74),(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R Z2698 u120 120),Z3614⟩,⟨⟨Z1039,(R Z5377 u36 36),Z1039,Z1039⟩,⟨(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R Z7403 u16 16) u80 80),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120)⟩,Z2875,Z3858⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4544,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1331 u10 10) u25 25),(R (R Z6753 u10 10) u74 74),(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨(R Z2380 u102 102),Z7774,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3196⟩,⟨⟨(R Z639 u5 5),(R (R Z4796 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1514,Z6948,Z1514,Z1514⟩,Z2574,(R Z3315 u120 120)⟩,⟨⟨Z929,(R (R Z4903 u8 8) u72 72),Z929,Z929⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7239 u10 10) u74 74),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2754,Z3661⟩,⟨⟨(R u21 Z1104 21),Z5443,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R Z7440 u16 16) u80 80),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,(R u121 Z2942 121),Z3886⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4660 u120 120),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z1390 91),(R (R Z6789 u16 16) u80 80),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2418,Z7811,Z2418,Z2418⟩,Z3220⟩,⟨⟨Z679,(R (R Z4812 u8 8) u72 72),Z679,Z679⟩,⟨Z1539,Z7010,Z1539,Z1539⟩,Z2626,Z3441⟩,⟨⟨(R u91 Z979 91),Z5091,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1854,(R (R Z7271 u10 10) u74 74),Z1854,Z1854⟩,(R (R Z2805 u102 102) u120 120),Z3746⟩,⟨⟨Z1136,(R Z5628 u120 120),Z1136,Z1136⟩,⟨(R u44 Z2226 44),(R (R Z7476 u16 16) u80 80),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z2976 121),(R (R (R Z4036 u8 8) u72 72) u120 120)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4732,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u91 Z1424 91),Z6852,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u44 Z2446 44),Z3266⟩,⟨⟨(R u71 Z764 71),(R (R Z4852 u8 8) u72 72),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u27 Z1560 27),(R (R Z7177 u10 10) u74 74),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2656,Z3546⟩,⟨⟨Z1018,Z5177,Z1018,Z1018⟩,⟨(R u37 Z1960 37),Z7314,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R Z2858 u103 103),Z3814⟩,⟨⟨(R u71 Z1182 71),(R (R Z5757 u36 36) u120 120),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u37 Z2291 37),Z7509,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R (R Z3102 u108 108) u123 123),(R Z4240 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4296,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1196 u85 85),(R Z5780 u36 36),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z2313 101),Z7533,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u71 Z343 71),(R (R Z4744 u8 8) u72 72),(R u71 Z343 71),(R u71 Z343 71)⟩,⟨(R u91 Z1429 91),(R (R Z6901 u10 10) u74 74),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2464,Z3271⟩,⟨⟨Z830,(R (R Z4858 u8 8) u72 72),Z830,Z830⟩,⟨(R u91 Z1584 91),(R (R (R (R Z7190 u10 10) u16 16) u74 74) u80 80),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2672 u36 36),Z3568⟩,⟨⟨Z1027,Z5190,Z1027,Z1027⟩,⟨Z2011,Z7364,Z2011,Z2011⟩,Z2864,Z3823⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4460,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1229,(R Z5870 u120 120),Z1229,Z1229⟩,⟨Z2358,Z7674,Z2358,Z2358⟩,Z3174⟩,⟨⟨(R u91 Z554 91),(R (R Z4766 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1503,(R (R Z6932 u16 16) u80 80),Z1503,Z1503⟩,Z2541,Z3294⟩,⟨⟨Z914,(R (R Z4886 u8 8) u72 72),Z914,Z914⟩,⟨Z1643,(R (R Z7211 u10 10) u74 74),Z1643,Z1643⟩,(R u37 Z2712 37),Z3632⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z5403,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u121 Z2093 121),(R (R Z7409 u16 16) u80 80),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2880,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4576 u36 36) u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1356 u74 74) u89 89),Z6767,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2392,Z7785,Z2392,Z2392⟩,Z3201⟩,⟨⟨Z648,(R (R Z4801 u8 8) u72 72),Z648,Z648⟩,⟨Z1519,Z6956,Z1519,Z1519⟩,(R Z2588 u98 98),Z3341⟩,⟨⟨Z934,Z5026,Z934,Z934⟩,⟨(R (R Z1786 u33 33) u36 36),(R (R Z7245 u10 10) u74 74),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,(R Z2776 u38 38),Z3670⟩,⟨⟨Z1109,(R Z5467 u36 36),Z1109,Z1109⟩,⟨Z2170,(R (R Z7455 u16 16) u80 80),Z2170,Z2170⟩,(R u57 Z2949 57),(R (R Z3992 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4684,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u27 Z1397 27),Z6798,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2429 u103 103),Z7836,(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3246⟩,⟨⟨Z705,(R (R Z4831 u8 8) u72 72),Z705,Z705⟩,⟨Z1545,Z7025,Z1545,Z1545⟩,(R Z2641 u123 123),Z3508⟩,⟨⟨Z995,Z5125,Z995,Z995⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R Z7282 u10 10) u74 74),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,Z2827,Z3763⟩,⟨⟨Z1141,(R (R Z5713 u36 36) u120 120),Z1141,Z1141⟩,⟨(R u44 Z2235 44),(R (R Z7481 u16 16) u80 80),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u121 Z2981 121),(R Z4084 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4312,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1206,Z5799,Z1206,Z1206⟩,⟨(R u101 Z2322 101),Z7555,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3137 121)⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R Z4753 u8 8) u72 72),(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R u21 Z1455 21),(R (R Z6906 u10 10) u74 74),(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R (R Z2483 u80 80) u108 108),Z3275⟩,⟨⟨(R u65 Z866 65),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1591 91),(R (R (R (R Z7196 u10 10) u16 16) u74 74) u80 80),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2683,Z3574⟩,⟨⟨Z1031,(R Z5353 u36 36),Z1031,Z1031⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z7383,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,Z2868,Z3829⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R Z4500 u120 120),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R (R Z1250 u72 72) u120 120),Z6722,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2367,Z7683,Z2367,Z2367⟩,Z3186⟩,⟨⟨(R u44 Z574 44),(R (R Z4787 u8 8) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1507,(R (R Z6940 u16 16) u80 80),Z1507,Z1507⟩,(R u34 Z2557 34),Z3302⟩,⟨⟨Z921,(R (R Z4891 u8 8) u72 72),Z921,Z921⟩,⟨Z1654,(R (R Z7229 u10 10) u74 74),Z1654,Z1654⟩,(R u101 Z2729 101),Z3639⟩,⟨⟨(R u21 Z1097 21),Z5409,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u121 Z2106 121),(R (R Z7428 u16 16) u80 80),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z2923 57),Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4596,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u27 Z1371 27),(R (R Z6779 u16 16) u80 80),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2404,Z7794,Z2404,Z2404⟩,Z3206⟩,⟨⟨Z660,(R (R Z4805 u8 8) u72 72),Z660,Z660⟩,⟨Z1528,Z6979,Z1528,Z1528⟩,(R Z2592 u98 98),Z3355⟩,⟨⟨(R u27 Z954 27),(R Z5078 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1801,(R (R Z7259 u10 10) u74 74),Z1801,Z1801⟩,Z2786,Z3694⟩,⟨⟨Z1113,Z5498,Z1113,Z1113⟩,⟨Z2214,(R (R Z7460 u16 16) u80 80),Z2214,Z2214⟩,(R u57 Z2953 57),(R (R Z4008 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4700,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u27 Z1401 27),Z6823,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2434 u103 103),Z7842,(R Z2434 u103 103),(R Z2434 u103 103)⟩,(R Z3258 u123 123)⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R (R Z4842 u8 8) u72 72),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨Z1549,Z7030,Z1549,Z1549⟩,(R Z2646 u123 123),Z3517⟩,⟨⟨Z1008,Z5146,Z1008,Z1008⟩,⟨(R u37 Z1885 37),(R (R Z7290 u10 10) u74 74),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2845,Z3784⟩,⟨⟨(R Z1145 u85 85),Z5724,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R (R Z7486 u16 16) u80 80),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,(R Z3074 u59 59),(R Z4108 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4356 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1214,Z5816,Z1214,Z1214⟩,⟨Z2342,Z7640,Z2342,Z2342⟩,(R u121 Z3144 121)⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R (R (R Z4758 u8 8) u36 36) u72 72),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R Z6912 u10 10) u74 74),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,(R (R Z2487 u80 80) u108 108),Z3279⟩,⟨⟨Z896,(R (R Z4870 u8 8) u72 72),Z896,Z896⟩,⟨(R u91 Z1598 91),(R (R (R (R Z7200 u10 10) u16 16) u74 74) u80 80),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2693,Z3602⟩,⟨⟨Z1036,(R Z5369 u120 120),Z1036,Z1036⟩,⟨(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R Z7399 u16 16) u80 80),(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R (R Z2058 u102 102) u103 103) u120 120)⟩,Z2872,Z3839⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4532,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1328 u10 10) u25 25),(R (R (R (R Z6749 u10 10) u16 16) u74 74) u80 80),(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨(R Z2376 u102 102),Z7721,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3193⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4793 u8 8) u72 72),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1511,(R (R Z6944 u16 16) u80 80),Z1511,Z1511⟩,Z2563,(R Z3311 u120 120)⟩,⟨⟨Z926,(R (R (R Z4900 u8 8) u72 72) u120 120),Z926,Z926⟩,⟨(R Z1658 u80 80),(R (R Z7234 u10 10) u74 74),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u101 Z2740 101),Z3645⟩,⟨⟨(R u21 Z1101 21),Z5431,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u44 (R u34 Z2119 34) 44),(R (R Z7432 u16 16) u80 80),(R u44 (R u34 Z2119 34) 44),(R u44 (R u34 Z2119 34) 44)⟩,(R u121 Z2933 121),Z3881⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4632,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1381 91),(R (R Z6785 u16 16) u80 80),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2412,Z7804,Z2412,Z2412⟩,Z3210⟩,⟨⟨(R Z669 u69 69),(R (R (R Z4809 u8 8) u72 72) u120 120),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1535,Z7003,Z1535,Z1535⟩,(R Z2616 u59 59),Z3375⟩,⟨⟨(R u91 Z971 91),Z5085,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1817 u103 103),(R (R Z7267 u10 10) u74 74),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R (R Z2802 u102 102) u120 120),Z3742⟩,⟨⟨Z1133,Z5596,Z1133,Z1133⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z7467 u16 16) u80 80),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,(R u121 Z2973 121),(R (R Z4024 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z4716 u120 120),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1421 91),Z6835,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u44 Z2440 44),(R Z3263 u123 123)⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R (R (R Z4849 u8 8) u36 36) u72 72),(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨(R u27 Z1554 27),Z7036,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2651,Z3524⟩,⟨⟨Z1014,(R Z5174 u120 120),Z1014,Z1014⟩,⟨(R u101 Z1901 101),(R (R Z7303 u16 16) u80 80),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R (R Z2855 u103 103) u120 120),Z3810⟩,⟨⟨(R u21 Z1152 21),Z5750,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z2285 37),Z7504,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R (R Z3099 u108 108) u123 123),(R Z4176 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4428,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1224 u8 8),(R Z5857 u120 120),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2353 u38 38),Z7663,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3158⟩,⟨⟨(R u91 Z544 91),(R (R Z4762 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z6916 u10 10) u74 74),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,(R u121 Z2519 121),Z3283⟩,⟨⟨Z906,(R (R Z4880 u8 8) u72 72),Z906,Z906⟩,⟨Z1628,(R (R Z7206 u10 10) u74 74),Z1628,Z1628⟩,(R Z2699 u120 120),Z3615⟩,⟨⟨Z1040,(R (R Z5378 u36 36) u120 120),Z1040,Z1040⟩,⟨(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R Z7405 u16 16) u80 80),(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R (R Z2062 u72 72) u103 103) u120 120)⟩,Z2876,Z3859⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4548,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1344,(R (R Z6755 u10 10) u74 74),Z1344,Z1344⟩,⟨(R Z2381 u102 102),Z7775,(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3197⟩,⟨⟨(R Z642 u5 5),(R (R Z4797 u8 8) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1515,Z6950,Z1515,Z1515⟩,Z2578,(R Z3316 u120 120)⟩,⟨⟨Z930,Z4988,Z930,Z930⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R Z7240 u10 10) u74 74),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38)⟩,Z2764,Z3663⟩,⟨⟨(R u21 Z1105 21),Z5452,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R Z2166 u74 74) u108 108),(R (R Z7441 u16 16) u80 80),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z3976 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4664,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z6790 u16 16) u80 80),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2420,Z7812,Z2420,Z2420⟩,(R Z3233 u59 59)⟩,⟨⟨Z680,(R (R Z4815 u8 8) u72 72),Z680,Z680⟩,⟨Z1540,Z7012,Z1540,Z1540⟩,Z2627,Z3446⟩,⟨⟨(R u91 Z980 91),Z5093,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1863,(R (R Z7278 u10 10) u74 74),Z1863,Z1863⟩,Z2806,Z3747⟩,⟨⟨Z1137,(R Z5639 u120 120),Z1137,Z1137⟩,⟨(R u44 Z2227 44),(R (R Z7477 u16 16) u80 80),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z2977 121),(R (R Z4040 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z4733 u8 8) u72 72),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u91 Z1425 91),Z6859,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u44 Z2447 44),Z3267⟩,⟨⟨(R u71 Z765 71),(R (R Z4854 u8 8) u72 72),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u27 Z1566 27),(R (R Z7184 u10 10) u74 74),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2658,Z3550⟩,⟨⟨Z1019,(R Z5183 u120 120),Z1019,Z1019⟩,⟨(R u37 Z1961 37),Z7315,(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2860,Z3816⟩,⟨⟨Z1183,(R Z5758 u36 36),Z1183,Z1183⟩,⟨(R u101 Z2304 101),Z7513,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R (R Z3103 u108 108) u123 123),Z4256⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4300 u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1201,(R (R Z5783 u36 36) u120 120),Z1201,Z1201⟩,⟨(R u101 Z2316 101),Z7540,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 Z3118 57)⟩,⟨⟨(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),(R (R (R Z4747 u8 8) u72 72) u120 120),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103)⟩,⟨(R u91 Z1430 91),(R (R (R (R Z6902 u10 10) u16 16) u74 74) u80 80),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2469,Z3272⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1585 91),(R (R (R (R Z7191 u10 10) u16 16) u74 74) u80 80),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2676,Z3569⟩,⟨⟨Z1028,Z5316,Z1028,Z1028⟩,⟨Z2019,Z7365,Z2019,Z2019⟩,Z2865,Z3824⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4464,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1232,(R Z5871 u120 120),Z1232,Z1232⟩,⟨Z2359,Z7678,Z2359,Z2359⟩,Z3178⟩,⟨⟨(R u91 Z555 91),(R (R Z4767 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1504,(R (R Z6934 u16 16) u80 80),Z1504,Z1504⟩,(R u34 Z2547 34),Z3296⟩,⟨⟨Z916,(R (R Z4887 u8 8) u72 72),Z916,Z916⟩,⟨Z1647,(R (R Z7212 u10 10) u74 74),Z1647,Z1647⟩,(R u37 Z2714 37),Z3633⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R Z5404 u120 120),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u121 Z2096 121),(R (R Z7410 u16 16) u80 80),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2884,Z3866⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4584 u36 36),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1357 u74 74) u89 89),Z6770,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2394,Z7786,Z2394,Z2394⟩,Z3202⟩,⟨⟨Z650,(R (R Z4802 u8 8) u72 72),Z650,Z650⟩,⟨Z1520,Z6974,Z1520,Z1520⟩,Z2589,Z3351⟩,⟨⟨Z935,Z5029,Z935,Z935⟩,⟨(R (R Z1787 u33 33) u36 36),(R (R Z7246 u10 10) u74 74),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,(R Z2777 u38 38),Z3689⟩,⟨⟨Z1110,(R (R Z5469 u36 36) u120 120),Z1110,Z1110⟩,⟨(R u44 Z2175 44),(R (R Z7456 u16 16) u80 80),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u57 Z2950 57),(R (R Z3996 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4688,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u27 Z1398 27),Z6800,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2430 u103 103),Z7837,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3251⟩,⟨⟨Z706,(R (R (R Z4834 u8 8) u72 72) u120 120),Z706,Z706⟩,⟨Z1546,Z7026,Z1546,Z1546⟩,(R Z2642 u123 123),Z3509⟩,⟨⟨Z1001,Z5127,Z1001,Z1001⟩,⟨(R (R Z1870 u98 98) u108 108),(R (R Z7286 u10 10) u74 74),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,Z2829,Z3775⟩,⟨⟨(R Z1142 u85 85),Z5719,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u44 Z2236 44),(R (R Z7483 u16 16) u80 80),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u121 Z2982 121),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4320,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1208,(R Z5807 u120 120),Z1208,Z1208⟩,⟨Z2325,Z7556,Z2325,Z2325⟩,(R u121 Z3138 121)⟩,⟨⟨(R u65 Z443 65),(R (R Z4755 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1470 u25 25),(R (R Z6908 u10 10) u74 74),(R Z1470 u25 25),(R Z1470 u25 25)⟩,(R (R Z2484 u80 80) u108 108),Z3276⟩,⟨⟨(R (R Z878 u85 85) u89 89),(R (R (R Z4867 u8 8) u36 36) u72 72),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u91 Z1592 91),(R (R (R (R Z7197 u10 10) u16 16) u74 74) u80 80),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2687,Z3579⟩,⟨⟨Z1032,(R Z5359 u120 120),Z1032,Z1032⟩,⟨(R (R Z2035 u8 8) u38 38),Z7384,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,Z2869,Z3830⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z4512,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R (R Z1251 u72 72) u120 120),Z6723,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2368,Z7701,Z2368,Z2368⟩,Z3187⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),(R (R Z4788 u8 8) u72 72),(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨Z1508,(R (R Z6941 u16 16) u80 80),Z1508,Z1508⟩,(R u34 Z2558 34),Z3303⟩,⟨⟨Z922,(R (R (R Z4894 u8 8) u72 72) u120 120),Z922,Z922⟩,⟨(R Z1655 u80 80),(R (R Z7230 u10 10) u74 74),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u101 Z2732 101),Z3641⟩,⟨⟨(R u21 Z1098 21),(R Z5412 u120 120),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u121 Z2109 121),(R (R Z7429 u16 16) u80 80),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4608 u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z6781 u16 16) u80 80),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2406,Z7795,Z2406,Z2406⟩,Z3207⟩,⟨⟨(R Z665 u69 69),(R (R Z4806 u8 8) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1529,Z6983,Z1529,Z1529⟩,(R Z2593 u98 98),Z3359⟩,⟨⟨(R u91 Z964 91),Z5081,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1812 u103 103),(R (R Z7261 u10 10) u74 74),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2788,Z3696⟩,⟨⟨Z1114,(R Z5532 u36 36),Z1114,Z1114⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z7462 u16 16) u80 80),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,(R u57 Z2954 57),(R (R (R Z4012 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R Z193 u72 72),Z4704,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u27 Z1402 27),Z6825,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2435,Z7843,Z2435,Z2435⟩,(R Z3259 u123 123)⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R (R (R Z4845 u8 8) u72 72) u120 120),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨Z1550,Z7031,Z1550,Z1550⟩,Z2647,Z3519⟩,⟨⟨Z1011,(R Z5148 u36 36),Z1011,Z1011⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R Z7293 u16 16) u80 80),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,Z2847,Z3786⟩,⟨⟨(R Z1146 u85 85),(R Z5728 u120 120),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z7487 u16 16) u80 80),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,Z3089,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4364,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1216,Z5820,Z1216,Z1216⟩,⟨Z2348,Z7654,Z2348,Z2348⟩,(R u121 Z3149 121)⟩,⟨⟨(R u27 Z518 27),(R (R Z4759 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z6913 u10 10) u74 74),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,(R u57 Z2490 57),Z3280⟩,⟨⟨Z898,(R (R (R Z4872 u8 8) u72 72) u120 120),Z898,Z898⟩,⟨Z1606,(R (R (R (R Z7201 u10 10) u16 16) u74 74) u80 80),Z1606,Z1606⟩,(R Z2695 u120 120),Z3603⟩,⟨⟨Z1037,(R Z5373 u36 36),Z1037,Z1037⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R Z7400 u16 16) u80 80),(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,Z2873,Z3841⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z4536,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R Z1329 u25 25),(R (R Z6750 u10 10) u74 74),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R Z2377 u102 102),Z7728,(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3194⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),(R (R Z4794 u8 8) u72 72),(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨Z1512,(R (R Z6945 u16 16) u80 80),Z1512,Z1512⟩,Z2568,(R Z3312 u120 120)⟩,⟨⟨Z927,(R (R Z4901 u8 8) u72 72),Z927,Z927⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7236 u10 10) u74 74),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R Z2748 u85 85),Z3647⟩,⟨⟨(R u21 Z1102 21),Z5432,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u44 (R u34 Z2128 34) 44),(R (R Z7435 u16 16) u80 80),(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,(R u121 Z2939 121),Z3883⟩⟩,⟨⟨⟨Z141,(R Z4636 u120 120),Z141,Z141⟩,⟨(R u91 Z1387 91),(R (R Z6787 u16 16) u80 80),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2414,Z7805,Z2414,Z2414⟩,Z3211⟩,⟨⟨(R Z670 u69 69),(R (R Z4810 u8 8) u72 72),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1536,Z7004,Z1536,Z1536⟩,Z2621,Z3378⟩,⟨⟨(R u91 Z973 91),Z5089,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1850,(R (R Z7268 u10 10) u74 74),Z1850,Z1850⟩,(R (R Z2803 u102 102) u120 120),Z3743⟩,⟨⟨Z1134,Z5606,Z1134,Z1134⟩,⟨(R Z2222 u123 123),(R (R Z7474 u16 16) u80 80),(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R u121 Z2974 121),(R (R Z4028 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R Z4720 u120 120),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u91 Z1422 91),Z6837,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u44 Z2441 44),Z3264⟩,⟨⟨Z724,(R (R Z4850 u8 8) u72 72),Z724,Z724⟩,⟨(R u27 Z1558 27),(R (R (R (R Z7173 u10 10) u16 16) u74 74) u80 80),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2652,Z3525⟩,⟨⟨Z1015,Z5175,Z1015,Z1015⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R Z7304 u16 16) u80 80),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,(R (R Z2856 u103 103) u120 120),Z3811⟩,⟨⟨(R u71 Z1180 71),(R Z5753 u36 36),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u37 Z2287 37),Z7506,(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R Z3100 u123 123),Z4180⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4448,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1225 u8 8),(R Z5858 u120 120),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2354 u38 38),Z7664,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3160⟩,⟨⟨(R u91 Z546 91),(R (R Z4763 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1500,(R (R Z6917 u16 16) u80 80),Z1500,Z1500⟩,(R u121 Z2525 121),Z3284⟩,⟨⟨Z908,(R (R Z4882 u8 8) u72 72),Z908,Z908⟩,⟨(R Z1629 u16 16),(R (R Z7207 u10 10) u74 74),(R Z1629 u16 16),(R Z1629 u16 16)⟩,Z2700,Z3616⟩,⟨⟨Z1041,(R Z5379 u36 36),Z1041,Z1041⟩,⟨(R u57 Z2067 57),(R (R Z7406 u16 16) u80 80),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2877,Z3860⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4556 u36 36),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1351,(R (R Z6758 u10 10) u74 74),Z1351,Z1351⟩,⟨Z2382,Z7782,Z2382,Z2382⟩,Z3198⟩,⟨⟨(R Z643 u5 5),(R (R Z4798 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1516,Z6953,Z1516,Z1516⟩,Z2580,Z3322⟩,⟨⟨Z931,(R Z5012 u36 36),Z931,Z931⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R Z7242 u10 10) u74 74),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,Z2766,Z3665⟩,⟨⟨Z1106,Z5458,Z1106,Z1106⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R Z7442 u16 16) u80 80),(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,Z2946,(R (R Z3980 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4668,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1394,(R (R Z6791 u16 16) u80 80),Z1394,Z1394⟩,⟨Z2421,Z7813,Z2421,Z2421⟩,(R Z3234 u59 59)⟩,⟨⟨Z681,(R (R (R Z4822 u8 8) u72 72) u120 120),Z681,Z681⟩,⟨Z1542,Z7022,Z1542,Z1542⟩,Z2630,Z3456⟩,⟨⟨(R u91 Z982 91),Z5095,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1865 u98 98) u108 108),(R (R Z7279 u10 10) u74 74),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,Z2811,Z3750⟩,⟨⟨Z1138,Z5661,Z1138,Z1138⟩,⟨(R u44 Z2229 44),(R (R Z7478 u16 16) u80 80),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 Z2978 121),(R (R Z4044 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z4736 u8 8) u72 72),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u91 Z1426 91),Z6869,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2449,Z3268⟩,⟨⟨(R u71 Z768 71),(R (R (R Z4855 u8 8) u72 72) u120 120),(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R u27 Z1571 27),(R (R Z7186 u10 10) u74 74),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2660,Z3563⟩,⟨⟨Z1021,Z5184,Z1021,Z1021⟩,⟨(R u37 Z1969 37),Z7334,(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2861,Z3820⟩,⟨⟨(R u71 Z1184 71),(R Z5760 u36 36),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u101 Z2307 101),Z7516,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3105,Z4264⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4304,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1202,Z5789,Z1202,Z1202⟩,⟨(R u101 Z2317 101),Z7552,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3132 121)⟩,⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),(R (R Z4748 u8 8) u72 72),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103)⟩,⟨Z1446,(R (R Z6903 u10 10) u74 74),Z1446,Z1446⟩,Z2475,Z3273⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R (R (R Z4864 u8 8) u36 36) u72 72) u120 120),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u91 Z1586 91),(R (R (R (R Z7193 u10 10) u16 16) u74 74) u80 80),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2677,Z3570⟩,⟨⟨Z1029,(R Z5330 u36 36),Z1029,Z1029⟩,⟨(R (R Z2032 u36 36) u38 38),Z7366,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,Z2866,Z3825⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z4468,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1238,(R (R Z6714 u10 10) u74 74),Z1238,Z1238⟩,⟨Z2361,Z7679,Z2361,Z2361⟩,Z3180⟩,⟨⟨(R u91 Z557 91),(R (R Z4784 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1505,(R (R Z6935 u16 16) u80 80),Z1505,Z1505⟩,(R u34 Z2551 34),Z3297⟩,⟨⟨Z918,(R (R Z4888 u8 8) u72 72),Z918,Z918⟩,⟨Z1650,(R (R Z7213 u10 10) u74 74),Z1650,Z1650⟩,(R u37 (R u21 Z2716 21) 37),Z3635⟩,⟨⟨Z1095,Z5405,Z1095,Z1095⟩,⟨(R u121 Z2100 121),(R (R Z7425 u16 16) u80 80),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z2885,Z3868⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4588 u36 36),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1358 u74 74) u89 89),Z6771,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2401,Z7788,Z2401,Z2401⟩,Z3203⟩,⟨⟨Z651,(R (R (R Z4803 u8 8) u36 36) u72 72),Z651,Z651⟩,⟨Z1524,Z6976,Z1524,Z1524⟩,(R Z2590 u98 98),Z3352⟩,⟨⟨(R u27 Z941 27),Z5033,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1788 u33 33) u36 36),(R (R Z7247 u10 10) u74 74),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,(R Z2778 u38 38),Z3690⟩,⟨⟨Z1111,(R Z5470 u36 36),Z1111,Z1111⟩,⟨Z2207,(R (R Z7458 u16 16) u80 80),Z2207,Z2207⟩,(R u57 Z2951 57),(R (R Z4000 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4692,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u27 Z1399 27),Z6820,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2432 u103 103),Z7838,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3252⟩,⟨⟨Z707,(R (R Z4836 u8 8) u72 72),Z707,Z707⟩,⟨Z1547,Z7027,Z1547,Z1547⟩,(R Z2644 u123 123),Z3510⟩,⟨⟨Z1002,Z5131,Z1002,Z1002⟩,⟨(R u37 Z1879 37),(R (R Z7287 u10 10) u74 74),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2830,Z3776⟩,⟨⟨(R Z1143 u85 85),(R Z5721 u120 120),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u44 Z2239 44),(R (R Z7484 u16 16) u80 80),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z2998,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4324,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1210,(R Z5812 u120 120),Z1210,Z1210⟩,⟨Z2329,Z7558,Z2329,Z2329⟩,(R u121 Z3142 121)⟩,⟨⟨(R u65 Z447 65),(R (R Z4756 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1477,(R (R Z6909 u10 10) u74 74),Z1477,Z1477⟩,(R Z2485 u80 80),Z3277⟩,⟨⟨Z883,(R (R Z4868 u8 8) u72 72),Z883,Z883⟩,⟨(R u91 Z1596 91),(R (R (R (R Z7198 u10 10) u16 16) u74 74) u80 80),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2688,Z3589⟩,⟨⟨Z1033,(R Z5363 u36 36),Z1033,Z1033⟩,⟨(R (R Z2036 u8 8) u36 36),Z7386,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,Z2870,Z3833⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4516 u36 36),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1252 u72 72) u120 120),Z6725,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2371,Z7702,Z2371,Z2371⟩,Z3188⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z4789 u8 8) u36 36) u72 72),(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨Z1509,(R (R Z6942 u16 16) u80 80),Z1509,Z1509⟩,(R u34 Z2560 34),Z3306⟩,⟨⟨Z924,(R (R (R Z4898 u8 8) u72 72) u120 120),Z924,Z924⟩,⟨(R Z1656 u80 80),(R (R Z7232 u10 10) u74 74),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u101 Z2734 101),Z3642⟩,⟨⟨(R u21 Z1099 21),(R Z5413 u120 120),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z2112,(R (R Z7430 u16 16) u80 80),Z2112,Z2112⟩,(R u121 Z2931 121),Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4612,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z1379 91),(R (R Z6782 u16 16) u80 80),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2407,Z7796,Z2407,Z2407⟩,Z3208⟩,⟨⟨(R Z666 u69 69),(R (R Z4807 u8 8) u72 72),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1531,Z6986,Z1531,Z1531⟩,Z2594,Z3372⟩,⟨⟨(R u91 Z967 91),Z5083,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1813 u103 103),(R (R Z7263 u10 10) u74 74),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2797,Z3697⟩,⟨⟨Z1115,(R (R Z5547 u36 36) u120 120),Z1115,Z1115⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R Z7464 u16 16) u80 80),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,(R u57 Z2955 57),(R (R Z4016 u8 8) u72 72)⟩⟩,⟨⟨⟨Z247,Z4708,Z247,Z247⟩,⟨(R u27 Z1403 27),Z6830,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u44 Z2436 44),(R Z3260 u123 123)⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R (R Z4846 u8 8) u72 72),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1551,Z7032,Z1551,Z1551⟩,Z2648,Z3521⟩,⟨⟨Z1012,Z5158,Z1012,Z1012⟩,⟨(R u101 Z1898 101),(R (R Z7299 u16 16) u80 80),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2850,Z3787⟩,⟨⟨Z1147,(R Z5747 u120 120),Z1147,Z1147⟩,⟨Z2276,(R (R Z7488 u16 16) u80 80),Z2276,Z2276⟩,Z3093,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4408 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1219,(R Z5853 u120 120),Z1219,Z1219⟩,⟨(R Z2350 u38 38),Z7656,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u27 Z531 27),(R (R Z4760 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1496 u89 89),(R (R Z6914 u10 10) u74 74),(R Z1496 u89 89),(R Z1496 u89 89)⟩,(R u57 Z2499 57),Z3281⟩,⟨⟨Z901,(R (R Z4873 u8 8) u72 72),Z901,Z901⟩,⟨Z1621,(R (R Z7203 u10 10) u74 74),Z1621,Z1621⟩,(R Z2696 u120 120),Z3613⟩,⟨⟨Z1038,(R Z5375 u36 36),Z1038,Z1038⟩,⟨(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R Z7402 u16 16) u80 80),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120)⟩,Z2874,Z3854⟩⟩,⟨⟨⟨Z88,(R Z4540 u120 120),Z88,Z88⟩,⟨(R (R Z1330 u10 10) u25 25),(R (R Z6752 u10 10) u74 74),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R Z2379 u102 102),Z7773,(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3195⟩,⟨⟨Z618,(R (R (R Z4795 u8 8) u72 72) u120 120),Z618,Z618⟩,⟨Z1513,Z6947,Z1513,Z1513⟩,Z2571,(R Z3314 u120 120)⟩,⟨⟨Z928,(R (R Z4902 u8 8) u72 72),Z928,Z928⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7237 u10 10) u74 74),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2753,Z3651⟩,⟨⟨(R u21 Z1103 21),Z5441,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z7438 u16 16) u80 80),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u121 Z2940 121),Z3884⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4652,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 Z1388 91),(R (R Z6788 u16 16) u80 80),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2415,Z7807,Z2415,Z2415⟩,Z3219⟩,⟨⟨Z671,(R (R Z4811 u8 8) u72 72),Z671,Z671⟩,⟨Z1537,Z7006,Z1537,Z1537⟩,Z2623,Z3380⟩,⟨⟨(R u91 Z977 91),Z5090,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1851,(R (R Z7270 u10 10) u74 74),Z1851,Z1851⟩,(R Z2804 u102 102),Z3745⟩,⟨⟨Z1135,(R Z5608 u36 36),Z1135,Z1135⟩,⟨(R u44 Z2224 44),(R (R Z7475 u16 16) u80 80),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z2975 121),(R (R Z4032 u8 8) u72 72)⟩⟩,⟨⟨⟨Z290,Z4724,Z290,Z290⟩,⟨(R u91 Z1423 91),Z6851,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2443,Z3265⟩,⟨⟨(R u71 Z761 71),(R (R Z4851 u8 8) u72 72),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u27 Z1559 27),(R (R Z7174 u10 10) u74 74),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2654,Z3545⟩,⟨⟨Z1016,Z5176,Z1016,Z1016⟩,⟨(R u37 Z1959 37),(R (R Z7305 u16 16) u80 80),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R (R Z2857 u103 103) u120 120),Z3813⟩,⟨⟨Z1181,(R Z5754 u36 36),Z1181,Z1181⟩,⟨(R u37 Z2290 37),Z7507,(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R (R Z3101 u108 108) u123 123),Z4184⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4452,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1227 u8 8),(R Z5863 u120 120),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2355 u38 38),Z7665,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3172⟩,⟨⟨(R u91 Z548 91),(R (R (R Z4764 u8 8) u72 72) u120 120),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1501,Z6927,Z1501,Z1501⟩,(R u121 Z2529 121),Z3291⟩,⟨⟨Z910,(R (R Z4883 u8 8) u72 72),Z910,Z910⟩,⟨(R Z1631 u16 16),(R (R Z7209 u10 10) u74 74),(R Z1631 u16 16),(R Z1631 u16 16)⟩,(R u37 Z2703 37),Z3619⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R Z5380 u36 36),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u57 Z2070 57),(R (R Z7407 u16 16) u80 80),(R u57 Z2070 57),(R u57 Z2070 57)⟩,Z2878,Z3861⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4560 u36 36),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1354 u74 74) u89 89),(R (R Z6759 u10 10) u74 74),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2383,Z7783,Z2383,Z2383⟩,Z3199⟩,⟨⟨Z645,(R (R Z4799 u8 8) u72 72),Z645,Z645⟩,⟨Z1517,Z6954,Z1517,Z1517⟩,Z2582,Z3326⟩,⟨⟨Z932,Z5021,Z932,Z932⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R Z7243 u10 10) u74 74),(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,Z2768,Z3666⟩,⟨⟨Z1107,Z5462,Z1107,Z1107⟩,⟨(R (R Z2168 u74 74) u98 98),(R (R Z7443 u16 16) u80 80),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,(R u57 Z2947 57),(R (R Z3984 u8 8) u72 72)⟩⟩,⟨⟨⟨Z183,Z4676,Z183,Z183⟩,⟨(R u27 Z1395 27),(R (R Z6792 u16 16) u80 80),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2424,Z7833,Z2424,Z2424⟩,Z3239⟩,⟨⟨Z691,(R (R Z4826 u8 8) u72 72),Z691,Z691⟩,⟨Z1543,Z7023,Z1543,Z1543⟩,Z2632,Z3491⟩,⟨⟨Z985,Z5115,Z985,Z985⟩,⟨(R (R Z1866 u98 98) u108 108),(R (R Z7280 u10 10) u74 74),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,Z2813,Z3754⟩,⟨⟨Z1139,(R Z5694 u120 120),Z1139,Z1139⟩,⟨(R u44 Z2230 44),(R (R Z7479 u16 16) u80 80),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 Z2979 121),(R (R Z4048 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z4742 u8 8) u72 72),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u91 Z1427 91),Z6870,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u44 Z2452 44),Z3269⟩,⟨⟨(R u71 Z770 71),(R (R Z4856 u8 8) u72 72),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u27 Z1572 27),(R (R Z7187 u10 10) u74 74),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2662,Z3564⟩,⟨⟨Z1022,(R Z5187 u120 120),Z1022,Z1022⟩,⟨(R u37 Z1970 37),Z7339,(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2862,Z3821⟩,⟨⟨(R u71 Z1193 71),(R (R Z5770 u36 36) u120 120),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u101 Z2310 101),Z7519,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u57 Z3106 57),Z4272⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22972 ok22972)
