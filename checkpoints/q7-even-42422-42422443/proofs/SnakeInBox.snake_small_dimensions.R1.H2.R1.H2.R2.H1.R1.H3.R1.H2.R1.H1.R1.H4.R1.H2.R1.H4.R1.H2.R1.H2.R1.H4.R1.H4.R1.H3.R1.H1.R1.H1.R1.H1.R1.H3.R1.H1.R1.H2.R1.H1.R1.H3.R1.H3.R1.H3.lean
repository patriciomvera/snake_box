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
private def s26936 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125354526933016) (lf 57349) (lf 57349)) (node (lf 130304812884109) (lf 1144037459111051360) (lf 130304812884109) (lf 130304812884109)) (node (lf 16376307922) (lf 114358605185036) (lf 16376307922) (lf 16376307922)) (node (lf 16443416757) (lf 8117504237917893689392) (lf 16443416757) (lf 16443416757))) (node (node (lf 1425566) (lf 1638512) (lf 1425566) (lf 1425566)) (node (lf 1515687) (lf 1466400) (lf 1515687) (lf 1515687)) (node (lf 105785658228184424395685918) (lf 8560289126291302236172) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 9445881521099734106334)) (node (node (lf 120958896808076) (lf 774704905331245084) (lf 120958896808076) (lf 120958896808076)) (node (lf 68723570810925) (lf 1044925281490239524) (lf 68723570810925) (lf 68723570810925)) (node (lf 1062977070778040484) (lf 120960238452816) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3178785)) (node (node (lf 26940786647049) (lf 1008916279371497518) (lf 26940786647049) (lf 26940786647049)) (node (lf 1153027620096901296) (lf 8707493781512778776584) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 62129856897071) (lf 1044931877552914464) (lf 62129856897071) (lf 62129856897071)) (lf 3293521))) (node (node (node (lf 73733) (lf 136349911810076) (lf 73733) (lf 73733)) (node (lf 1071961176731410598) (lf 135805524607027) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8120885333) (lf 738667307118886924) (lf 8120885333) (lf 8120885333)) (node (lf 1153058410315284712) (lf 9445804925813288452156) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10671546503) (lf 138553498501216) (lf 10671546503) (lf 10671546503)) (node (lf 8120639541) (lf 15570722920) (lf 8120639541) (lf 8120639541)) (node (lf 6510338081) (lf 127553684439066) (lf 6510338081) (lf 6510338081)) (lf 70926889590897)) (node (node (lf 87046201075363972919820312) (lf 9298023790048298139676) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 106115557073053) (lf 1112510067527876678) (lf 106115557073053) (lf 106115557073053)) (node (lf 9076870068535266164902) (lf 130857453863016) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309867)) (node (node (lf 97318121808009) (lf 9298113881832055013440) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912455614601) (lf 6936669400828223897608) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129856913457) (lf 999913472794427424) (lf 62129856913457) (lf 62129856913457)) (lf 3391845))) (node (node (node (lf 11208302727) (lf 102266124582956) (lf 11208302727) (lf 11208302727)) (node (lf 106114751766697) (lf 1152996279987888136) (lf 106114751766697) (lf 106114751766697)) (node (lf 6241869851) (lf 8781388846397831544844) (lf 6241869851) (lf 6241869851)) (node (lf 70926889492573) (lf 8707908146763358076998) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10404224882845128286226) (lf 8265006119719660945432) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1531963) (lf 990876586591281178) (lf 1531963) (lf 1531963)) (node (lf 1153045214564942032) (lf 108862657576996) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 141304224751809)) (node (node (lf 125905424130211) (lf 109962437984296) (lf 125905424130211) (lf 125905424130211)) (node (lf 8523341883) (lf 1112519963803762768) (lf 8523341883) (lf 8523341883)) (node (lf 128108608659657) (lf 8781388854094412939290) (lf 128108608659657) (lf 128108608659657)) (lf 3424567)) (node (node (lf 1342130966160048162) (lf 1008923977697722454) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1941725) (lf 7305703361494888349704) (lf 1941725) (lf 1941725)) (node (lf 111830139851395718072385586) (lf 7305703376888051138596) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3342703))) (node (node (node (lf 756688309476966532) (lf 105565599039546) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1482805) (lf 936847138179645452) (lf 1482805) (lf 1482805)) (node (lf 15101305045) (lf 8191246158425383026700) (lf 15101305045) (lf 15101305045)) (node (lf 139104127525053) (lf 8560289170271767347292) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 33537051025421) (lf 9150548914451132366872) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738222026797) (lf 129749620252704) (lf 35738222026797) (lf 35738222026797)) (node (lf 7315726437) (lf 140749300564016) (lf 7315726437) (lf 7315726437)) (lf 3211529)) (node (node (lf 3154452519) (lf 6862999537914772619308) (lf 3154452519) (lf 3154452519)) (node (lf 70922862567473) (lf 1112518865902731368) (lf 70922862567473) (lf 70922862567473)) (node (lf 909419) (lf 8781713113267584204826) (lf 909419) (lf 909419)) (lf 3342661)) (node (node (lf 59926672416805) (lf 8265105231896812109908) (lf 59926672416805) (lf 59926672416805)) (node (lf 1513271053890756686) (lf 8191345235418162102280) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8121131109) (lf 8781587017975575740452) (lf 8121131109) (lf 8121131109)) (lf 3416479)))) (node (node (node (node (lf 286727) (lf 92369446043676) (lf 286727) (lf 286727)) (node (lf 1433647) (lf 9150621013826612281444) (lf 1433647) (lf 1433647)) (node (lf 6376054855) (lf 129751768203276) (lf 6376054855) (lf 6376054855)) (node (lf 1040503) (lf 8707854091473201627184) (lf 1040503) (lf 1040503))) (node (node (lf 10403111059) (lf 125358553464916) (lf 10403111059) (lf 10403111059)) (node (lf 1466535) (lf 16577331248) (lf 1466535) (lf 1466535)) (node (lf 140202699579551) (lf 8707908114877520871436) (lf 140202699579551) (lf 140202699579551)) (lf 9408965512754617893054)) (node (node (lf 122606218076311) (lf 900818891990007836) (lf 122606218076311) (lf 122606218076311)) (node (lf 95509714816837451367415836) (lf 1112503468981616688) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1892455) (lf 130855843250256) (lf 1892455) (lf 1892455)) (lf 3326241)) (node (node (lf 31339370061833) (lf 9297996781644673400884) (lf 31339370061833) (lf 31339370061833)) (node (lf 178127595274244) (lf 9127067656) (lf 178127595274244) (lf 178127595274244)) (node (lf 110621361578709332299202606) (lf 990895278289027104) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3227993))) (node (node (node (lf 9463472261) (lf 123155906297886) (lf 9463472261) (lf 9463472261)) (node (lf 62126769446959) (lf 806221308240166920) (lf 62126769446959) (lf 62126769446959)) (node (lf 8120885273) (lf 936825693675978764) (lf 8120885273) (lf 8120885273)) (node (lf 1153058410315186360) (lf 8707800060372300988486) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1253401) (lf 16912449648) (lf 1253401) (lf 1253401)) (node (lf 8120639529) (lf 15838666860) (lf 8120639529) (lf 8120639529)) (node (lf 6510321745) (lf 11811553312) (lf 6510321745) (lf 6510321745)) (lf 70926889525313)) (node (node (lf 1335331) (lf 1117002669220626460) (lf 1335331) (lf 1335331)) (node (lf 139100905906333) (lf 1071965570347876403) (lf 139100905906333) (lf 139100905906333)) (node (lf 66527500755045) (lf 140753461313646) (lf 66527500755045) (lf 66527500755045)) (lf 3457327)) (node (node (lf 128104447385737) (lf 9150593972437638709312) (lf 128104447385737) (lf 128104447385737)) (node (lf 114362699792520) (lf 8707556831907562078216) (lf 114362699792520) (lf 114362699792520)) (node (lf 62129722695761) (lf 1153035862406725664) (lf 62129722695761) (lf 62129722695761)) (lf 3457383))) (node (node (node (lf 1630343) (lf 123156845821996) (lf 1630343) (lf 1630343)) (node (lf 105564995961004) (lf 9396215820) (lf 105564995961004) (lf 105564995961004)) (node (lf 8255135771) (lf 8191147079233580695564) (lf 8255135771) (lf 8255135771)) (node (lf 114852675792889672658419772) (lf 8191345275000580702288) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10404369013426501148690) (lf 1026930676404617240) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 4228341787) (lf 98417296834592) (lf 4228341787) (lf 4228341787)) (node (lf 140752589668560) (lf 127554355527716) (lf 140752589668560) (lf 140752589668560)) (lf 1157564759124410560)) (node (node (lf 95119098552453) (lf 9150539916047970631720) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575599) (lf 1112516666074136668) (lf 12953575599) (lf 12953575599)) (node (lf 136904835899561) (lf 8781496940485470027802) (lf 136904835899561) (lf 136904835899561)) (lf 3522875)) (node (node (lf 1417261) (lf 123158725001312) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 8117414143935113560072) (lf 5436465223) (lf 5436465223)) (node (lf 2007251) (lf 8560081973902582349860) (lf 2007251) (lf 2007251)) (lf 3359091))) (node (node (node (lf 900812294652502150) (lf 138550948364346) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 103916265447589) (lf 1044912086343639052) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832803997) (lf 9445624755439914237964) (lf 14832803997) (lf 14832803997)) (node (lf 9335178535360133824700) (lf 8707908158857985982556) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 51129505521677) (lf 9298167903037351002136) (lf 51129505521677) (lf 51129505521677)) (node (lf 33539064504349) (lf 130849266098208) (lf 33539064504349) (lf 33539064504349)) (node (lf 7852630117) (lf 122058407919676) (lf 7852630117) (lf 7852630117)) (lf 3178765)) (node (node (lf 11745435815) (lf 7084387488397454164012) (lf 11745435815) (lf 11745435815)) (node (lf 96718788228421268288241696) (lf 1153057310131617900) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 68726792478821) (lf 936838887815544864) (lf 68726792478821) (lf 68726792478821)) (lf 3260743)) (node (node (lf 33538124849165) (lf 9150593983432754987092) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107603027) (lf 9445723832432693313544) (lf 6107603027) (lf 6107603027)) (node (lf 8389566517) (lf 8781641061171104284708) (lf 8389566517) (lf 8389566517)) (lf 3473791)))) (node (node (node (node (lf 1204357) (lf 105563585773596) (lf 1204357) (lf 1204357)) (node (lf 11142328850567662002214) (lf 1144050653250650224) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 118211661586583) (lf 6493947545257412608012) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089207) (lf 8117459208518689669180) (lf 2089207) (lf 2089207))) (node (node (lf 5838659603) (lf 139652204838996) (lf 5838659603) (lf 5838659603)) (node (lf 2023615) (lf 13959299123) (lf 2023615) (lf 2023615)) (node (lf 139652943757470) (lf 9445804899425009385484) (lf 139652943757470) (lf 139652943757470)) (lf 70927023841377)) (node (node (lf 14966841503) (lf 7084387479601361141788) (lf 14966841503) (lf 14966841503)) (node (lf 139101174472891) (lf 1112497972228702268) (lf 139101174472891) (lf 139101174472891)) (node (lf 131407277777123) (lf 129757136912476) (lf 131407277777123) (lf 131407277777123)) (lf 3375401)) (node (node (lf 89464347826477860678565896) (lf 963869283820683316) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1468229558850871302) (lf 108860778528776) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 17047609518) (lf 936857579513495584) (lf 17047609518) (lf 17047609518)) (lf 3244381))) (node (node (node (lf 1105927) (lf 102265856147496) (lf 1105927) (lf 1105927)) (node (lf 62126769446953) (lf 74774776905736) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120967193) (lf 1062926485121400844) (lf 8120967193) (lf 8120967193)) (node (lf 8523833435) (lf 8560280150977884684358) (lf 8523833435) (lf 8523833435))) (node (node (lf 2214797321) (lf 900805697581842456) (lf 2214797321) (lf 2214797321)) (node (lf 12416622745) (lf 15972884590) (lf 12416622745) (lf 12416622745)) (node (lf 53332555735073) (lf 14764703776) (lf 53332555735073) (lf 53332555735073)) (lf 70926620958785)) (node (node (lf 15235063971) (lf 9150593952646429409308) (lf 15235063971) (lf 15235063971)) (node (lf 9298023808194401632412) (lf 1153030368271532102) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 66527500754985) (lf 1044919782924877850) (lf 66527500754985) (lf 66527500754985)) (lf 3309873)) (node (node (lf 128105521160329) (lf 1135012667536048192) (lf 128105521160329) (lf 128105521160329)) (node (lf 127557309112456) (lf 936823494652723208) (lf 127557309112456) (lf 127557309112456)) (node (lf 62129722499121) (lf 1071977664975962144) (lf 62129722499121) (lf 62129722499121)) (lf 3244397))) (node (node (node (lf 22541666164743) (lf 138550008840236) (lf 22541666164743) (lf 22541666164743)) (node (lf 434227) (lf 135799081533452) (lf 434227) (lf 434227)) (node (lf 53332555767837) (lf 7305757406889440149516) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067180221) (lf 9445723872015111913552) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 86871888846994) (lf 7896161310237346398232) (lf 86871888846994) (lf 86871888846994)) (node (lf 138001528627387) (lf 135802974158880) (lf 138001528627387) (lf 138001528627387)) (node (lf 15504023779) (lf 103365904662576) (lf 15504023779) (lf 15504023779)) (lf 3162371)) (node (node (lf 125906229502117) (lf 9150593959243499175976) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819325087) (lf 1153042459476590643) (lf 12819325087) (lf 12819325087)) (node (lf 1049465172316979368) (lf 8117504225823265783834) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3350935)) (node (node (lf 7315267629) (lf 125357748256868) (lf 7315267629) (lf 7315267629)) (node (lf 7449731143) (lf 8191246156226359771144) (lf 7449731143) (lf 7449731143)) (node (lf 2056419) (lf 8191246171619522560036) (lf 2056419) (lf 2056419)) (lf 3539315))) (node (node (node (lf 147337511018500) (lf 125357211287616) (lf 147337511018500) (lf 147337511018500)) (node (lf 1098979476296319140) (lf 1071933684510515212) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 69825498701911) (lf 8707800028486463782924) (lf 69825498701911) (lf 69825498701911)) (node (lf 115457138711704186634616894) (lf 9445795936206219739228) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 121506572230797) (lf 9372080980121890029592) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570860061) (lf 1112497970618089508) (lf 68723570860061) (lf 68723570860061)) (node (lf 130307766132963) (lf 140750105870396) (lf 130307766132963) (lf 130307766132963)) (lf 3293453)) (node (node (lf 15503515811) (lf 1026930677746794540) (lf 15503515811) (lf 15503515811)) (node (lf 141300197728441) (lf 630578716770140168) (lf 141300197728441) (lf 141300197728441)) (node (lf 13429734148749317144620) (lf 1062939679260966944) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3244363)) (node (node (lf 97318390243469) (lf 1144030862041284692) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430150867) (lf 8707908112678497615880) (lf 14430150867) (lf 14430150867)) (node (lf 16980582645) (lf 8781650068370359042084) (lf 16980582645) (lf 16980582645)) (lf 94568200896536)))) (node (node (node (node (lf 1335443) (lf 123155772080156) (lf 1335443) (lf 1335443)) (node (lf 131404458762415) (lf 135802974158899) (lf 131404458762415) (lf 131404458762415)) (node (lf 1108003719927611542) (lf 8117261023746805940236) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8658034793) (lf 8560280145480326545468) (lf 8658034793) (lf 8658034793))) (node (node (lf 10268893319) (lf 139652339056726) (lf 10268893319) (lf 10268893319)) (node (lf 9076653869361316282518) (lf 14764703795) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 70925010329693) (lf 103364428267546) (lf 70925010329693) (lf 70925010329693)) (lf 70927023808577)) (node (node (lf 53330676293661) (lf 9297996768450533867548) (lf 53330676293661) (lf 53330676293661)) (node (lf 139100906021021) (lf 1112503470458011718) (lf 139100906021021) (lf 139100906021021)) (node (lf 131407143526599) (lf 129757271130206) (lf 131407143526599) (lf 131407143526599)) (lf 3162411)) (node (node (lf 97318121824393) (lf 954873085050912832) (lf 97318121824393) (lf 97318121824393)) (node (lf 117661167575174) (lf 127552476479496) (lf 117661167575174) (lf 117661167575174)) (node (lf 62129856946257) (lf 1062958370958917664) (lf 62129856946257) (lf 62129856946257)) (lf 3162463))) (node (node (node (lf 4764917767) (lf 125355600674856) (lf 4764917767) (lf 4764917767)) (node (lf 11216124835161333661736) (lf 999873890375589896) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1549304248956256280) (lf 7305649320498383061004) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 17114816699) (lf 8560289158177139441734) (lf 17114816699) (lf 17114816699))) (node (node (lf 101165338640520) (lf 9150359763266782461976) (lf 101165338640520) (lf 101165338640520)) (node (lf 16711688377) (lf 806234503587856410) (lf 16711688377) (lf 16711688377)) (node (lf 70925010214945) (lf 15972810784) (lf 70925010214945) (lf 70925010214945)) (lf 141304359002337)) (node (node (lf 55528894308389) (lf 1144000075715706908) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362592303) (lf 999913474472263760) (lf 4362592303) (lf 4362592303)) (node (lf 66528037642281) (lf 6936714446720102334490) (lf 66528037642281) (lf 66528037642281)) (lf 3473717)) (node (node (lf 8560118005452542083208) (lf 963886881912307796) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 181426532859982) (lf 1071931485487104008) (lf 181426532859982) (lf 181426532859982)) (node (lf 70926083956785) (lf 1071984262045827104) (lf 70926083956785) (lf 70926083956785)) (lf 3211631))) (node (node (node (lf 1188972293469052934) (lf 105565196386356) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1482931) (lf 891811141905858572) (lf 1482931) (lf 1482931)) (node (lf 12839366271999406669852) (lf 8781496932788888633356) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224653501) (lf 8707908152260916215888) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1286173) (lf 9150539907251877609496) (lf 1286173) (lf 1286173)) (node (lf 1126004373065261234) (lf 120954265763872) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1876069) (lf 122057602613296) (lf 1876069) (lf 1876069)) (lf 3326211)) (node (node (lf 8412490009117514285188) (lf 1035920280788975656) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325151) (lf 1112518865231642718) (lf 17114325151) (lf 17114325151)) (node (lf 7449976939) (lf 8191345245313766752282) (lf 7449976939) (lf 7449976939)) (lf 3195205)) (node (node (lf 4094009357) (lf 136352864600176) (lf 4094009357) (lf 4094009357)) (node (lf 1513271053890756686) (lf 8117504215927661133832) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1859763) (lf 9445624768634053771300) (lf 1859763) (lf 1859763)) (lf 3539321))) (node (node (node (lf 94568470126724) (lf 139650862661696) (lf 94568470126724) (lf 94568470126724)) (node (lf 417831) (lf 1153019920293822476) (lf 417831) (lf 417831)) (node (lf 69825364418591) (lf 8560280119092047478796) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358887615) (lf 9445795942803289505896) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 120956816408716) (lf 7084324429206577840156) (lf 120956816408716) (lf 120956816408716)) (node (lf 35738221912093) (lf 990890335318802468) (lf 35738221912093) (lf 35738221912093)) (node (lf 130307766132901) (lf 127556637229126) (lf 130307766132901) (lf 130307766132901)) (lf 3162395)) (node (node (lf 8486285992611741450374) (lf 9150539918246993887276) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9445602264933595545776) (lf 7674476113383164837896) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15906676909) (lf 891809487940616224) (lf 15906676909) (lf 15906676909)) (lf 3178833)) (node (node (lf 130304007577741) (lf 9150611998930776129622) (lf 130304007577741) (lf 130304007577741)) (node (lf 696403) (lf 90169349013516) (lf 696403) (lf 696403)) (node (lf 16980549845) (lf 7674737344151785357360) (lf 16980549845) (lf 16980549845)) (lf 13423018008))))) (node (node (node (node (node (lf 155653) (lf 10201464856) (lf 155653) (lf 155653)) (node (lf 1062946280693858444) (lf 9298276029010826690656) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 134155184283858) (lf 120955675049996) (lf 134155184283858) (lf 134155184283858)) (node (lf 9298276040562678857908) (lf 8560226095687728234544) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 11678236806) (lf 16644636792) (lf 11678236806) (lf 11678236806)) (node (lf 1515671) (lf 2023456) (lf 1515671) (lf 1515671)) (node (lf 140202833862871) (lf 8707863078881247084556) (lf 140202833862871) (lf 140202833862871)) (lf 9445881521099734106302)) (node (node (lf 1302559) (lf 9297933718055750565916) (lf 1302559) (lf 1302559)) (node (lf 68723570810909) (lf 1112518861339328548) (lf 68723570810909) (lf 68723570810909)) (node (lf 1099005867797004452) (lf 122059750096976) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3211553)) (node (node (lf 57727649128485) (lf 1026930677881012270) (lf 57727649128485) (lf 57727649128485)) (node (lf 21744091220) (lf 8781280757807751200776) (lf 21744091220) (lf 21744091220)) (node (lf 110621361578709332567834702) (lf 1071953475719790624) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3342673))) (node (node (node (lf 2483134469) (lf 138548935098396) (lf 2483134469) (lf 2483134469)) (node (lf 1450033) (lf 135805658841139) (lf 1450033) (lf 1450033)) (node (lf 5839167513) (lf 792710503452639244) (lf 5839167513) (lf 5839167513)) (node (lf 9445854497302812360888) (lf 8117504250012521594950) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14429708439) (lf 139653010145376) (lf 14429708439) (lf 14429708439)) (node (lf 4362543145) (lf 16577790056) (lf 4362543145) (lf 4362543145)) (node (lf 70925010329681) (lf 129752707727386) (lf 70925010329681) (lf 70925010329681)) (lf 70926889590881)) (node (node (lf 10625756967207516225564) (lf 954873082634993692) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139101174472877) (lf 999907980940656710) (lf 139101174472877) (lf 139101174472877)) (node (lf 9076870067985174806694) (lf 140753058660456) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3326251)) (node (node (lf 128104984289445) (lf 9371900858127027437632) (lf 128104984289445) (lf 128104984289445)) (node (lf 128106595147913) (lf 7305604282303086018568) (lf 128106595147913) (lf 128106595147913)) (node (lf 70926084202577) (lf 1044949469739221024) (lf 70926084202577) (lf 70926084202577)) (lf 3457381))) (node (node (node (lf 13355786375) (lf 105564659515436) (lf 13355786375) (lf 13355786375)) (node (lf 864788446912544936) (lf 1153019920025387016) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6376087635) (lf 7305703363693911605260) (lf 6376087635) (lf 6376087635)) (node (lf 70926889492541) (lf 9445777909713082318918) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10404368998033204142098) (lf 954873082366558232) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4228358203) (lf 1044919782925033498) (lf 4228358203) (lf 4228358203)) (node (lf 123709958095056) (lf 114360215797796) (lf 123709958095056) (lf 123709958095056)) (lf 141304224555201)) (node (node (lf 125905692565667) (lf 1117002670025932840) (lf 125905692565667) (lf 125905692565667)) (node (lf 8523341871) (lf 999920069864292403) (lf 8523341871) (lf 8523341871)) (node (lf 128108608659625) (lf 8117360110635189665818) (lf 128108608659625) (lf 128108608659625)) (lf 3522871)) (node (node (lf 1342130966965370924) (lf 117661166862422) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1810573) (lf 7674638242969750470664) (lf 1810573) (lf 1810573)) (node (lf 2023669) (lf 7674638258362913259556) (lf 2023669) (lf 2023669)) (lf 3375473))) (node (node (node (lf 900803497552822404) (lf 123157785346106) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 93091568025198314593337380) (lf 936825696293617676) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 139103322218709) (lf 8560181039900245147660) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445872513900345131228) (lf 8707863122861712195676) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 51129237069837) (lf 9371909843336049639448) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738222026781) (lf 129754385448992) (lf 35738222026781) (lf 35738222026781)) (node (lf 59930430971941) (lf 108864268189756) (lf 59930430971941) (lf 59930430971941)) (lf 3227913)) (node (node (lf 6912548903) (lf 7084360466799689891884) (lf 6912548903) (lf 6912548903)) (node (lf 70922862567457) (lf 1071984262045827123) (lf 70922862567457) (lf 70922862567457)) (node (lf 1007723) (lf 792723697592205344) (lf 1007723) (lf 1007723)) (lf 3162439)) (node (node (lf 33538393350157) (lf 8412679184486756958292) (lf 33538393350157) (lf 33538393350157)) (node (lf 184725470445649) (lf 8560280116893024223240) (lf 184725470445649) (lf 184725470445649)) (node (lf 8121131093) (lf 8191345250811324891172) (lf 8121131093) (lf 8121131093)) (lf 3539325)))) (node (node (node (node (lf 286739) (lf 94568469331996) (lf 286739) (lf 286739)) (node (lf 3288719399) (lf 1117018059967430756) (lf 3288719399) (lf 3288719399)) (node (lf 5839052823) (lf 130851279847436) (lf 5839052823) (lf 5839052823)) (node (lf 974951) (lf 8781641067768174051376) (lf 974951) (lf 974951))) (node (node (lf 14161207443) (lf 14227996756) (lf 14161207443) (lf 14161207443)) (node (lf 1466519) (lf 12616958003) (lf 1466519) (lf 1466519)) (node (lf 139653010940118) (lf 8781695091172493295628) (lf 139653010940118) (lf 139653010940118)) (lf 2105473)) (node (node (lf 12819095707) (lf 8412526031313100505116) (lf 12819095707) (lf 12819095707)) (node (lf 95509714830349899516968988) (lf 990888681219186736) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 61029942616135) (lf 140751448047696) (lf 61029942616135) (lf 61029942616135)) (lf 3227941)) (node (node (lf 57727649128457) (lf 9298023803242437673012) (lf 57727649128457) (lf 57727649128457)) (node (lf 1630279) (lf 90169080578056) (lf 1630279) (lf 1630279)) (node (lf 140203773452463) (lf 1044938474622779424) (lf 140203773452463) (lf 140203773452463)) (lf 3277145))) (node (node (node (lf 11074084997) (lf 139648580960286) (lf 11074084997) (lf 11074084997)) (node (lf 35737416605737) (lf 630578722608611336) (lf 35737416605737) (lf 35737416605737)) (node (lf 8120967253) (lf 990868890009731084) (lf 8120967253) (lf 8120967253)) (node (lf 8523849851) (lf 8781587036667273412678) (lf 8523849851) (lf 8523849851))) (node (node (lf 18143619768329) (lf 17046683760) (lf 18143619768329) (lf 18143619768329)) (node (lf 8120639513) (lf 16577822828) (lf 8120639513) (lf 8120639513)) (node (lf 8657838173) (lf 12616957984) (lf 8657838173) (lf 8657838173)) (lf 70926889394241)) (node (node (lf 303139) (lf 1135017067730141212) (lf 303139) (lf 303139)) (node (lf 7084401006900703232156) (lf 1071965574978715718) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 57731273498665) (lf 891797393312579610) (lf 57731273498665) (lf 57731273498665)) (lf 3178801)) (node (node (lf 101716705222793) (lf 9298167925027583557696) (lf 101716705222793) (lf 101716705222793)) (node (lf 1044949476249747592) (lf 8781343808202534502408) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 62129722695729) (lf 999920069864292384) (lf 62129722695729) (lf 62129722695729)) (lf 3309929))) (node (node (node (lf 13355901063) (lf 125355869110316) (lf 13355901063) (lf 13355901063)) (node (lf 105564995961000) (lf 16577036300) (lf 105564995961000) (lf 105564995961000)) (node (lf 1810525) (lf 8560081960708442816524) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658288700) (lf 8560280156475442823248) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 87421711769747) (lf 109961364242456) (lf 87421711769747) (lf 87421711769747)) (node (lf 8254873627) (lf 135800692178976) (lf 8254873627) (lf 8254873627)) (node (lf 140752589652176) (lf 129753378816036) (lf 140752589652176) (lf 140752589652176)) (lf 1157564759124213952)) (node (node (lf 99517145063557) (lf 8265105207707556298792) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575583) (lf 1112518865097424988) (lf 12953575583) (lf 12953575583)) (node (lf 128108474212521) (lf 7674737332057157451802) (lf 128108474212521) (lf 128108474212521)) (lf 3178813)) (node (node (lf 3288703013) (lf 1117015866312949856) (lf 3288703013) (lf 3288703013)) (node (lf 6376005711) (lf 8781496930589865377800) (lf 6376005711) (lf 6376005711)) (node (lf 2056439) (lf 8117414159328276348964) (lf 2056439) (lf 2056439)) (lf 3391859))) (node (node (node (lf 900812294652502148) (lf 13423345728) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 134702859460773) (lf 1044933529236733964) (lf 134702859460773) (lf 134702859460773)) (node (lf 1135030266232471708) (lf 8117504218126684389388) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 9445872510601273245884) (lf 8781695135152958406748) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 51131384602653) (lf 9371954879332323426328) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570860085) (lf 135805658841120) (lf 68723570860085) (lf 68723570860085)) (node (lf 7315693605) (lf 127555966140476) (lf 7315693605) (lf 7315693605)) (lf 3195149)) (node (node (lf 11342766215) (lf 9297996777246626889772) (lf 11342766215) (lf 11342766215)) (node (lf 106115691421873) (lf 1153052358504087662) (lf 106115691421873) (lf 106115691421873)) (node (lf 68727060930661) (lf 990882084149297184) (lf 68727060930661) (lf 68727060930661)) (lf 3342663)) (node (node (lf 59926403915789) (lf 9298167936022699835476) (lf 59926403915789) (lf 59926403915789)) (node (lf 5704933395) (lf 8707863076682223829000) (lf 5704933395) (lf 5704933395)) (node (lf 7852564565) (lf 9445723847825856102436) (lf 7852564565) (lf 7852564565)) (lf 3211649)))) (node (node (node (node (lf 1335429) (lf 13423050780) (lf 1335429) (lf 1335429)) (node (lf 11879702695) (lf 1144052852273938544) (lf 11879702695) (lf 11879702695)) (node (lf 122609976533143) (lf 6936669403027247153164) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023655) (lf 8191246184813662093372) (lf 2023655) (lf 2023655))) (node (node (lf 84023517438318590189256710) (lf 123159664394326) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1368215) (lf 13960110160) (lf 1368215) (lf 1368215)) (node (lf 1843297) (lf 10335027226) (lf 1843297) (lf 1843297)) (lf 70927023841345)) (node (node (lf 999903581552459926) (lf 900822190524940316) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139100906021045) (lf 990895278289027123) (lf 139100906021045) (lf 139100906021045)) (node (lf 131407277777095) (lf 130856648556636) (lf 131407277777095) (lf 131407277777095)) (lf 3408169)) (node (node (lf 97318121824421) (lf 9150449853951027707962) (lf 97318121824421) (lf 97318121824421)) (node (lf 1468229559387742214) (lf 114358336749576) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 139654017630382) (lf 990900775847247904) (lf 139654017630382) (lf 139654017630382)) (lf 3277149))) (node (node (node (lf 1543577607) (lf 13423149096) (lf 1543577607) (lf 1543577607)) (node (lf 11215908654132681343016) (lf 846751500763291656) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1549304248956272724) (lf 1071933684510359564) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8523833403) (lf 8707854103567829532742) (lf 8523833403) (lf 8523833403))) (node (node (lf 10268885128) (lf 900814493674995736) (lf 10268885128) (lf 10268885128)) (node (lf 16711622837) (lf 16577839214) (lf 16711622837) (lf 16711622837)) (node (lf 8657838161) (lf 14898937888) (lf 8657838161) (lf 8657838161)) (lf 70926084087873)) (node (node (lf 1017911383462019235) (lf 9298167905236374257692) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 9298010295745849426076) (lf 1153057307581481030) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 66528037642341) (lf 1062934181702795290) (lf 66528037642341) (lf 66528037642341)) (lf 3326257)) (node (node (lf 6789194545579406164104) (lf 1144019866925006912) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 745551) (lf 990866690986475528) (lf 745551) (lf 745551)) (node (lf 70926084153425) (lf 1153042459476590624) (lf 70926084153425) (lf 70926084153425)) (lf 3260781))) (node (node (node (lf 1188963496369373188) (lf 139649520484396) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 483379) (lf 846775145632071692) (lf 483379) (lf 483379)) (node (lf 68725987057693) (lf 8117414146134136815628) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719085) (lf 8707863116264642429008) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 102265185861787) (lf 8265096191712208519192) (lf 102265185861787) (lf 102265185861787)) (node (lf 138001394393243) (lf 114354578415648) (lf 138001394393243) (lf 138001394393243)) (node (lf 15369789603) (lf 108863462883376) (lf 15369789603) (lf 15369789603)) (lf 3227907)) (node (node (lf 125906229436549) (lf 8486529186987256873000) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114325179) (lf 1153042462899437660) (lf 17114325179) (lf 17114325179)) (node (lf 9150634525732254580904) (lf 8707800036183045177370) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3522881)) (node (node (lf 4094009381) (lf 1117018065336205412) (lf 4094009381) (lf 4094009381)) (node (lf 7449862223) (lf 8560181037701221892104) (lf 7449862223) (lf 7449862223)) (node (lf 2056403) (lf 8560181053094384680996) (lf 2056403) (lf 2056403)) (lf 3252619))) (node (node (node (lf 147337511141389) (lf 12885819456) (lf 147337511141389) (lf 147337511141389)) (node (lf 1098981675319574692) (lf 1071955127001006092) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 53332690001951) (lf 8781587004781436207116) (lf 53332690001951) (lf 53332690001951)) (node (lf 115457138711701987074490430) (lf 9445804943405474496604) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 121508719730843) (lf 8264898035527627112476) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738221977645) (lf 936838887815667748) (lf 35738221977645) (lf 35738221977645)) (node (lf 128108474425509) (lf 114362497499206) (lf 128108474425509) (lf 128108474425509)) (lf 3326221)) (node (node (lf 11745419399) (lf 109962706419756) (lf 11745419399) (lf 11745419399)) (node (lf 141300197728433) (lf 6051162634893771505672) (lf 141300197728433) (lf 141300197728433)) (node (lf 13429788193594314407980) (lf 1071946878649925664) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3260747)) (node (node (lf 130304007577765) (lf 9372081013107238862932) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430134419) (lf 8781713103371979554824) (lf 14430134419) (lf 14430134419)) (node (lf 16712114405) (lf 8707908128071660404772) (lf 16712114405) (lf 16712114405)) (lf 98966247473176)))) (node (node (node (node (lf 89070240841860) (lf 125354795368476) (lf 89070240841860) (lf 89070240841860)) (node (lf 16040468655) (lf 135803645329459) (lf 16040468655) (lf 16040468655)) (node (lf 1108007568553853078) (lf 8191048000041778364428) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 113643749955258445950943288) (lf 8707854098070271393852) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429659287) (lf 126458870415456) (lf 14429659287) (lf 14429659287)) (node (lf 1515577) (lf 14765416540) (lf 1515577) (lf 1515577)) (node (lf 53332690051105) (lf 108861986488346) (lf 53332690051105) (lf 53332690051105)) (lf 70927023743073)) (node (node (lf 53330676293657) (lf 8265006121918684200988) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557138605) (lf 990900775847247923) (lf 106115557138605) (lf 106115557138605)) (node (lf 131407143297191) (lf 130856782774366) (lf 131407143297191) (lf 131407143297191)) (lf 3195179)) (node (node (lf 128104984289447) (lf 1008916280579457088) (lf 128104984289447) (lf 128104984289447)) (node (lf 126457260597382) (lf 129751499767816) (lf 126457260597382) (lf 126457260597382)) (node (lf 62129856946225) (lf 1071965570347876384) (lf 62129856946225) (lf 62129856946225)) (lf 3277151))) (node (node (node (lf 4765048839) (lf 11275206696) (lf 4765048839) (lf 4765048839)) (node (lf 97318524526761) (lf 999897532694511624) (lf 97318524526761) (lf 97318524526761)) (node (lf 6376104027) (lf 8117306059743079727116) (lf 6376104027) (lf 6376104027)) (node (lf 139654890217658) (lf 8707863110767084290118) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 12349284488) (lf 8264925054926368129048) (lf 12349284488) (lf 12349284488)) (node (lf 12416524441) (lf 891797393312735258) (lf 12416524441) (lf 12416524441)) (node (lf 123710025212113) (lf 17180917792) (lf 123710025212113) (lf 123710025212113)) (lf 141304359002305)) (node (node (lf 88255274378863047984037892) (lf 9298275991627431346204) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592287) (lf 1112516665268830288) (lf 4362592287) (lf 4362592287)) (node (lf 13282196226605860044900) (lf 7674584209669826576410) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3522869)) (node (node (lf 8560118009301034123400) (lf 1008922878186094676) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1810641) (lf 1152996279987732488) (lf 1810641) (lf 1810641)) (node (lf 111225898279995991730552880) (lf 1071986461069115424) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3244399))) (node (node (node (lf 1188972293469052932) (lf 13423247412) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1532083) (lf 891789700019830796) (lf 1532083) (lf 1532083)) (node (lf 12839492374438441861148) (lf 9445579719443640451084) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224522429) (lf 8781713142954398154832) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 18143888236557) (lf 9371900836136794882072) (lf 18143888236557) (lf 18143888236557)) (node (lf 1126004372998078618) (lf 135804450734112) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7047258211) (lf 127555160834096) (lf 7047258211) (lf 7047258211)) (lf 3547567)) (node (node (lf 8412526037914533249156) (lf 9150620980841263448104) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1581121) (lf 1071978764487606323) (lf 1581121) (lf 1581121)) (node (lf 893035) (lf 8560280126788628873242) (lf 893035) (lf 893035)) (lf 3227973)) (node (node (lf 7315365933) (lf 138551887888496) (lf 7315365933) (lf 7315365933)) (node (lf 184724396580942) (lf 8560226073697495678984) (lf 184724396580942) (lf 184724396580942)) (node (lf 1728691) (lf 8117504231320823922724) (lf 1728691) (lf 1728691)) (lf 3187075))) (node (node (node (lf 11745353863) (lf 14228717652) (lf 11745353863) (lf 11745353863)) (node (lf 93696104730989123072213014) (lf 1153057303689166860) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 105785658228184424664186958) (lf 8707854071681992327180) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 140204578824415) (lf 9445804952201567518828) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 120958896808090) (lf 900814493943431196) (lf 120958896808090) (lf 120958896808090)) (node (lf 68723839311917) (lf 999897534573559844) (lf 68723839311917) (lf 68723839311917)) (node (lf 134705812644005) (lf 129755660517446) (lf 134705812644005) (lf 134705812644005)) (lf 3195163)) (node (node (lf 1384489) (lf 9150548925446248644652) (lf 1384489) (lf 1384489)) (node (lf 1153027620231151800) (lf 8117197971152999383048) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16980484269) (lf 936845484885409824) (lf 16980484269) (lf 16980484269)) (lf 3211601)) (node (node (lf 103915460010125) (lf 1144031961552912470) (lf 103915460010125) (lf 103915460010125)) (node (lf 761941) (lf 96766418878476) (lf 761941) (lf 761941)) (node (lf 16980549813) (lf 8117459201921619902512) (lf 16980549813) (lf 16980549813)) (lf 116558433779736))))) (node (node (node (node (node (lf 286725) (lf 136349643374616) (lf 286725) (lf 286725)) (node (lf 1062952877965025420) (lf 9372063005305799114848) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 16376365269) (lf 122055186694156) (lf 16376365269) (lf 16376365269)) (node (lf 2023543) (lf 8191345257408394657840) (lf 2023543) (lf 2023543))) (node (node (lf 1812127763) (lf 16913072252) (lf 1812127763) (lf 1812127763)) (node (lf 2023609) (lf 11811577904) (lf 2023609) (lf 2023609)) (node (lf 123710025162911) (lf 8781650055176219508748) (lf 123710025162911) (lf 123710025162911)) (lf 9445881521099733975230)) (node (node (lf 52229017165851) (lf 6862999529118679597084) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570745373) (lf 1071946878650048548) (lf 68723570745373) (lf 68723570745373)) (node (lf 1099008066820260004) (lf 127557308317776) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3277089)) (node (node (lf 31338833158153) (lf 7084387492795500675124) (lf 31338833158153) (lf 31338833158153)) (node (lf 21743960068) (lf 9445363544462503018504) (lf 21743960068) (lf 21743960068)) (node (lf 110620845065368920025317422) (lf 1153018270220419104) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3162451))) (node (node (node (lf 106501) (lf 139648446742556) (lf 106501) (lf 106501)) (node (lf 35737416622121) (lf 140754065293363) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120967255) (lf 846753699786391564) (lf 8120967255) (lf 8120967255)) (node (lf 1153058410315284664) (lf 8191291226307494019142) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14429642887) (lf 136354743648356) (lf 14429642887) (lf 14429642887)) (node (lf 4362543129) (lf 15838576691) (lf 4362543129) (lf 4362543129)) (node (lf 53332689952801) (lf 130852219371546) (lf 53332689952801) (lf 53332689952801)) (lf 70926889590849)) (node (node (lf 10625756967207516225560) (lf 1008916278163537948) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 103915996946589) (lf 1062958375723958342) (lf 103915996946589) (lf 103915996946589)) (node (lf 1908841) (lf 130857722298476) (lf 1908841) (lf 1908841)) (lf 3359023)) (node (node (lf 101716168319113) (lf 963875880890449984) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107132035209) (lf 7674539163777948139528) (lf 128107132035209) (lf 128107132035209)) (node (lf 70926084202545) (lf 1062963868517138464) (lf 70926084202545) (lf 70926084202545)) (lf 3359079))) (node (node (node (lf 1237127) (lf 13423181868) (lf 1237127) (lf 1237127)) (node (lf 864788446912544936) (lf 9395658764) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8255168603) (lf 7674638245168773726220) (lf 8255168603) (lf 8255168603)) (node (lf 70926889361469) (lf 8781713137456840015942) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 10404369013426501156891) (lf 963880281621315608) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4094124059) (lf 1071941381091909658) (lf 4094124059) (lf 4094124059)) (node (lf 140752589668572) (lf 120957285662756) (lf 140752589668572) (lf 140752589668572)) (lf 141303956119745)) (node (node (lf 125906229436579) (lf 7896161319033439420456) (lf 125906229436579) (lf 125906229436579)) (node (lf 8523341855) (lf 999920075568562268) (lf 8523341855) (lf 8523341855)) (node (lf 136904835915977) (lf 8560081968405024210970) (lf 136904835915977) (lf 136904835915977)) (lf 3359035)) (node (node (lf 1342130966965354530) (lf 1117010368754810966) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1941645) (lf 8117360100739585015816) (lf 1941645) (lf 1941645)) (node (lf 2056437) (lf 8117360116132747804708) (lf 2056437) (lf 2056437)) (lf 3482023))) (node (node (node (lf 900812293645844612) (lf 125356808634426) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11363716799950966136882) (lf 990890333708189708) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 15101304989) (lf 8707754992490189996044) (lf 15101304989) (lf 15101304989)) (node (lf 9445872513900345000124) (lf 8781650099156684619868) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 51131384569883) (lf 1008889886931681304) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311931) (lf 129750358917152) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852597349) (lf 114361826410556) (lf 7852597349) (lf 7852597349)) (lf 3260681)) (node (node (lf 6912598055) (lf 810742498443296812) (lf 6912598055) (lf 6912598055)) (node (lf 70922862469153) (lf 1153049056546455603) (lf 70922862469153) (lf 70922862469153)) (node (lf 1941613) (lf 846766893925957664) (lf 1941613) (lf 1941613)) (lf 3211591)) (node (node (lf 59927477755949) (lf 9150548947436481200212) (lf 59927477755949) (lf 59927477755949)) (node (lf 15101206729) (lf 8707854069482969071624) (lf 15101206729) (lf 15101206729)) (node (lf 8121131061) (lf 8560280132286187012132) (lf 8121131061) (lf 8121131061)) (lf 3359103)))) (node (node (node (node (lf 1161947396767268868) (lf 98966515908636) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 4228259887) (lf 1117019159479058534) (lf 4228259887) (lf 4228259887)) (node (lf 122609976631495) (lf 140746884644876) (lf 122609976631495) (lf 122609976631495)) (node (lf 974935) (lf 9445723854422925869104) (lf 974935) (lf 974935))) (node (node (lf 14161240211) (lf 136353669906516) (lf 14161240211) (lf 14161240211)) (node (lf 1564839) (lf 12617932860) (lf 1564839) (lf 1564839)) (node (lf 123160269340830) (lf 9445777877827245113356) (lf 123160269340830) (lf 123160269340830)) (lf 70927023841401)) (node (node (lf 14966579355) (lf 810733702350274588) (lf 14966579355) (lf 14966579355)) (node (lf 106115557187765) (lf 1112511165563125808) (lf 106115557187765) (lf 106115557187765)) (node (lf 108203214782563847118798886) (lf 122060555403356) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3309861)) (node (node (lf 89464347826477860678582308) (lf 1135017069340753972) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1468229559387799623) (lf 96766150443016) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 17047609574) (lf 1062952873400696864) (lf 17047609574) (lf 17047609574)) (lf 3178845))) (node (node (node (lf 11074117765) (lf 94569274638376) (lf 11074117765) (lf 11074117765)) (node (lf 62125695672361) (lf 12013600776) (lf 62125695672361) (lf 62125695672361)) (node (lf 6510256153) (lf 999876089398689804) (lf 6510256153) (lf 6510256153)) (node (lf 8389615707) (lf 9445669823322025230406) (lf 8389615707) (lf 8389615707))) (node (node (lf 2214797335) (lf 139654620758136) (lf 2214797335) (lf 2214797335)) (node (lf 12953526453) (lf 15972810803) (lf 12953526453) (lf 12953526453)) (node (lf 6510321697) (lf 13288128544) (lf 6510321697) (lf 6510321697)) (lf 70926621089889)) (node (node (lf 319523) (lf 8265096193911231774748) (lf 319523) (lf 319523)) (node (lf 9298023808194401697964) (lf 1071965570952183878) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 66528037642343) (lf 936833390257373210) (lf 66528037642343) (lf 66528037642343)) (lf 3211569)) (node (node (lf 128105521225897) (lf 9371954901322555981888) (lf 128105521225897) (lf 128105521225897)) (node (lf 127556839325832) (lf 846751500763136008) (lf 127556839325832) (lf 127556839325832)) (node (lf 70926084186193) (lf 1044956066809085984) (lf 70926084186193) (lf 70926084186193)) (lf 3178861))) (node (node (node (lf 13356032135) (lf 11543642156) (lf 13356032135) (lf 13356032135)) (node (lf 105564995944616) (lf 76969236758540) (lf 105564995944616) (lf 105564995944616)) (node (lf 68725718605909) (lf 8707655913298387664908) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224768237) (lf 8707854109065387671632) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 102815008792731) (lf 1117002668952191000) (lf 102815008792731) (lf 102815008792731)) (node (lf 94905178124558541550665754) (lf 135802302988320) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6913040483) (lf 130852890460196) (lf 6913040483) (lf 6913040483)) (lf 1157564758855778496)) (node (node (lf 125906229469349) (lf 9150548923247225389096) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114341567) (lf 1071977664975962163) (lf 17114341567) (lf 17114341567)) (node (lf 136904835670185) (lf 8117459189826991996954) (lf 136904835670185) (lf 136904835670185)) (lf 3277117)) (node (node (lf 4094042157) (lf 1144037464077221984) (lf 4094042157) (lf 4094042157)) (node (lf 7449747535) (lf 7674737322161552801800) (lf 7449747535) (lf 7449747535)) (node (lf 2023651) (lf 7674737337554715590692) (lf 2023651) (lf 2023651)) (lf 3473779))) (node (node (node (lf 1155085) (lf 116561118134336) (lf 1155085) (lf 1155085)) (node (lf 846777897163571364) (lf 1044912087350706188) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1826911) (lf 8191291194421656813580) (lf 1826911) (lf 1826911)) (node (lf 2089087) (lf 9445777921807710224476) (lf 2089087) (lf 2089087))) (node (node (lf 51131384569869) (lf 1143997876692451352) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064438813) (lf 846766893926080548) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852564517) (lf 129754989428796) (lf 7852564517) (lf 7852564517)) (lf 3244301)) (node (node (lf 15503532199) (lf 864785693971841068) (lf 15503532199) (lf 15503532199)) (node (lf 141300197744817) (lf 76974940848136) (lf 141300197744817) (lf 141300197744817)) (node (lf 62129722662957) (lf 999889283538255904) (lf 62129722662957) (lf 62129722662957)) (lf 3162443)) (node (node (lf 59927477723149) (lf 9150611997831264501844) (lf 59927477723149) (lf 59927477723149)) (node (lf 6107619411) (lf 8781650052977196253192) (lf 6107619411) (lf 6107619411)) (node (lf 7852564533) (lf 8560289139485441769508) (lf 7852564533) (lf 7852564533)) (lf 85772107743256)))) (node (node (node (node (lf 1204359) (lf 116558702215196) (lf 1204359) (lf 1204359)) (node (lf 131403519221927) (lf 135798813253640) (lf 131403519221927) (lf 131403519221927)) (node (lf 1108007568553951430) (lf 7305604284502109274124) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023639) (lf 8560181066288524214332) (lf 2023639) (lf 2023639))) (node (node (lf 10268893331) (lf 125358687682646) (lf 10268893331) (lf 10268893331)) (node (lf 2023591) (lf 13959618640) (lf 2023591) (lf 2023591)) (node (lf 6510338141) (lf 90170288537626) (lf 6510338141) (lf 6510338141)) (lf 70927023808625)) (node (node (lf 35736342732825) (lf 8264979100320919928860) (lf 35736342732825) (lf 35736342732825)) (node (lf 103916399599773) (lf 1071960072789655603) (lf 103916399599773) (lf 103916399599773)) (node (lf 131407277777063) (lf 140752253354076) (lf 131407277777063) (lf 131407277777063)) (lf 3457321)) (node (node (lf 92919941079177) (lf 9298023806540972556346) (lf 92919941079177) (lf 92919941079177)) (node (lf 127008023060679) (lf 120955406614536) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129856946281) (lf 999907975236206624) (lf 62129856946281) (lf 62129856946281)) (lf 3293533))) (node (node (node (lf 2617319431) (lf 116559507521576) (lf 2617319431) (lf 2617319431)) (node (lf 11216124826914795126824) (lf 990866690986631176) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1549291054145634328) (lf 1152998479010988044) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 17114833147) (lf 8781641079862801956934) (lf 17114833147) (lf 17114833147))) (node (node (lf 12349284502) (lf 7822194189957278826520) (lf 12349284502) (lf 12349284502)) (node (lf 12953526441) (lf 17181335680) (lf 12953526441) (lf 12953526441)) (node (lf 6510223393) (lf 15570108448) (lf 6510223393) (lf 6510223393)) (lf 116061638510497148122693696)) (node (node (lf 1351717) (lf 9371954881531346681884) (lf 1351717) (lf 1351717)) (node (lf 9298023808193998979228) (lf 990906273405468723) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 62129454227497) (lf 1071941381091754010) (lf 62129454227497) (lf 62129454227497)) (lf 3375413)) (node (node (lf 8560118009301034123428) (lf 9298276011418640646208) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 876623) (lf 999873890375434248) (lf 876623) (lf 876623)) (node (lf 70926084153393) (lf 1062971565098647584) (lf 70926084153393) (lf 70926084153393)) (lf 3309933))) (node (node (node (lf 1188972292462395396) (lf 11677859886) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 417827) (lf 1112492471449255948) (lf 417827) (lf 417827)) (node (lf 68725718556701) (lf 8560136003903971360780) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224719037) (lf 8781650092559614853200) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 102265051635858) (lf 8412670144302153367576) (lf 102265051635858) (lf 102265051635858)) (node (lf 138001528610971) (lf 135803645329440) (lf 138001528610971) (lf 138001528610971)) (node (lf 15504007331) (lf 114361021104176) (lf 15504007331) (lf 15504007331)) (lf 3252619)) (node (node (lf 6641602578041397330052) (lf 1026913081534218280) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819226783) (lf 1153057309057876060) (lf 12819226783) (lf 12819226783)) (node (lf 1117020816129196200) (lf 8781587012478017601562) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3547567)) (node (node (lf 3020201997) (lf 126457259884646) (lf 3020201997) (lf 3020201997)) (node (lf 1712209) (lf 8707754990291166740488) (lf 1712209) (lf 1712209)) (node (lf 2056371) (lf 8707755005684329529380) (lf 2056371) (lf 2056371)) (lf 3408249))) (node (node (node (lf 1206988891270258692) (lf 136352327729216) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 466995) (lf 1071933685114978316) (lf 466995) (lf 466995)) (node (lf 69825498701855) (lf 9445669791436188024844) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304358985967) (lf 8707908159957497610334) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 121508719730829) (lf 6641602571436743295004) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738221977629) (lf 1112503468176310308) (lf 35738221977629) (lf 35738221977629)) (node (lf 130307497681061) (lf 120959567364166) (lf 130307497681061) (lf 130307497681061)) (lf 3490067)) (node (node (lf 15503581351) (lf 1117002670294368300) (lf 15503581351) (lf 15503581351)) (node (lf 141300197695665) (lf 6936606350433440595976) (lf 141300197695665) (lf 141300197695665)) (node (lf 13429788191944845590572) (lf 1153011673150554144) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3293515)) (node (node (lf 103915728511117) (lf 9150593984532266614870) (lf 103915728511117) (lf 103915728511117)) (node (lf 117661972979858) (lf 84671790792716) (lf 117661972979858) (lf 117661972979858)) (node (lf 16712114357) (lf 8781695104366632828964) (lf 16712114357) (lf 16712114357)) (lf 102264782405656)))) (node (node (node (node (lf 872488965) (lf 126454307012636) (lf 872488965) (lf 872488965)) (node (lf 16040452263) (lf 135804450734131) (lf 16040452263) (lf 16040452263)) (node (lf 9076798001593970114710) (lf 8559982881516640485388) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283625) (lf 8781641074365243818044) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10671546515) (lf 15033303136) (lf 10671546515) (lf 10671546515)) (node (lf 4362543157) (lf 16577691740) (lf 4362543157) (lf 4362543157)) (node (lf 6510338129) (lf 114359544709146) (lf 6510338129) (lf 6510338129)) (lf 70927023743041)) (node (node (lf 10625612834976808796184) (lf 864776897878818844) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115557138589) (lf 990900781685899334) (lf 106115557138589) (lf 106115557138589)) (node (lf 9076870068535266394278) (lf 140752387571806) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3244331)) (node (node (lf 128104447402121) (lf 8412670166292385923136) (lf 128104447402121) (lf 128104447402121)) (node (lf 126458200121478) (lf 130851011411976) (lf 126458200121478) (lf 126458200121478)) (node (lf 70926084202601) (lf 1153030364848504864) (lf 70926084202601) (lf 70926084202601)) (lf 3318163))) (node (node (node (lf 1122439) (lf 136350717116456) (lf 1122439) (lf 1122439)) (node (lf 106114751783085) (lf 1062947927477813256) (lf 106114751783085) (lf 106114751783085)) (node (lf 6241869907) (lf 8560027917512914272268) (lf 6241869907) (lf 6241869907)) (node (lf 2072701) (lf 8781650087062056714310) (lf 2072701) (lf 2072701))) (node (node (lf 1269787) (lf 8264952076524132401176) (lf 1269787) (lf 1269787)) (node (lf 16711622825) (lf 936833390257528858) (lf 16711622825) (lf 16711622825)) (node (lf 141302345490653) (lf 96768029491236) (lf 141302345490653) (lf 141302345490653)) (lf 141304358969537)) (node (node (lf 88255274414894044026257412) (lf 1008916278968844328) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523358271) (lf 1112518864292118608) (lf 8523358271) (lf 8523358271)) (node (lf 13282160193960349040680) (lf 8117306067439661121562) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3359031)) (node (node (lf 8560118009301034107016) (lf 116561655234644) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1941713) (lf 7674584199774221926408) (lf 1941713) (lf 1941713)) (node (lf 958515) (lf 1153051255569743904) (lf 958515) (lf 958515)) (lf 3285391))) (node (node (node (lf 110512261111941) (lf 12080513076) (lf 110512261111941) (lf 110512261111941)) (node (lf 1466531) (lf 1112497969007476748) (lf 1466531) (lf 1466531)) (node (lf 12839492372788973043740) (lf 7674737324360576057356) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139104664527037) (lf 9445795929609149972560) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 33537319477275) (lf 8265105198911463276568) (lf 33537319477275) (lf 33537319477275)) (node (lf 1548349) (lf 135804584968224) (lf 1548349) (lf 1548349)) (node (lf 7315693667) (lf 129754184122416) (lf 7315693667) (lf 7315693667)) (lf 3383707)) (node (node (lf 8412526040113556504708) (lf 1116985074618597416) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738356260897) (lf 1071978769118249054) (lf 35738356260897) (lf 35738356260897)) (node (lf 7449960547) (lf 8707854079378573721626) (lf 7449960547) (lf 7449960547)) (lf 3260741)) (node (node (lf 7315234829) (lf 139651399532656) (lf 7315234829) (lf 7315234829)) (node (lf 184725470322766) (lf 8707800026287440527368) (lf 184725470322766) (lf 184725470322766)) (node (lf 9224480056518695862450) (lf 8191291207615796346916) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3219847))) (node (node (node (lf 1294470) (lf 15034024032) (lf 1294470) (lf 1294470)) (node (lf 1515699) (lf 12013748250) (lf 1515699) (lf 1515699)) (node (lf 105784551419033653416149022) (lf 8781641047976964751372) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 140204578824383)) (node (node (lf 990895282651873420) (lf 7822194192156302082076) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 68723839311901) (lf 1044925280483172388) (lf 68723839311901) (lf 68723839311901)) (node (lf 134706081079461) (lf 130855172161606) (lf 134706081079461) (lf 134706081079461)) (lf 3277083)) (node (node (lf 22542605918217) (lf 1008900882047959084) (lf 22542605918217) (lf 22542605918217)) (node (lf 1153027620231151792) (lf 8190984947447971807240) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 138554371768492) (lf 990888681219162144) (lf 138554371768492) (lf 138554371768492)) (lf 3244369)) (node (node (lf 130304812884133) (lf 1117015860944175200) (lf 130304812884133) (lf 130304812884133)) (node (lf 134155184283858) (lf 103363488743436) (lf 134155184283858) (lf 134155184283858)) (node (lf 16443547861) (lf 8191246178216592326704) (lf 16443547861) (lf 16443547861)) (lf 117657945423896))))) (node (node (node (node (node (lf 155655) (lf 138548666662936) (lf 155655) (lf 155655)) (node (lf 1062952877763625100) (lf 1035953266137808996) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1761367) (lf 127552744914956) (lf 1761367) (lf 1761367)) (node (lf 991351) (lf 8560280138883256778800) (lf 991351) (lf 991351))) (node (node (lf 10109185075051814371347) (lf 123159530176596) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1564851) (lf 12013928496) (lf 1564851) (lf 1564851)) (node (lf 140202833862815) (lf 9445732841830971326476) (lf 140202833862815) (lf 140202833862815)) (lf 9445881518900173848766)) (node (node (lf 10671579287) (lf 7084360458003596869660) (lf 10671579287) (lf 10671579287)) (node (lf 95509714830349899919622172) (lf 1153019921904435236) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1099008067021611172) (lf 129756331606096) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3293473)) (node (node (lf 57727112224777) (lf 900822192135553076) (lf 57727112224777) (lf 57727112224777)) (node (lf 21744091140) (lf 84671522357256) (lf 21744091140) (lf 21744091140)) (node (lf 110621361578709332567638062) (lf 891816085010481184) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3211609))) (node (node (node (lf 303109) (lf 117658348077086) (lf 303109) (lf 303109)) (node (lf 62125695688745) (lf 630578718045208584) (lf 62125695688745) (lf 62125695688745)) (node (lf 6510272537) (lf 891789696731185164) (lf 6510272537) (lf 6510272537)) (node (lf 1121531563521933496) (lf 8560226107782356140102) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 7895918115861830975622) (lf 16643981424) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825541145) (lf 15839158380) (lf 3825541145) (lf 3825541145)) (node (lf 70925010329633) (lf 11006148640) (lf 70925010329633) (lf 70925010329633)) (lf 70926889525345)) (node (node (lf 10625756967207516209176) (lf 1026930676673052700) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139100905971869) (lf 1112518863621029958) (lf 139100905971869) (lf 139100905971869)) (node (lf 62129454243941) (lf 140753327095916) (lf 62129454243941) (lf 62129454243941)) (lf 3440943)) (node (node (lf 128105521160357) (lf 1008911877164236864) (lf 128105521160357) (lf 128105521160357)) (node (lf 127557309112518) (lf 8117261021547782684680) (lf 127557309112518) (lf 127557309112518)) (node (lf 62129856716849) (lf 1071971067906097184) (lf 62129856716849) (lf 62129856716849)) (lf 3408231))) (node (node (node (lf 1368199) (lf 116559775957036) (lf 1368199) (lf 1368199)) (node (lf 97318457409704) (lf 12013633548) (lf 97318457409704) (lf 97318457409704)) (node (lf 6376087579) (lf 8117360102938608271372) (lf 6376087579) (lf 6376087579)) (node (lf 68726792364093) (lf 9445795924111591833670) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10404369013426366930962) (lf 1008916277895102488) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8254890043) (lf 90163376324640) (lf 8254890043) (lf 8254890043)) (node (lf 1153045214564942032) (lf 122056797306916) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 1157564759124410592)) (node (node (lf 99517413531813) (lf 8265096200508301541416) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575611) (lf 1044956071842349148) (lf 12953575611) (lf 12953575611)) (node (lf 136904835899593) (lf 8560136011600552755226) (lf 136904835899593) (lf 136904835899593)) (lf 3391803)) (node (node (lf 1342130966965370914) (lf 1135024767264325718) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 129757137731724) (lf 7305757404690416893960) (lf 129757137731724) (lf 129757137731724)) (node (lf 2007267) (lf 8191147092427720228900) (lf 2007267) (lf 2007267)) (lf 3539313))) (node (node (node (lf 7379454317793297612932) (lf 12483166266) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11363716797751741530148) (lf 1112511163147206668) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 139103322218653) (lf 8781541968785162420236) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872513899808129212) (lf 9445732885811436437596) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 33537319477261) (lf 9150593950447406153752) (lf 33537319477261) (lf 33537319477261)) (node (lf 33539064504365) (lf 135805524607008) (lf 33539064504365) (lf 33539064504365)) (node (lf 7047258149) (lf 120958896275516) (lf 7047258149) (lf 7047258149)) (lf 3326217)) (node (node (lf 11342766243) (lf 9297969755648862617644) (lf 11342766243) (lf 11342766243)) (node (lf 96718788228421268288241712) (lf 1153049059969204328) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 62129722712165) (lf 891802890870751264) (lf 62129722712165) (lf 62129722712165)) (lf 3227975)) (node (node (lf 59926672416781) (lf 1008922872280514644) (lf 59926672416781) (lf 59926672416781)) (node (lf 15034097864) (lf 8781641045777941495816) (lf 15034097864) (lf 15034097864)) (node (lf 8389566565) (lf 8707854084876131860516) (lf 8389566565) (lf 8389566565)) (lf 3383707)))) (node (node (node (node (lf 1106053) (lf 102265050841116) (lf 1106053) (lf 1106053)) (node (lf 7449485359) (lf 1135043453861691504) (lf 7449485359) (lf 7449485359)) (node (lf 122609976631447) (lf 693631310576697356) (lf 122609976631447) (lf 122609976631447)) (node (lf 2040055) (lf 8707863098672456384560) (lf 2040055) (lf 2040055))) (node (node (lf 945853788618670227) (lf 138552693194836) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1564823) (lf 13289021510) (lf 1564823) (lf 1564823)) (node (lf 139653010940062) (lf 8781713105571002810380) (lf 139653010940062) (lf 139653010940062)) (lf 70927023841393)) (node (node (lf 14966579351) (lf 9150395794262824747036) (lf 14966579351) (lf 14966579351)) (node (lf 106115557187741) (lf 891816085010481203) (lf 106115557187741) (lf 106115557187741)) (node (lf 108203214755541699262988326) (lf 127558113624156) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3326245)) (node (node (lf 89464347826474012186542088) (lf 8265096207105371308084) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1468220762757849094) (lf 103363220307976) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 16040902830) (lf 1071960072789655584) (lf 16040902830) (lf 16040902830)) (lf 3195229))) (node (node (node (lf 90169349832837) (lf 98967321215016) (lf 90169349832837) (lf 90169349832837)) (node (lf 62126769446957) (lf 74770213502984) (lf 62126769446957) (lf 62126769446957)) (node (lf 8120868889) (lf 1044912086343483404) (lf 8120868889) (lf 8120868889)) (node (lf 8389615675) (lf 8191345269503022563398) (lf 8389615675) (lf 8389615675))) (node (node (lf 31338296188937) (lf 139654889193596) (lf 31338296188937) (lf 31338296188937)) (node (lf 12416622761) (lf 15973376110) (lf 12416622761) (lf 12416622761)) (node (lf 70925010313297) (lf 13959299104) (lf 70925010313297) (lf 70925010313297)) (lf 70926621089857)) (node (node (lf 11208532131) (lf 1008892085954936860) (lf 11208532131) (lf 11208532131)) (node (lf 9298023808194401697948) (lf 1112519963132674118) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 62129454243881) (lf 990876586591125530) (lf 62129454243881) (lf 62129454243881)) (lf 3244337)) (node (node (lf 128104984289417) (lf 1116998268758130752) (lf 128104984289417) (lf 128104984289417)) (node (lf 1044949476249747592) (lf 891787497707929608) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 70926084186161) (lf 1062970465587003424) (lf 70926084186161) (lf 70926084186161)) (lf 3195245))) (node (node (node (lf 1122313) (lf 136350985551916) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 76973800161292) (lf 1466419) (lf 1466419)) (node (lf 68725987057749) (lf 8781442889593360089100) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224768189) (lf 8781641085360360095824) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 102814874558611) (lf 1135017067461705752) (lf 102814874558611) (lf 102814874558611)) (node (lf 105016045559963) (lf 108863664209952) (lf 105016045559963) (lf 105016045559963)) (node (lf 7181492323) (lf 140748495257636) (lf 7181492323) (lf 7181492323)) (lf 1157563659344150720)) (node (node (lf 125905424130181) (lf 1008898683024703528) (lf 125905424130181) (lf 125905424130181)) (node (lf 12819325103) (lf 1071977669606621276) (lf 12819325103) (lf 12819325103)) (node (lf 1117020816129425576) (lf 8707755000186771390490) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3309885)) (node (node (lf 3288702989) (lf 1035953272043389028) (lf 3288702989) (lf 3288702989)) (node (lf 6375989319) (lf 8117459179931387346952) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 8117459195324550135844) (lf 2023603) (lf 2023603)) (lf 3506547))) (node (node (node (lf 147336437276676) (lf 123158187999296) (lf 147336437276676) (lf 147336437276676)) (node (lf 1098981675520925874) (lf 1112516660705427468) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 53332690034775) (lf 8560226075896518934540) (lf 53332690034775) (lf 53332690034775)) (node (lf 70927023726687) (lf 8781713149551467921500) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 103914386186381) (lf 9372062965723380514840) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570860077) (lf 891811143516471332) (lf 68723570860077) (lf 68723570860077)) (node (lf 107598678076773038304280612) (lf 130854501072956) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260685)) (node (node (lf 11745419427) (lf 9298023798844391161900) (lf 11745419427) (lf 11745419427)) (node (lf 106115557171377) (lf 5682227753418909384712) (lf 106115557171377) (lf 106115557171377)) (node (lf 13429788193594314408036) (lf 1044925280483049504) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3195211)) (node (node (lf 103915728511141) (lf 1135023662652325972) (lf 103915728511141) (lf 103915728511141)) (node (lf 12470404365078758055954) (lf 9445732839631948070920) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 7852433461) (lf 8707863092075386617892) (lf 7852433461) (lf 7852433461)) (lf 92369177608216)))) (node (node (node (node (lf 1335431) (lf 117658213859356) (lf 1335431) (lf 1335431)) (node (lf 12819243183) (lf 16576307232) (lf 12819243183) (lf 12819243183)) (node (lf 1108007568553951382) (lf 7674539165976971395084) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2039929) (lf 8707755018878469062716) (lf 2039929) (lf 2039929))) (node (node (lf 10671562903) (lf 14362214486) (lf 10671562903) (lf 10671562903)) (node (lf 2023575) (lf 16577593424) (lf 2023575) (lf 2023575)) (node (lf 53332690051153) (lf 96767358402586) (lf 53332690051153) (lf 53332690051153)) (lf 70927023808609)) (node (node (lf 53328528777241) (lf 837755300114546716) (lf 53328528777241) (lf 53328528777241)) (node (lf 139100906021037) (lf 936857586157355078) (lf 139100906021037) (lf 139100906021037)) (node (lf 128108608413863) (lf 127558247841886) (lf 128108608413863) (lf 128108608413863)) (lf 3522857)) (node (node (lf 128104447402149) (lf 1135017069743407162) (lf 128104447402149) (lf 128104447402149)) (node (lf 127007083520135) (lf 122054918258696) (lf 127007083520135) (lf 127007083520135)) (node (lf 70926084202605) (lf 1044943972181000224) (lf 70926084202605) (lf 70926084202605)) (lf 3342685))) (node (node (node (lf 4764803079) (lf 123156577386536) (lf 4764803079) (lf 4764803079)) (node (lf 11216124835161333678124) (lf 990890333439754248) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1549304248956272664) (lf 6493992581253686394892) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16980598971) (lf 9445723866517553774662) (lf 16980598971) (lf 16980598971))) (node (node (lf 101165338640520) (lf 7895981166252251250712) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953526425) (lf 84665818152986) (lf 12953526425) (lf 12953526425)) (node (lf 8657838113) (lf 15838576672) (lf 8657838113) (lf 8657838113)) (lf 141304359002361)) (node (node (lf 55528357437477) (lf 1116978477548830748) (lf 55528357437477) (lf 55528357437477)) (node (lf 4362592315) (lf 990906279244038224) (lf 4362592315) (lf 4362592315)) (node (lf 66527500738601) (lf 6493992588950267789338) (lf 66527500738601) (lf 66527500738601)) (lf 3391797)) (node (node (lf 8560081976655523119240) (lf 9372062987713613070400) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 876635) (lf 1062924286098145288) (lf 876635) (lf 876635)) (node (lf 62129454063665) (lf 1062977062656868384) (lf 62129454063665) (lf 62129454063665)) (lf 3342701))) (node (node (node (lf 9740061028098481635332) (lf 102266661453876) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 417811) (lf 891789696731340812) (lf 417811) (lf 417811)) (node (lf 12839492374438441861204) (lf 8707709956493916209164) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224653533) (lf 9445732879214366670928) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 102265185853586) (lf 954846691403137048) (lf 102265185853586) (lf 102265185853586)) (node (lf 855787295844221082) (lf 120952453488672) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 126459139874978) (lf 120958090969136) (lf 126459139874978) (lf 126459139874978)) (lf 3318163)) (node (node (lf 8412526040113757855906) (lf 9150611973642008690728) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114325167) (lf 1044957171353976926) (lf 17114325167) (lf 17114325167)) (node (lf 1117020815994978472) (lf 9445669799132769419290) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3178821)) (node (node (lf 7315234853) (lf 1117019164847833190) (lf 7315234853) (lf 7315234853)) (node (lf 62128917192783) (lf 8781541966586139164680) (lf 62128917192783) (lf 62128917192783)) (node (lf 1859795) (lf 8781541981979301953572) (lf 1859795) (lf 1859795)) (lf 3449251))) (node (node (node (lf 11611119757) (lf 138551351017536) (lf 11611119757) (lf 11611119757)) (node (lf 466983) (lf 1112519959240359948) (lf 466983) (lf 466983)) (node (lf 69825364451415) (lf 8191345237617185357836) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304358887647) (lf 8781713156148537688168) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 103364630364300) (lf 6862963500321660567580) (lf 103364630364300) (lf 103364630364300)) (node (lf 68723839311925) (lf 990882084149420068) (lf 68723839311925) (lf 68723839311925)) (node (lf 134706081112293) (lf 122059079008326) (lf 134706081112293) (lf 134706081112293)) (lf 3227927)) (node (node (lf 15503515783) (lf 7896161321232462676012) (lf 15503515783) (lf 15503515783)) (node (lf 869299194305118384) (lf 7305541231908302716936) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16980484325) (lf 846773490995822624) (lf 16980484325) (lf 16980484325)) (lf 3342667)) (node (node (lf 130304812916909) (lf 9371954913417183887446) (lf 130304812916909) (lf 130304812916909)) (node (lf 1744981) (lf 9395503116) (lf 1744981) (lf 1744981)) (node (lf 16980549861) (lf 8781713118765142343716) (lf 16980549861) (lf 16980549861)) (lf 105563317338136)))) (node (node (node (node (lf 2483101701) (lf 10469900316) (lf 2483101701) (lf 2483101701)) (node (lf 16040583343) (lf 135805256138803) (lf 16040583343) (lf 16040583343)) (node (lf 6510272597) (lf 8707556834106585333772) (lf 6510272597) (lf 6510272597)) (node (lf 141303956185273) (lf 8781713131959281877052) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14429642899) (lf 136354475212896) (lf 14429642899) (lf 14429642899)) (node (lf 3825639465) (lf 14899634270) (lf 3825639465) (lf 3825639465)) (node (lf 8657838175) (lf 120956614574106) (lf 8657838175) (lf 8657838175)) (lf 70927023611969)) (node (node (lf 10625756950164884652056) (lf 9150449837458353291292) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139101174472885) (lf 990900777659367494) (lf 139101174472885) (lf 139101174472885)) (node (lf 9076843046387410583718) (lf 129757942218856) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3260715)) (node (node (lf 101716705222821) (lf 954868681635692608) (lf 101716705222821) (lf 101716705222821)) (node (lf 128107132035271) (lf 140746616209416) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129856913489) (lf 990906273405468704) (lf 62129856913489) (lf 62129856913489)) (lf 3514795))) (node (node (node (lf 10134560903) (lf 98967589650476) (lf 10134560903) (lf 10134560903)) (node (lf 106114751783081) (lf 1071931485487259656) (lf 106114751783081) (lf 106114751783081)) (node (lf 8255152219) (lf 8707601870102859120652) (lf 8255152219) (lf 8255152219)) (node (lf 68727732019261) (lf 9445732873716808532038) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 50029859676187) (lf 900825488791437336) (lf 50029859676187) (lf 50029859676187)) (node (lf 16711622809) (lf 936833392875012122) (lf 16711622809) (lf 16711622809)) (node (lf 141302345490641) (lf 103365099356196) (lf 141302345490641) (lf 141302345490641)) (lf 141304224751841)) (node (node (lf 95119098552483) (lf 1026930677478359080) (lf 95119098552483) (lf 95119098552483)) (node (lf 4228341807) (lf 1071971067906097203) (lf 4228341807) (lf 4228341807)) (node (lf 13282196226605860044840) (lf 8560027925209495666714) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3408183)) (node (node (lf 1342104577880981538) (lf 1117009269243183188) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1712269) (lf 8117306057544056471560) (lf 1712269) (lf 1712269)) (node (lf 811059) (lf 1153052355081388064) (lf 811059) (lf 811059)) (lf 3309935))) (node (node (node (lf 110512261243017) (lf 138550545711156) (lf 110512261243017) (lf 110512261243017)) (node (lf 1466515) (lf 936825693676134412) (lf 1466515) (lf 1466515)) (node (lf 12839492374438441811996) (lf 8117459182130410602508) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139104664395965) (lf 9445804936808404729936) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 51129505521691) (lf 963853890657894424) (lf 51129505521691) (lf 51129505521691)) (node (lf 35738222026805) (lf 135805256138784) (lf 35738222026805) (lf 35738222026805)) (node (lf 6778806309) (lf 130853695766576) (lf 6778806309) (lf 6778806309)) (lf 3178761)) (node (node (lf 8412526040113757855876) (lf 783720900679024684) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 35738221944865) (lf 1112519964743286878) (lf 35738221944865) (lf 35738221944865)) (node (lf 8255299691) (lf 8781641055673546145818) (lf 8255299691) (lf 8255299691)) (lf 3293509)) (node (node (lf 26941055082509) (lf 1135043458961997944) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513271053890756686) (lf 8781587002582412951560) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8389599349) (lf 8707800041680603316260) (lf 8389599349) (lf 8389599349)) (lf 3375485))) (node (node (node (lf 1425542) (lf 15302459492) (lf 1425542) (lf 1425542)) (node (lf 1564857) (lf 417824) (lf 1564857) (lf 1564857)) (node (lf 105785658228184424664121374) (lf 9445723834631716569100) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 140203773386943)) (node (node (lf 990895282651873420) (lf 8264916049926136627228) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 33538661785629) (lf 1044933530847346724) (lf 33538661785629) (lf 33538661785629)) (node (lf 1099008067021611234) (lf 140750776959046) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3326235)) (node (node (lf 26940786663433) (lf 9371954890327439704108) (lf 26940786663433) (lf 26940786663433)) (node (lf 1153027620231119024) (lf 8559919828922833928200) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1957999) (lf 999895880608120864) (lf 1957999) (lf 1957999)) (lf 3260753)) (node (node (lf 130303739076749) (lf 1135030259722092640) (lf 130303739076749) (lf 130303739076749)) (node (lf 14765695186) (lf 108861046964236) (lf 14765695186) (lf 14765695186)) (node (lf 16443547829) (lf 8560181059691454447664) (lf 16443547829) (lf 16443547829)) (lf 123155503644696))))))
set_option maxRecDepth 524288 in
private def p26936 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33de6718e13079633da7c8c0b102393e363de87049f171cb411b472b8e321f6c3954f838fba1e3a709ce131ef60ed47c1857319f53e2611b82090b213e0e08687b30f7a1d34656835f1f06037464d4f83860e0b1464d4e139c26338a7b2c6150831384e1e58f891eca384c3d787dd0ef63dd625a83e29ecb3e247bd8f75076a0ecc7c18cfb0ae61ecc3de87931eca3e3471b4f659ef63e2c7b28f8f8cee123a7c6c4b11eed3d967bd83b5092633ec2b987af0fba3d927c5c3cd076a0ecc7228e350ae612c407587b31d6e116a7c1cf7b1eea0f0c7c14f89879a3dec7ba83cb1b3a361c6ca8d9b0cee1ebc3ee877b091e124c1f14f87876a08247c2c2c503853e0e7bf835f1ed21f743968f81846e08240404f7d8cee3df27bfc3cb079a0ed46ce8d951b363d5c33b8d931efb12f42474f7b839a074470b4f7989720f8a7bbc0eb08b53dd61da8cfb0ae61ebc3ee877b1ee53d8e00e8f629bab385c1118c651ed21f743968237047208240bd8083002a003c00b803d17aa00740c080711baa1bc43ce874f1eea036407080d11a9d3dd61858261040a05527b9c4b307c53da67b48f71807a01f27b7c0e700e53db63798f6b8ea21e0c1f14e13876a38ec7b58e129b0f0ed46cc8d871ed707942b94f698dd61ebc1da857317aa31947b3c01d00e13d963bd83e29ec70ed47a24f618c2a18442484f5f8c2a184424545d98512176428e4f5d8a26163a29ec53d070d3d6e03786e90dd61f6c3ee86f90dc2030c00380549eb3007402a4f579b323d346134d2b821a34aa37ec7bd0df93d5637487db1ea71be47a8c2c50189193e32786550bb93b260c18ec89e9f144c2c64f459e8a01c2121c1ef04853d3632381ed01da3d2e2b98f499d2201ca7a3c25f04ba006a7a2ce910ae53d0e3ce87b50ae53d0625484b51b553b1e00e818b1d8d3cfe3ce87309e7b19dc36344ab8956395e72b8f3b893a12a47334e578956394424a8e568957127c25984ab1c913ce60328063057602d279bc1631cf93cd625883e29e671e743da4f31857602e2797c09f082d3b6630883531db11a1630886849e5b0af40dd4f2b84b20ac413742d784b60b5a794cc2301c635f23bbc77707713c9e0128f2587b63c8e1c28f218eb21dea78fc0251e3b01c478dc3db1e331bcc3a8878285af0d4416b4379869a0de2312c60f0c49101630784049e2f1f4c37146298c1e18a278ac7dd0f5d3a8e3078ea29e270afc7514f11812e02d26a1c0e91a850b3612982cc8fcb1f9c3f24f0f8c1e0af43114f0d851e0dfa785c7611e130fec1c247598fba1d62783c7e9070d3c1674986e89e07009477f806e880b15342024f0180e23bfe1c28efd8de61d443b047538ea61d543f147458fce1d12278c4f10bb93b5e30782bd1dad3bee30785490c453be62dc85af0b4a396a77bc3570b1d1cf60c6827b0e7a1c4239dc0ed19d51b6e36d873a84cb094413246818c2218d43404ef584b20c7c15685fb04dd1c563e287149de70ab40ad427384b209ca778c259055a09ba64cc0db19313bbe76d87d49ddb047c775c6eb1dd31f743814ee79932038c6734ee58bf61992771c6db0ea53b866ad8c7901b636b276fc4d109fd1ea63e287a88f93183c2fa82b30c451b7636e87c90b813b76268851e9db71f8439b4ed98c721a123d2c7e70f493b5e2f886229dab03a464945d58baa0a62769c51505313b4607180db1961284612d86110c721772138c25904e1254609b818c929b1e943f38710929707742ad85728cd7025405b4179825e05e2136c25904d9199e33585c50ccd238e30785f311b9141e12d82d68a03183c47143818c2605c426a851c817714042e38506816702ec14180b286fb0e0413f837c929326bc50786931421251e15b80b88f570dd41b682988a7b1d7c29e86d78dae1eaa470ceb91d7a1fa63d8875b8fa61d6a3ebc2b503760a341bc4787857218a23a0c7590fba1e1a393c21104f61c9c3eb87408e53183c202c2bd0c510ffe1ff85c9080919ce2e285d307f90d0e30483430ce608443f487c50e5106f612f809d1d1906de0db82810379237615e862691b3237446c88e1083e239a4a2c2bf0c51238e15f8626885710ac4a68951083e2522215c42b129610844a3442b884a10ac4a248dd91a2237421088d291a3109421588d091b723bc471842111b53b3e0ba84d10a393b362f986209d97028c2448359082e174c3424ec98046077c763c071046a3b1637587dd0e593b0e03e807f00ca018c051835505763a32760c5ab1d713afe3ed87189d7b138401083869d7701c436ac6ed0daa1d6c1c34eb989c215c275bc7bd0f253ad627583869d6713ac01383869d63007c0c380549d5f1b5c3904ead804e0e1c09e8eab8ebe1c363ce870c9d531f7438d470b80461c2c0384ea7806e0152752c561041e0702751c5f10c493a860d780649d3f1f843e547638fb61d8a74ec59b0ae13a6e2ad85708e7b1f9c39e4e998342019274bc7190fb61ba274ac1a900c93a3e1ac86351d1d3a4e3ed86f89d231ed43ce86f08e1704ec37687d30e153a3e30884870d721a12746c61302da0a62745c141029e006a506c2b7016925760ba852292b72574506853512b52576293852b12b93a2629389d89d0f05b428e4e858a4e13342774e83835a066c14c4e8180960e7273fc29d05be0d9a73ec4cd0a19052609f81490035) (q (ReplayFast.packedGroup 6 0xdc1af83c907a2396c33b848f0922124c20380b1024e1c1c384879d0ea21cc43b582370726082428485928bdf031c00581c488bb119c39786b50dc60f24086845d01ba03ac6a8445d8dc60434081835f03ca0f241da83b31fae3f8c2b987af0f661f743de87030e5a1d343c983071fa611741af830b0bde0c1c1e48237047204741048f690e6e3d245d24737853e0cfc0b082510156060413387370fc21cfc13d82c5157d3f8e1af8223076618f432186471ca235447e98fdf818a1be43ed87011a56124c09146e387921b8c7a8c0eb1a011b8e1af81e5076a3f7c7f183c907a23dc47ef8fe506be07941da86430c8e3d447288bd9092619dc01b849101621b8c203812702f6062c38187091c961f743a887af0ed621cc2b883930d8a1364284854e9fcb0d7c0f283b51c9e191c7f1c5730f5e1ecc3ee87bd0e5a1d3411b830704120b047f0c083002a035a7efc0fb103d3d461e486470c86394431e8f509fbb0b146ab4fd3858a35427c0c01702b13d461118d2a8fd7005c0aa46b59f9e1cba233cf511f0213243978fd10e5e3d447c08fcf09260f2423386b5021a3f4a35ac0d903ca0d7c39783c9076a3d8468586430ae61ebc3ee87eb0d6a19b42488fd301a23f6e04680890831119e3978f511f02088c1be8fcf06be24741e484671a16190c4d84f818e5e3d4425e8fcc982f037460b4f518e5e3d447e68f811fa13f6618380c51d261d2a7e8c3c91a0d3e061da81e51f9e0d7c7ea85730f5e1ecc3ee87bd0e5a1d347c0810d07923f427ebc3d1079234227eac3c90c86342a7b7c37d1f593d4639783c91ea2341a7aac0dd0766078c7aa8f6e9ea31cbc7a883cf0792340c1da81e50ae61ecc3de874d07a20f247e78d091efa04347e8cfd306be3f427e9c0dd19393f4618382c519393f3e1e48cae9ea30f0c7a84fcd879e0f246814f518e5e18f40f283cf07923d446368da1004a0d7c07380710de21bac3ce87dd0e621c0c11b82090102040c08e8123085a3c0a7a8c3d10792088c7a88d2b18e53d461e883c904463d44695c6771a553d460f283b31b4e0d7c0738f6f0de21ba43ce87db0e621be411b82090102040c0868f511aa93f2e3de86e49f9300942708eba9f8f12b422c4fc5870a113c44e4f39812e3ce27e1c0b100b13f0625080b1023d3efe1d983fb07c611647dbcf830ef51cbe3978ce29edb1ebc3ee877a9a571b2c36382b906ee04442474cf7804a3db403840b7856e0ddc14780b68e5f33dc6958fb719f51b8e1af80b104721cbc02dc7d30dc6016602d800100b13ef608680fc9f770fec7814fb9851e0dda783ceb909c23c1a695c3bb1a55251e04b89469f2b1f6c3ab4f8982d208827b5c25b05b134ae6798cf7079634ac7b58f889f230afc14c4f899c5e191c71d4f6b99ee34ac7c883cd1ef63e54081810d1ed636647198e451c8e0d7c25880eb0cee3e1c383879d0e623e227b5c6471b26353406e84b51ed53e5667b8d2b1ee23edc6cc8e3317aa0d7c25880eb01623e5479a4fb78c8e33d27dac03d005201927b5cf871ed61c227cac1270f063bce3a887088df71c0c3ee86fb1ea134ae1e18cf71a563bcc7ab4f918c8619147194f579c52191c7114ef399ee34ac7c88f9507663d5c1af80e71ede1bc437486eb0f3a1f6c3ee87310df21c0c11b82091de60204081810d1f0e12c47a88d4c9f2331943238c5e9eaf0ed47ab8d929f0f0d7c0914f859f0a0b1438f86fd01893d4e0078017040a0562779cf9507963654630835f1ede039c37886eb0f3a1f743988703046e082403f8081007a040c7c88bd09bab040c0914d2b9f2a33dc11183b51a563ecc7798e2918ba36443218f6f06be38b4378879d0f6a1cc42b8823704721364275820902f637546e64ef39f2a33dc11183cb1b2a318471d835f1ede190c01286f11c7e1e7475d873109b213ac11b82391ba208240bd8dd58b2221cc03f867906ee003c00b8ef29a5733cc6ea8f9504460ecc1e68d2b1b323194722835f00e63ebc3748103021a1f6c7a98d4e9a5734ac40f4f7f896a2062695ccf70c860f347ca82231a560d7c7c38f7f1f5f3df41be820510853e1e63380730de21e743988237041202047bfc10d01ed34ae1e68f7f184e366c69580730de23ebc3ce87211f0d3ece7d88e2b07a638927d8c3cd079638f27d7cfa91b393eb6102896c9f5719fc2474fa98cee16427d3c205120118de31b82d89f4b12b422d4fa3856e0dda7d0c49908b53e7e1d987ad0f6a1f6c3ce86f90de2030c00180749f0b0ed47c24f9d9d7e1eb27cdc2231f3308144264f978c720b627c9c2090381361e6c880dd1a9533de6c38cf7077e33ca6c3cd8719c637565ff80e71959361e1da8d871c2e31440f38f4a9b0f0ed47ca8d8706be37540818f9318ca15cc3d787dd0e061cb408e8237041202c47b48b769f273e546c3835f076a01cc37886eb0f3a1f743da87310e0615cc11b811d041202c45ea8f69807a01fa6eacf951b0e0d7c1da8f691f261f7439682370412020c00a8dd5182a319406b857305821ecc1838f438f7a1d326eacf951ed21f7439682370412020c01e83b500e637543788f4317a93e560f281e318c93e4e1da8f690fba1cb46c3835f046e0824041803d1f262ddc7a58bd49f270ed46ea8c650ae61ecc3de874d1e930b141834dd59ec637526c3cd871e92309a709c7510de5) (ReplayFast.packedGroup 6 0x1b9433388768dcb07347a9835f0dca040c0868d568df30b6422e87b51faa3f42372c22307863eba22ec72f0df6117406c8e211df1117616c86fb039a1cbc1d986e50206043422e84930e060d7c37c87210e091be61af83b30e0e0b1406286f90fb61c0409147079aa2191c6a947039f2e1c0a22ec72f0df611740e686e50206043411182d91a5618f4381835f0e0a12b407d88188e0b35447e987068e070ecc3848d2d04523e12372c2d908ba19dc37d872f1f1e124c7b881cd0dca0d7c381874d0e091c0e7ab8e231dd22f32372cf71039a36447cb86e488bb1bec39782d908ba0f447278da71cb603ac1af81e50c8e3d6c38141b183620a62381ce4f1cb6191c6d3835f01d63dc45ef46fb8e5e0b641d983c90b620f5c2db8f7b08ba38cc6cc8e410cee03ac1af8703020604347c386fb1a9d1c0e0758b25164e0ed4040807d1ee2082410e821f008a2f5414c8ee90162187c31e81270d921c0c15b82ad0fba1fcc38d82eb03851cbe3c7872f1efa04343c983c30f2a039c60b47959852038469647938f1e1cbc0e68f7d0206088c25e8d2b0c7a04343c987950e12073462d479586be3f3a397c7930f1e1cba3a1c27b0eaa1d0a3c9c78f097a0b64111845d1efa07346958103021a18f46c38e2a8f1f12f416c83c90b620f5c22e8f7d022204342838d4f058a218a390c1230f1e116a384c7091a591b9637283c90e421c161e487051dd22e4a382c3c917b23e640588227024e01647e587048e430ecc56a8d9f08b61e543ce874f060e0b041628d2d01ae3f6c24846e587920ed41d9823104520d7c6cf8bb108b600dc3ca87930f3a1ef439086e51e9201523a6c3c9039a3e5c1af859104120f241da8f990c8e1d345ee4f9987920ed45ec874d806e02c409387030e0a1f743de871b0dca1d327cbcda50c8e367a77ccef901ca03ac6964ef99b3e03746a84bdf97be3ba61d984ad1df11e3e774878e9f2b155c2aa84d10a453be622d878f01621f7438181269dcf0ea42a84d57839a355c2d78ee69aaf355c7ee87069cbf3be472f4c5b98b632727adc103021a1c246aa4f539b4a16bc6d44ee78e12354a72ec02b0352057a715cd911a96316e1af87088f6b1ed471485b91c8d1ed62d785b11c591cbe1e88d0888bb117471483cd1c8911762cd85b11c550b6616c872f18b61ed416c845d077e036471083bb182538860868f5a98273b9c6128c1301be314a3dac2d90e5e0f3c3da8ce89c3f062c02c4c5b879e33a2375c7dd0dd51ed622e83bf0f69315e1b28cf08f6b397416c845d0e5e088c3da8e21184a314c62b81d11c3e0df43338c5b06ca19047a94e1f897e387a710c223039e3e6270fcfa71f7a3e3a3dac3d1076a387c62c8e1d03ce01cc37886f30f3a1d443da87610ae6190471084bf004a3f127b7c7930f7a1d727adc0d11eab005403e4f0b804a01d437987511e153d3632385729d8b00740c580711d8a08e260cc01d1eb51c667ca87188e6309fc11042d99cba0b6422e872f079e1cc460c80e701d60efc63b4c199b5603b41df8c2c8e6311741df872f079e0b6472e845d18321cc40f28f9a9a5f19e410f8590983336ac6da83bf076a3d34616473186be0f3c6418c1903c601cc01e86f100fe1e741048731046d30661e78c8317d6078c0398037003a1ece37587dd09771b8420cc0b100a50b6622e872f07a21ecc60c84bb1eaa0efc06c8c0f021a3d8406880d3002a097c04680890106106410f84910cf60b6260cc3bb1eaa036469783bf181f303c07380dd01d63062697c10d01a2034c2478fab04be3e5a607cd2f01da03946074d2f985603846974f55877e3d546d880ed18653d5607380eb18f91ece22e83bf0f6534d643c886f0d2e21d23d9ce5d1a6a1ecc22e8f9f06be073422e82231eaa088c7b18f6e9f3f088c61881e31eaa30c40f18daf04463d8c1be86671b7a0d843228f529a6b1ecc22e8d351cba3e7c0f282231ea93e7e1af81e504463e9425f837d1f3d3e967c78f6e9f3f0d7c0f282231f5934d60f287b308ba088c72e8d351eab04347aa4d359ee234d47b1c4bf1f1d34d61da8d3517663d345b84f5581fa3e9a69ac1e504460df43338d351ec630d41b08f53840a25ba69ac6430c8e36ca3d9c45d0e5e1ecc72e83d1077e34d27a4c005038134d60818d351b76323c0868f489a6b040c0f28d35021a07941da8f530c8e15cc3da879d0de201cc6054f5398fa3d546af4d3582060ed46198db1021a191c69a8f9f0ae53d2e05a828104413d267aa8d608f6711741df87b28f970d7c11b47b39cba1cbc1e887b31cde3eec64747b39cba1cbc1e88f4903ca0ed41d985730f961ecc6198c7d0f7a1e4c7d24f4983ca3dc41e88223076a191c6d88c7d17ce0d7c03986f10f3a1ed43988571046e08e426c820902f606040418f531bd139761dd845c8f970ed47a547338ea21cca3d7c6cb0cd217c4366474d8382001402946b58d6a06c439bc2b700c11b8e28a861f05311ad630f86c888bb1cbc1e4845d19c9119e3e585c088bb1cbc1e783c91a06119c39783c908ba39346d280eb06be073435a8103021a354c3718709858a1c1e1d98fd88dc71cbc1e4845d08ce1ad40868d53020636941af8e4d01d618f43228e5d058a0f241e88e5b1b4a088c1d98fde8d6b0f240e68da506be393407582231ee22f7435a837d0cce397432288768d6b))) (q (q (ReplayFast.packedGroup 6 0x138e2d4855b09c615c409d870f0f6d41b63bc83d8a0cb1b9c3c1505da0ba0e427f4c1d5197d1c2e0c381d50e1504ee095813a8e130f2400e90651fd21c22835c7670ef941a678c806e8e1300dc37087650e113ede7db845e8e130e442978708a0cf3ccc3c083dca0cb0074831c79d20c33c64038505f88821bda82ec52b1d4d416e27085ab0e5d41660108f089a5b34b437a5057870e41563af87610e1a1b9c09d800900a9414e204847c9d573aac09d502d83a240b2828c02107f63f1c7b78384a09f0cfc393504d8fe6412e087807ca093009c2758388a08f156c36c47918eba3adc7e340c387f6000e7e3878d0f223a4c3ad80c300060e12822c6770b19410e7b883551ed141060888f70a07f156c0e881c0a07b156c0e04ff981aa3fe406847a180860e6c3d083989f3f3dbc7cf503b8542181a81cc293044140de38c8386801b00343b0838686a718e41a98682a06b04347b850339d6e0ee279ccf3900c540c620f838e9f8f0fec7e3502f89d61d0274ec0a308351d062ac8e9c83630e143a08434833b06740d8502d8ab63b02815c3d30db11fce03e87f300fd40a60748fbaa04f087410f82988fcf00f43f35025821e408e08882988fe70d543f95021805600f474c501f87e63d927cfc49b1f3d4076104807ea0370b240e24ecd88ba00dc1e784091d9940660818082a02f10341fa47498e92170280ac27f0225404e0828447018540462b081c0a01f0114023829891a30f44468500d82161bea805c1630e9a1e62804c7cd0921401e00b815aa00b156c0ee81c51d2e01ca801c41107e9400601580629fff013414c4ffd81661fb27fdc3511ed516062ac85810ae13fe61a886369fef061c7534ff583ba3f227f9c02509c23fc636a806e85930b2416587049fdf077c0384fed8cae3a8a7ecc5f51fb13d6e0158f5a9fd700940ef8ebb89ce3aea7f4c6eb00e13f9e3b387909fcb10241c74fe389b20e1a7efc5d7082d3f765ee858e9fb705ec02a4fd9856618927ebc01902b13f56159826e9fa71e9c3c284ee9fa30d3c31b4e5f8206397a7e7c6530bb93f363688fc49f973afc7e2c6e900e93efe2c7850907213ef636786cd1f6718d434444f786a618e434444f189ee13c27d8c4d10a393ebe27787890ed93eb635b86649f573a5c0e04fa787e2105a7d2c441018d3e7e21d84589df710ec77d4f9b8ec2384c0374f998ec61d5a7cbc4e7070d3cae79580609f1f1d8c36f4f8780423e163ad8f089ef700b40f880789eb706a40304f579d5e07027a9c67709153d2614c8f37813a028400d4f2f82560702789c5d70a093bee24a84589dd3010c00d4edd8ab61bda767cad5070d3b3636f8763071d3b2e275872e9d87070439187769d3f07c4744c1a3049913ce09884f29d0f119c3d34e7f8a6a015273ec0491cbf08240414e2b804a3c2270bc12f0035367e22080c49b2315cc1db845a9b0f146c0bc4d579dc61702696c7bf0b0934ae22086d891a3142c1c847e78056068403047e1803a01ba3eec21b00fd1f6e01283848fa73a0c125451183ce3d9a279c4f30a22135a3e8c21b01011f3e02480828f9b18e41a98f6a8f8b072412647bd8a260e6a0ccc19903560a623d1c04900f91e8601e8ec28f3f12a47df479d87920f723ccc60b1e6d1e2e21888d08c37182c73e450f8c16143a286c60b0a19181e303861a8ce3182433847558a523a22131c25104c5099e12882668ea30cdc73f463784b618da37cc6f907923ec23a4c7550e911c5e3aa8716801b1d4400647238ea21c8a387c7510e1d1bfe3a886fe8def1f7437b40878f3e021a3c4c7c50f45119e3f084668f0b1f843d047478fc21d1a392c7e70e491d3e3ce874e8eeb1ef43c540938fa6024a369c7d30da51dce3e987888ecf1f4c3b343ef8fb60fba36cc7db0db11b463ed86d08ee31f6c3cc45c18fa217023b7c7cf0b811db63e685c087df1e141f743b98ee60ee239fc77107711bde3b783b88deb1dd41dc46d98eda0ee213dc73f04f5024e37b8092810f1bd4043400d8db20032369c6d300191b46368800c98b7183c7894c1787e63cba5efc2bd1df52f763098edc97b3184476549458c1e25125e6c60f1d991e1e307878691bb183c46e4b258c263b3a16dc25b05b51a2630886888d07184434146278c1e189a311c60f0c45188630786208d0f1844343408f84be023a137c25904dd147e309851e92bb184c4ae45238c26148a2ecc6131d0d1476309851c8a43184c290413384ba04ca20ac6150829107630a841c882f185420b441b8c2a106a2e7c5cf0bb1238e2a488e28f371ef43cd4ad58eb21b82431c21302f11fce10982988f7f1e743df47b58cde161a3cac21b0b1d07ae01281eb09d63aea3c7c03f0f1d1e4e28485508f1f010414c474d929a0632397c3870fd215c2390c42300a51bce01286f28dcf1d4437346f380de01ae37987510f060f72034c069001e01aa38dc64708b51c2601b8f588e0f02c4256812688bb00dc20c42d988ba0b64672470584f6170474f873e85b30b641e485b11c2d09860d3829882bf0984102815782be004c0ab4703808e087403f46fb820e0a62372c0251d75117622e8fcd08ba0b643728cf28df33ecc1e783d11ca91b961e483cb0b6238ea22ec2d908ba1ed41e48f530dca036406e8e2119391b9616c845d0f6a1be41e483d11cbe3d4c1af822306fa) (ReplayFast.packedGroup 6 0x43be2b090eea23313f427a85dc88ff1e043bc87bf0ee211fc23d8103080e020c1ce82090a12162288bc49707c144560b1850f899a143a889c3230ccd4176010877b0ef21df43ac87631e2e41741c351118b6e0f8a887c5590abe3eba886c9f521a1442e0ac8157026209ac2ee46f58ab6076c16283b90dea1bf475780c7001642d238dc0eb093610ec38d510981ce01d27b6c1d10b62156c1ef8f6d0ae1441e01083849e733ce47b8510582ca186a881c037072144060c08054a1fb079c03850f3878a3492862c6eb0f63073c03840f581ea34241dd87b08187037c1d980c29fff171c20148e189f215f23d8cd130f620fec69288e101ea0efc68448e1981607744f247b181ea0ef46844439881a080604683f481eb03d466f82010872073c605443987aa1ec48798cb908722382559c18100b1238601084b507c61dec3ac90fd07091ec610081c9087200a403c80d90786440a100c8e1181603d466f8439079233f402483d507963ffc3d1807f041232e43d884b507c61dec3c087591e7e08dc1af8cef03f608046668eb31a491ec63d890c507391ec624284b5109103d621c80f511c2302c3d88d2503f221323d8c3d501ea23846058cb90f6243cc21c83b500421cbc2758ccd016607c405887f08f6303d44708c0b079233f41ea8aaf00521e841d183c51a421ec469240f59566302c21c91011a4a075c0ed8ccd19de3dec07a80d922071e7c689510195660f1460550f99e0a01ba559c3c919fa01241ea83cb1ffe1e8c0878ab288730f2467e804907aa0f2c7ff83d7087243e2652ce8305320dbc1224c198cb215f221cc439181623841e48cfd00920f541e58fff07661e8c081810f021a32e465280db1566337c2db822d1a4230641d18b9c956707245578ab30fe607640ea8cef199a43fe1b790fb833e093221cc3c919fa43ec1ea83cb1ffe1e8c65c8111021e01245578ab3087202a40588b9d00520e8c0308d21033216dc66f443987aa0f2c7ff83c919fa1e8c0868ca51972040c1eb843921fb0fec1e18d12887310e43ae8384a1f700845ce83a3078a34842d48d2488733e343ba811f024a10e406e80df06b6185c3578cef1a2634a432d84bd0d9d43e61cc8ab18f46121443e48e1956223845ce504fa09e0712763c5b71d8d2ac600e80710dd61dec3778f8d0dda3c5c3788eaf079233f40248aad156232e425a80b108320f8c02c800921ef00cc01a90f5876a07040e28209044e0cfc041872702060a8c09248e187aa27941fd8d1307860f0460588e11a493e4e08687a291c30f2467e8cb9096a33dc3d885b103d6348466f8ccd074640823d8c3b509c243d44708eb921e61eb43d88ebf0eb60e1c00283b51f263da287ac5a90b2a3422879cb93079a2e727ffcd03079a346a025c04b1ffd43c608680d6a1df19bc2c150ed812e1232875c4b7093e36d23bfc77f07b543a606d90aea1cf01241cc50e5856e0dea83dc821102a108440b4053a0f6014a871c00f200d438625a811ea1bf0f342d383dca1bb406408e4ffb81aa3fec06850db879225d625a83da91f300640ad48f7894a0f6a02dc05b0dd9197e330865f09fd17e623185f90cc523d620b878a85db0be417f82ed13090ba647b82e311ea0b7c47c42e391ee0b8c174896292e325cc4b8853312e943661e590d7893a0f6a4b4c5130092258620b839c91ef23dc4b082f512d125ae86b896f12ce0b7c4b550d7a1ae25a41758962a1af0b9417b89609d9f008476790d4812b026404a801aa1ab008402950d3804a01c2868c4e1070d3bf677e80749fe300947f8503b813e006a300c60104e1271604e801a919b30f42758c88918b23144e288c7084a23324e2c429084e272a462c9c1118a10c44e2499786060ba44cb4f01893a0f861e583e093eb3c841ee49038ad6240a3f1c5e520751b6e36d87e293cb009478048d98c2618442c6478b91b21e2c4f28427084627a24f2c9e5085a27d23c5c42f0f1610a44f049438a822f724a0c78f00cd24fe49f894113a214dc4ec49418a6a14e44e9493f9282250c299893ea19f15641e686d8a19b040c2038480a197079c2cd85729bcb0fec6f250c988760f2c37b50c78882037c7e350c582ea430e1aa8220a18312a41ed50bf804a420a85eceb708bd42ee15d81b8a1730f4c2b087b4a16f0fec7b7c3851ede116285ac55b038942ce01b838e9e4b12a41fd8f24a163038c857c02500dd42b638a876ca0f3110483c50ab82c614ac0c750a98a9a2372853c00f002e0572852c20f0385428e21d86f4a1430e8c02187bca13f1b3436585f111b918ce31982cca13b012403f43698d260cf41b4509b876a1df41ee50998b621e727d0c6350d093ad621d8fa08f0b1bb4375875b1d6a1e141c35097879a167c1ee5095806e23442cf9093a0d61e72848c0e920d21c3a847c3590d11402e25785a307b10596096816503811e1601b86e10eca014c02a8391054e402a389c18d09df13bc3c287128adb15b41c3508d808a1eaa845c4b520f61062844d085210f3c643875085803a420e074806ea1033c5c22e507f896a41f622e907ba0ca0f6a83cc3b91d6e115a83bc60f0a9d41d60d1907383e609327e6c1d502563f32369c6d30dd940ce21d9032a0e31bac838877b07b541c601b86e90dda1d8c78b8053084e0e3a837c4410f6f1b643bc44e383ae138a387c4b107b5)) (q (ReplayFast.packedGroup 6 0x2aec51286fa8a9309e401286610cb225fc03786f10dd63abc3bd8a39212e28d40868ac289df0cb4066833484f328fc5b1870b160909d630990768337066c292822304ea09e42de85bf04a61594277819b049e28cc12b8255004a2b040ec80710dd21b44018807f004a076403886f11d5e094c12a8209037d13be09a84f9034615f412382170c6e219c420883110ca13bc4a8413d804a04f20cdca1d0a92093c519819b07822ada0cdca1d0a92093c3a282470492020c0cd836b008a285c6524745943a15241278a330e89289650a8a1b144628645208a24956f093c3a2824704920dac50b8ad71d063c140838ab69483168c7c7474584121d1250ec4f920ea068c2be831f02ad15261e085490da73f2c36985d9806201f22a4c24f0a92091c124819b06d601fc01880a10da632940748a1c8a930ef403d82170206093c5198a410cb20dcc2be824d0bb2152c2a4839b0d922aec30881071d0528ce10d88d90fba1644123808101420d64741430984a6094401291a7235601bc3788eaf0e9e28cc1848b14827b2b040ec80e700e204f4378918916092b061298255004a2c54576856103aa463a519c3cd146642248c88b12946746445194abd8a261e52520c10304ae094c012897f00de1bc437486eb1d5e3a4c3bd80c1157a290451c4abd967e2d34562810d12062d6a4bfc0d9235203a40868b4d166a2bdc5a88b430d02131c0ea84b90cde25fa55dc25704a600948d4806f0dd21bac749877b01822b0455e915515751d161298255004a2b1c574856103aa1d140e34a41879a009403786eb0ef60f7438785a316a128e657981d5233528d61e68a3507b6422425c8b50946b290451c8a350b46445a7e5c0e915312d9627390b0921f091c12482b50371242e128857d0782196418c91a912163f2c48789070a661abc5b251ab81ce03a458951a981d2036c5604fcb86320c4c48647b587a61ed2569c25304aa00946728b3f15a615840e381d901ce3f2a4e2c03d033201744e251a7804a339459f8b3515a607648c880e91f9546961298255206f40dc0e351a38b3e168c5b251a184a609540128b1503b201c474b81be955b0f04556519f81da3eea556caad153146761c38f859e42240a556c03d04a60954012807f155a08242b081c71f0a1c72184c1d9061104f6012806f0de21d3c129825103d204f418484d90c7a15f28acc25304a20934188c311063e215a877c77b22a92ab67778aac9d57009c7554fcd80463f32340c68122b10bb61e990ee85c70bb4171515587921c3a851c3cb2145402e1e6900a9d43008420c45e5874a3a82150c2a10bc9446e220911aa22b1a848aa5109803a4422338c0271f2d18ce00f8f96810f095c043433d867a19c2295c52b22290d061a086328f3314ac3cc4c178d7e316a300c2b10c012f7e30a8c168be717cc5ef519b84a609548ccc5610389465e45688790d4a22ba8cad18d07b9464e1378156a32315848c3518f80e23a5c0e24e9980860e8474c518d9e420e1a88ec6f10ac244728c5c3a30a463f642a751898ac23abc8c3413d804a07a409e8070a30f094c12a81d9038946161b28236a307009486f90c5a18a1dea8c0ceaf216904f6378870d027942c61c38f21212d3e96226856e9e0b038c8588f0504ae094c7d246d384ae095401286d3215d3bde77b858c8bb313442a185d8a21b16a4886413d84aa0944011813c8e8b3abc3a2517f806e43528bec3c9220540be0f0902ea2f7128420483cf08f93a660158e98a2f33dc48618f68a2ef0f344ba47218e420e3a77dc3fb1df53e1e7c386ec92070f2c24b83da91ef0f2c47b4901920624028bac031083145ce00484188fbf10ec22d470b8256139c38546dd8886192e36e87df0c9545c60f38fc8a2df040c03e516d80423c928b5c6dd0fbd45a61d983da89c7007c27151678ffe10a44495165879a16641ee516388760f3c36c44e3830e138a8b0c0371fc91dfe22c83cb1d6e1dfa755ceab070d457e21d902aa2bb16a43ce4eef807a1f7218bc3171fa1118623083fe8bcb179477787e29c2f013470b4fe5879e3f92201c4ff0782100a8adc09b016945663438ed9069a0cc24a8c53512a1304e317864a8bcf179c317856b0c91303e6078c12a2af178429b82a90c0d1d1637880708e6b1d1439a51558bbe14e430345e58bca098a751c6c105723a8a8a9c1d71861454631782cc8ce31a4c3158670a29f0d3c2c840c79d7e3a4c0e181bf076e002c063514d9e420f7a8a5c3571f4117fe15785ff029a09c23dec39f0f79451e2fa9146a2930d2c1bd51478566189a7a1c07506123d0c37747e58fca1c4239fc75b0e7d0de615c86bd06f1451615d829886430c841be50538876414a8a1c0e900e545060158269034a055289fc235054608da89ec12b1d493fbe0118feea277065c89cc51702f144de03886eb0ef6437a167c2cf044144d6024801aa26709a40d38154a26312c41ef50a58ac24292897c77d1ee93e3e01b8f8ea25b01243d183990206101c23e4f8f9f1e1e72136c2b104d911fe024878108fe1efc1db8582a257010c0325129880e0e72893c4b507b134ae2b08d2aa24b174c2e28400a247086c84e5121801e01e27c0c00f1f013fde00f8ff6a23f0f4488150658742010c1cd4f8fa0ca0152393c3390e4d3a9e01b8ea71f1e234288eceaf0389446e16280e5018d) (ReplayFast.packedGroup 6 0x16c47ba877b1e2a1d64759902d199131362ad81d1202200143974c3d8f2200f461e8c31189a30fc6278c8921420e8c647839b079a169c86f85090f021efc5b14c4f804e16dc2738f6d070d30f63c88c3d184630dc759875b0efa418462590a1189e16641e69126a0c33acc3ad877d0b523dd261ec791007a16c48308c3d21420e8c1cd85091eea1dec3c087590f7e3acc62083cd16c530f63c890610b6230f47a1c4e11eea1dec78a87e4987b16c461e8f431e423aca830c5b118423acc01384eb03c21d6c84d872ea0bb15643974fcb8b623dd43bd87591dab3acc5fc47919daa3f2c3c88cdc80070fec22080df00051e467e58790a097110407286f48f232d6c1d1904b206a32a466d8c9709c20f0c66b83fb0882037c3c88382a09740dc2d48cdaa06f3364780855b0ef64324817c3c319ad3f2e5ad83a31f9640bc81a8cb7206616dc68f50339eea1dec6518f830786431c688502f9f9632dc815c4b50786130c1ff8d1107f6221a7e5cf6904122d6c1d1802b1f9640ac3af8f33205a32d2815ccb521a20014808d02d1f3a40fa7e5c5b11f953f6e44e8fd7894a3d027e5cf750ef61e0478a8ea91e7e156c0e887e5205a40fc2b981c3046e08d426c812905ca05ec0ac81fb19d53b5676a8bfa9edb1d6c8974f55869e088276aced518112d8e2b08b629dab3b543c085b107c612d45fb4f439eea30ba76ac5b1005600f47998ed5074606a4033839901361f9426c80b5057e155a73ec1031cf93ce600c81549e0b044410fc21f0f9d3b56799902d180d3b462758ea783c23ccc2ad8ea70fc93a6e0868f5501ad1f960e88e9a867b166c2ac87bf1e7e3ccc0e8820f0e8215cc2c38585046a08dc89f833d0fca42aa753ceaf0e1a04ec1138f2e9a5b11046964e67841e161a696c0df08b1326667282d919311c6e819871a994b025c04480d0993f087c08880828e6707842ad873297df1104898894da19e1de2130c19704c11cce64f8bee8a5716c40e8820f0e663db411a913f0a56253485541798a2a05e23e0c20f03a21f0264fcf9d1e5d11f6082844708f9326606e86f48f8328647ce902e8e67083c0e885590b360f4c6968585088611143dc87c11e2a3aa4399902f0ae23a9489f823509d2137409690ad031d2fbe27581e10ae12f5e3d190c321392d8e107858496b700f40148f3896a3039c6574b4d807a00ac7a34b43807a01241d64b3f842e02041a58248966b3b4476a8c9e962b055c77a824c962700447eb4b0b84b209740ae4b0580623f6c7c04af792ba0e7c28e4af381ce3262576c04520952ba60868fe095a7039c5604ac7808e1fca562c21701012b0e309861500920e72560ccb101da32aa1fec3f107f92aee0708b86956f3bfc03a4aad804a0384162911d00e92a661e683cb1cc92a2e1e683c917ad2a1624b84af17dd29fe1fd8a9a94830f241e58bd0947f07dc51cc6610af928d60128a25a0c20f72511c4a91961287e2738a1d82563aaa4e2c6130739017684e82170f463bbc01e81af0356271402e839b0732173c0518e8c938b06ac0d7909d042e084c3d18eef007a3d1c3d085bf073a184c1c089c494370e9c0324a198256404250bc3cd0b3e0f6250ac3d1216525fe1e4896d806e41724b2c21b1f5125468c688f6921707546b7486583aa330a418c3cb0f3f111c36c47458876158481546fb806e2342369c19f014116f601e904c8a93111c08280c488bf45a422d43e184be096c06a40f5879a03d21b5c4a50972399a1a3c07d020e1fca188c3fb13c90036012825504ae00340e480710dd21b4401886f11d5e094c80e81be8613043403e419b834a0182006c3bd033613640068025150a1b5413cc0250f61094625283e0849f0e140f1cf2107c506f61e58f24837342fc07486eb0ef61e7c898419b801a15f431e819b07822a645428a8b04a6094401281e301da3d0a0cdc57d152218f4006819b14fe42fc07484b10dde3adc1fd845e83371964330825116162b5c5a885b906ca073c4b6831f12c904f62fd826e817b0ec41cd406b80e20f3403540a184d2055a03dc5c50ba2140a006ca7f001a093c03d819b155a094c1288025027a028426c86fb04124274123824902f6064c0a6819f0622215c1a381bd0532011404140a1877a15f431e800d049e01ec09e819b155a0c2432b80a1048e0924040819f229102861298209042e468456986372346219a03dc21b0f2a1f742c88247049202040508359056a3a32006c025017a136403d825704aa01f4018800c80f702f4127874503362ab4012807b213a091c124817b056a0dac18881bd0372011c03f41bd849e064c14c80a104f101ee1de807b0336093c3a280bd164a085c10982090206136455681bd0a9209341b785bf0b7a0e7408383c1157515260cf85bd04f3027474541bd804a09e42b091a4817b15f433086d30afa06f412483bd01790c4650a8a1f14463a9c50c41bd84a6094418840bd8afa4564127874503362ab41098217047e01ec05e819f037902f6328825304a215240dc80bd055e0b6c42b474584361e543ee82470492020405082b506d63a3237dc02504a609548d08561206d16f61278fb10b7e0a641ce8a15143e288c50d9095143106f62be86591dae05ec330824f00da16f42df839d07023a340de801b020e052c48580f9065516fe30a80a3053116f6081824f004a)))) (q (q (q (ReplayFast.packedGroup 6 0x30240618a2b144e2e0c148820921be1de43b187810ef60f342d88c97032214aa148cb8321be1de43b187810ef60f342d8909d03222dda0c7cbf7018630242d8818f04122db47ba80210ef61df478b8ea922e640fa0c7c0c31812427403f80310afe063c5ff85b10259063e2d88a2b144e2ddc1e483dd0ab607443bd87790db23c547548763205a1f942b9838f072213a426e862d07d90486010812121bd04b6010879d024342043be40c3818604b459e8b09031e048457a418f96122cf41428297007a3da41048c97031e2cea096c0c3067a2a24555812d052a0a441108f68825b16c41428297007a3da4104812d0e6631345658adf031f02d47ad412d9ed208242bf85b11586013c0c7812d076a0f2483b8af0825b16c41ee877b0f021de478a8ea90eb23cfc3b18eb315e23134096418f9ed208242d880291586013c0c782d903f610960e8884c831f16c41ee877b0f021de479f87630f963cfc7548f15026a074462687e5207e08d40c784d9025205ec58881fb02b106463ac8eb31e2a083c816818e8187064466a81910f2220bc0618cc302433acc013812081871094061803d0e623d6a061ccaf084a42840618f71005200f41e18b5b09860ffc2a6841b1a0633cc68084a108120fec4f0454d812e028c030854d0f1510967b4820908491ad6753875e818732bc7b4820901864284212cc971a09030e7b4820920c2030c6478cc282433b443af40c38a4a3dc4087903502063da410490430afe00a401e81a91eb602a405a82b1057e0adc6798a91152a32742ad81d1024221742d78d0b0cee1ad444a86cd0c7a340424983fb018641e2090c1d10ab6136426e815b02ae04a40fd81c119ca0b642838c990e3a1c7c1af80dd058a11243ad87671f1a04844c984250c35325e2d58c4c914b409c0418179204520be0c88c008f230644683454b816a01820c8c791067a20bc0c8854b1951200622090ce8a9720042d881910a9520f620d878a9003064440047319ed21cc405a828f2071200601e8029100216c47b48f710412025c83081a9016a0f0c15881d110ba13640ad8157025207ec81f82d9107921762ad87e50e5e1eb40028ebf207d20f6757878114460f62400c0631eb60e9a38bc4eb1d55152e2ad9077194d10ae27584e11add06761fd81b0832321740ce854b0b5216b4400842b1ed23dc41048dc9012e20f46478190885704d45ad805f0323013c7b88097083602d41e1829b05620afc7eb84c307fe10ac0c887170fb222944c7c3fb19ad22964f487e3131d20062a585ad033a21745769035016a200415f82b7096a334c1e48ce10cee1b2444a863d192e335c2ad83fb20f1225633b84bd0d99152e42e854b206d1cc614087308a9721740ce90610a9612d466983c907b21dec3ac8eb31979152e0d48f6904122bb401484b519a60f241ec877b0eb2152c26c838307f640ba400cf6915da41047a5454b9d5202d4158815702b6072423ec1292079067642e8029007a018403183a71eb6152c2a6819d1fb63dc4051810708fa13ac45288950852200223ed02b1b8e370469b84a508fa23da7edc03d0052018c03083a7107b00a401e904310790676014803d1e8e06727b6c089003511f620487790ee211f20ced04115da067242ec85d0b623f6a42ec5b120ce00a401e904115da40cc7b683b507920b6442e8cc120ef009c27581e10e5d217616e8525026a02d450682b1057e229c42e887306ca0a827b6c5b11ed240d429283dd0ef61d647598f6d20ee0f0c2d88cc5192a2fbc66650778b620f743bd87591d661de43b187811e7e3aa478a8209009e15fc0968cc09edb16c47b483dd0ef63aa478a8b5b007a00a48208aed2066017c7b68209005241da855c25904ba056a83bc0b50562056c094903ea06720f4030502b87920f2c6fe482f996e1e44417833c9fb70f0c2618fda905f40ac66e882f20c139161e683c91c8920be5769041005200f4417883d9e8e0672417cf7102062bb42928029007a018483b8135206602d484d85b901520ac415f84b507b61e0c779812504620d7c41e82a1105d41de1e1907721370f2467d50779996344483ac0271e4940ce81a9032a0cf0e9c4405061874e2d6a808c5b923093f2e8bd8409088a186a743c5b70f3a313e790867090e30a4c14080b4867b0cf4604461b871a0e3c000803b070e0e1430d85eb07f23a1a41cc1a5032a0a62106c20b041a09ea2b6c009000215b40e0433d867a2fea3d2c8f718910cf62d88c4f07920cf43d28c2113ea3aca3d2cfcb067b013c43885250b62313c1e4813507ba1dec3c087790ec63da4104818f8f7e3cfc7548f150ab640fc09686f700120cf441c8586825b156c0e887e5207e08d489f8009025a063c1c887110f4a44127b6c4d90fc93d0e04b82988f9707943e5452b9e7e0f3419e84a50a55313e3c88bfe90e321c45fd483190621de261ec76311a121c63c88c07187a21c46134c3d980e16c47a14871879216c4833902c907311dc1c743ed87da3a1c8824791807a1e4461e80291ed23d1c3d083a3189e33747b4803d00523d1c3d083a3189e32dc05d8d1f1996009c0c184e710720e1c02f8169036a0ad43ad880110e21df408d9110989f313c1048c8f197937261048dc9191f3acc3af8eaf1913156c0eb8f2e989f313c10485b1191231362708c4c991308243998d6e989f) (ReplayFast.packedGroup 6 0x43f4376875b21a21bac3bd85b11eea32d2753c0c3039e030c01280710dd61dec68f85b71eea32da74ac4b507923c7a743cf750f3a366273ec5590b2a3ae273ac71503191dbe681879f1939021e043876e9c8307ac6614e0da01a1f3a286c0db21f214326f9c131003537266448cc29b8316bc8c24b0381b6340c0868c9c8abf157c22286d88f4f05d4290450d81b6404a237c3cd16050fa62d48599004a1b9403889e51e3e13a426e85670dd21b643b183e9088a11bc233838f071a1e9c01d850c9b230f3451a4d8587921e122aec55d221d35de862879c9adf0ab414c4d578b523c1a69bc4d90dc9304e609862f22d532f60158e949933036c65b4c4d880e164c5b0c50907192d6e024839b167b42740ba8bd696771d5c82c4b11801240f23cfc3d30f3d2c262c5854e960715642c24af5879a3c92574c1030f452a262b0906e949f13642a74a4d8ba63d942484a2b89522004513c599079a41b2511c209191d28763bd89028e7f139c0e58a1c8e67156c223873f1d6511361fd84a91e021dec22690c883f73b743bd412197be0e72061c0c302421ccc0fd8cd48fd30e1c3f48574905f1d8c8b047078ab2457a0fdccaf1a0e2e4c41780b3198602c41e183ff14461d747c681fb19ca0d7c7a8870683f707ec68083fb03a222d2383c7071a01288e82c8d0093c3082481e499388ba33ca417c0211d6613ac0f0818120a91e4606f844120a11cce0908c00831f0d34343417f81720afc44141218186063c0bf80f502421ccc0bf83c319522e343c8877b0eb2416466b47918e1e0f742cc8e0a82ff04840bf8ca88e9b0084886417f82421ccc417817f0e9a012401083c313260f2c70284b10f221cc24c9c0211fae0f6c2ad877b1326432466b49939e4a38123a6d02b0e9a35fc86b855b0ef643241e18d7c8e9b40ac2bf899312ea0084886877b0eb23acc3a68dc0932740ac2bf813512ea40ac010910d0e9a334a3ccc8f71c091d36010877b0eb20e1c3be8f170ef21d8c01b910322fe01540cec79902c602bc3a6417f905e1ccc090817f132632a402480210e62101c1e184b513c21d7c3ad8eaf0efa0f8c2d485ad033a02c40d883fb1c0e383428986770b260824644419d804206746e249e19d66441c1fd8dc49327264c6bc8d6307923acc3ab875b0ec61df4859840707921e741ed85ad09263d4c6c2499393263acc3ad877d13c225d24c9c5491b8105fe41780210e660484016899300922b0c7828f4714461cc42038413078635f482c83fb09521d743ba8eb70866185c25483fb1e4a05fc1d985a90b5a115c6c08d850c7a191c13086770d9235dc1b888a4944701240108731080e0f0c25a80b1131e06c24c9c82f0242264c65449e18792334a4c9c54919a521767e383b31e4920be0908b8c8fcb42f43ae473382423372398c399073a144c1d84549896a00841e4907c86d3146c1ce424f81ba0b142a4417f87f612a4127412182fe04841b485b107c60f0c511436986d204843bd83c30eb215a682c8cb08a7f1dec3ac91070efa3c5c3bc8763079242cc211917e844b00840c8c3c91e4905fe0908cb6825b10bc29f412186d2064456181210b620f0c09690991e6a2c82096cac30259048630785cd0b860a541428613164e04840d9850516063a1c2a78b608243008409a812107862d2c8aa877b0ef21df44bf87590ec63c5c88383870bd605fa0c8c36903220f0c2b485b104491c7e82c8dce8ad31c7c39880490e6606042b487610dce3f0a399d0df0042379c6fb84b122221f946f94731a13625d238fc77d1e2e15343bd875920b2379a2a6c1811f8506460c885b106d208967ba80210efa3c5c3bd8ea90162106402c8009207e0824112854c825b16c43bd875920b204b467a462d841243720c8c36903220f0c31690df1a4909ee1af827a83230da401083c30e3e16dc31688f712ea0f241eb87330e620b640248d1103221f96289839d0f23101c0cec0b103391cce0108e631cea38ec05883fb0092144c89481b08e6307ec0168d11032213cc67d80491e0a144c7a3839d0826103413088a504d2055c27d85dd0cf616320c8c0211c820ec405883fb009206441cc471f9eea18b63bd87590ad341646884191880e06c20bfc3c9006e440c02a817f032115363c18ef30efa3c5c05884b50832049422cc03120310da61b48b88884b144c1ce4369973616c47ba8b9b06d20f2c1e483b30ef61d647548f83078610941c28005207e08245ca8b91172e12c422c87cf01be04345c3442587f62e521b4c369000a1092295c1e50c8e03ac6c8444d876e1d647c183830ad2115a212c77b1d52156c0e8903f216a1bdc10482c107862e548648441172e2ba45c343ed8cf618ea1b4c77b0ab61bdc3ac83850b623c540e88573089a0f0c5ca433d9cfa048a148c4d9070509ee10781cd046d05960b28191899a3f4c286418f97f6063c60485b1040610920c7c18f032230cc0618b71181216c45268a4f079a437c3bc877b1e2a3aa43c08f3f0f7e1d648838021070e17ac26e855903a2083c85286d90ae608dc89f85870c5e0b941f48d5706d106460c78c090322008460583cd21be1dec3c0877d0eb23cfc3df8f17220e0e1c2f584dd0ab21d648838ea91e2a16c40e8820f233640fc0e18b630dee15cc89f823702ca002431783370c160fa486a8467015609ea0c8c18f026a)) (q (ReplayFast.packedGroup 6 0x1b9426c82230a4a009403580710c5a024c375877b01923d6c47b81eb021e1b8c10d81a30752155c3068aef83de055c12283731fb12b3e8ba80828c1b185c081802500e21bbc7c686ed0ee63c5c3788eaf016212d47508fc3086e33dc78f811f001200c401980350c1a039c58790f48e3f187c81246e3804a01c4111852500d618b45968b29004a01c43778f8d0dda3c5c3788eaf016212d47508fc319ee3c7c004803121ed043e01280710dda1d6c6eb8dd11fa6376433b85930a2a043c7be871e821f2bbc5788111021e0a643d5861f112a1c7a064c093004a077403882230a4a01ac31681eb1ace068c0644179808e05e22a8c0e11f9503265688acf004a01ac6cd80710dd61dec376875b0dca136444d905901920ea465d8d951b2615442ab8f7d0222043c371409383ba1b9426c8ac300923f1404981a31fa644e43e78fdb0e6312d407a8f1e812700940ee80710dd61dec7e288f700922b0c3778f8d0dda1dcc03586e509b207ac7e987cf0126144c3988593080e028c1ac848915f602c425a8e83086e37c630b854e8127040c6f8810d016212d40498d409fa7009403886ed1e2e1bc475782091f8f40f40048ea09f8b012456181dd0dca1364012806b03d63f140d18fc722721f3c7e98fdb8a261cc42c9854f01460d642448bd90226105c30f85db20193f4e012806b19713f2e16290b5001603027e3c02500d6086c65c4fc5809235cc10d851301061cc42c9889b091235b265ece93197a020a29fc53f0f393ef61b982449ee712d478f4f5b8b5a3de27a8c66d1a6a1a6434f889e943706840158a1a9e9f1e7c3bc4f4b9f7a427c46e85c50d113c8e2ac84e10b2a1cba59dc745167536462cc8d909e0f1c6450c4ed189c2341275cc44701c21bd24bfc97f0f393a9e01281dd00d53a1e0f786d29bdf1efc3c091648adb15b482c4dc989d61fa22a9c4a307b1141628285529b83012c209839c9b0f15642cb856e8e771cec6874d8589d613846644cd98c22164a65ec103018125364a6916486270c4c06a4c1381da3452590c2091b912c467598cc296070fec67a47858f0a2e52572c59720b92b863bd8f150ae52ace30786110d992a4610a8d8693eb0bdc41f49e180d633322b9c5590b3215ca4a5c5590b3215c2452c1eb171520be79183dc8fbf01ac5ce47cb874644aa3c2c02507f603b455b474f8e4217dc2ab47218aae155426885048c5b00946c2461b879e1e122b6c82f0ead031e16280e1018e3f122b3c3fb19611536304860b0b05117601b872088172b0c59040c38ce23c8450b4085810a030c66e40c98b5a3dca061c0c3010a03240ee80250816012444d806b08ba32a466c8cdf009e12d4058873101661ffc24287a288bb00947e4806b19be336c8508b8c881732a474a8cd287af166482e42d98b320f344fa406b8b3201aa064ccd5010b03240428d0682bf060402d8fee810b030c01280c9010a43f43768f170de23abc0f3815f1726117420c8cf30012278484e420b962210620afc0c9195d021606480c3004a0214105815f1bbe1b547f7420b8192341c064808509d6330a056cda509d635a2042c0c30a9a079c37280c9195e030c06480850a9a009487e86f11d5e3cfc79984dd09d2079c4f283fb07f234245488a950b36083c4a587cb01590216061854d03ce0214372415f83ce1b92049c0db023d02160648caf0a9a1384015803d0192082c68290a1035215ac2b385af0186079c4f283fb004a43f4376875b0dd21dc43b186f10e9e137427084d90afe03240368cf315222a546808d0b05b2040c0498b03010a057a16cc6ed0eb61ba43b186f11d5e02047be82091a0615b47f2420b81861384015803d0192341485081a9004a43f4376875b152a2a4467981e713ca1bbc7c686e90ec61bc479f8f3309ba13842bf894b0416339416c83d70c7e108c30d420b804a43f4376875b152a2a440f389e507f20fec37487710ec61bc47578f3f09ba13a4270857f05ba02b41048083020602140498b02815b156c6e08c130385021601290fd0dda1d6c54a8a9103ce27941fc86e90ee21d8c3788eaf09ba13a427084d90afe040c0428d0301270f3c7e5408582062a5c54a8a931522079c086810f193a229414d826902b604a481e900504160b2401c8085015a102c049454d8192341a1ebc0e706be18b43e5430b89361f7a0afcce506be057c18542cb807a32f20b2c3b1110103260618025019243f4375877b0b62437c1f184b51972030c06481e7004a43f4375877b0b620f8c25a8a250796418c7538cad009242843988cb30f4612247a740c98186073c061854d1d7215340618ea713ca009403886ed1e2e1bac3bd81651ae2437c6dd8ab30b7236f41fd8daf0eb60e1c26f86e90ec63a4c0368f7d097a19dc7a98103021a34cc0648f1f07923b42064c4071b762b84572852507ae03247a78d98819340c430d800708920b2c0644ab387c63a1c21690a115662eda2a6c0c3004a01c4375877b0dda3c5c0b28ea700da23dc25a8f1f079203d47688def1c7642842a68bea9da333ec02490a10e621e8c24282031091059606181cf02ca32da75ccdb511370f2c24e8f1e82cb030c4f280251d4e01c4376875b070e17ac375877b21be1bc475784b511ee3c7c1e480f5026a34641da852519f6012485085130e621e8c242816511353a9e0618ea7004a) (ReplayFast.packedGroup 6 0xf24838474f910610bc3fc473583ee3062397c4d90f251c461048f2e8e1b036c6ae46d3826e3f0a30dcdaf01c634ca306c1d51a7917962f284af03aa35d22f2c1d51ad515560ea8d7083c7078c1c3447d83aa3592166c1d51ad101060128093059a077477785550082138479183870ec2384c03a80e719dd01062aa809300d63da41048f7103ba010401285e501ce01d437886ed1d5e1d6c1c383851d661364306802b03421f9c04b80b5056211f40ad460d877637922f2c041059a33aa2aac0931dde077401285551e4632e22aac041196901ae02082cd012600940ee8eef02763394035861a8277024c77781dd00821832035c0e700ea1bb43ad8ed1070d01061668093035e04ec015806b074a17940348555008200fc0f681c904ca34dc2ab4265857e02d20f6c785048e09341a487ab21c901ae049813b005606bc16680251dde00f43f387cb015201ac2a88ce503da01d437486ed0ec61d6c3b9838709b23424679826507a232bc64e83091a061284204838d086e14246f8406b81263bbc0ee8731059a024c0d7813b00561f2c0ee8eef00d632b43f3803d004a32e42cc86d300ea09943758c930ef63c041848cb28da703640708c931c423294659841b016a102415b82b113220bd44d2406b804a01ac6774265804a01d43748e930de23abc0638e5f1f9507ae1a68590827700940ee826503d63acc27587611c2601d406d80e7027507ae04982cd03ba07ac36982650aca01b43868207077604041f488fa8e1b330c0f5c0931dde077401281eb13c11b4e01283a516223bf42a8cb5119c9085610a8710859b07743728093059a07bc3f384d90aa10b360ee86e5059a361230dcda31e46369a166c0931dde0774012861b059a40840f783a50ede1b4c26c8d0915ca342a369c093059a07bc3f38551807a1b4c05a809700f90b3630d82cd03ba0b740128551070e1d84709807501b61c341dd813b07d11c3609d8cc28aa3024c0d784d90e1a3dc41d285508e1b13ac661861b812606bc0ee802503d61b9403583d703de186a1ebceef19990b36049826520420e94657809304ca07bc2ad876f1dde0774012870d09b20f5c166872e8e1b024c13290211dde07bc3b7802b035e05640ab812f0262462a2a8c55700d20afc78842cd8b5a36fa132c093035e3bbc0ee8565004a07ac6b9806b1ad20e94132413b870e1d7c757870d02750a7e25f83e684cb0f9c034874f0aa104ee647855b025604ec3f48ead216a17a414f82650c5e0cfc39a82cc8aab184c30785548aa31b942a888808bef0dcc12644d38fce1e8c84e8097042e02d48a0826906de1b4c26984ff0b8a17dc452c4ef05b70b6c1964297852e0a1405a478584b209740aa476f86e63a223a7cc170e9d1c4610c82988dc73c6485f40939fea1b8c0ee82ed01261e12371c2ed1732024c37181ef03ba1c44176802503460934431876e81270eec049476f80ea1bb43ad838709b22c543b781568f0b1e145c7486381d22e523efc0e701d22f223b7c31d12011c461768b888dc70bb4452462d9d06091a2b4c36f04950bb60ee809305da009403886ed0eb60eec2b4461b89b2213458a856b10a115462b5888487d303a466242ed804a01c43768f170de23abc20c80090062407481e411d84b235ba064c7b300dd024e7fa80c901263412064c093019207747e48b988193024c111802503ba36447e480710de21ba437786eb0c5a3abc7498eb70ef6032408e83e91eb623dc306861b03de0bb4081855085db1f3c7218e391c2a3df407382ed1c61186e01280710dd61dec1f488f701921bb478b86e91d261bc475782231b223f2431686e509b22c1404181030c3615466758d170aa20434650461b9d0e2a845518cf91a2e0d74812460d9b223f2469043e99f9232d21aec04903262a42176c4b10417191c22f411d8126077401280710dda3c5c3788eaf1f923644104821b041636e2064c02500e21bac3bd82231b223f2431686e509ba13a40f58df508562c0457e8dd311ee37b42ad821b0f9e040c086860d1a7d024e04980c91725043e0f780f316260342064c0c903ba1b8c049810f1fa61f3c01280710dda3c5c4c9410f804a01c437284d90a4a04747e982ed19ca040c01280710dde3e343768f170de23abc2ad918703d6043c1118b3907d10bb60d186ed1e2e1bc43df86e90a4a088c01281ef1d0e3ef4582815704b2340c68582ed0c363424679851315de153a176ca971a06156c3b78597201a0bb42848862823b009437284d900e21bb478b810d020614941118fd30fbe3394073802500e21bbc7c686ed1e2e1bc475781eb01623a847e18a2f023a002401a82a306ba063438887250422466c5568abf07d11f7e0d181ef0fbe2c1489c8992945f009403886ed1e2e1bc47578fc68fbf07bc743815704b22a5c81246e38126390230dc0250c35183606d802500e21bbc7c686ed1e2e1bc475789e501623a847e183f9023a002401980350546406a1f4c0e701623a847e1811d006600d4151835d0e79043e0738fc0819332bc049c093021e03241f483c917210fa60ee8f728193024c08781dd175e032410d83c9146228bc012807120c63c7c37485ad07d2124c3b18bbb176a19dc6268f528193024c064410f812601243ee802503ba1f7a064cea71771024e01281dd00e21bb478b809301921b8c10d8acf03ba))) (q (q (ReplayFast.packedGroup 6 0x28c7408b250a3a15f42eb85c70d861b04200878a8aa70ef41e281371802009c1b581370aa629bc09b8eef078a2fdc6068c0b09720f341e085a3229a28ba537c1af039209341e2899306ea29542de8a5383a6294a52ac1d314a9154e1e281371dde302c01383c5026e3bbc53783c110b628bc3ad877d0aa6168c6064a6f86d606bc4c983c5026e074c5fe48fd8b3e23f2338c5530ef61e043ac87bf0ce2320485c8c8c94d700f45358a6f0fe52a5e3ad83888fb333bc08080d086d70ef41b547198fb23dc21b5c36b0e3129fe258849718591c6609b83c507823bbc7b4820917f2009c38c8a2f870a17961fd8c0286d72bbc0f99021074e427410982170bca0daa4b0c13717f123f62d18c8c90cb19c4603485b879a0f2c64247318aa616cc648455387b2154c12884b9190d154e61a855318591c6638c8a1918151c36074870c826f21947b88041026e07243a88b288e3b0cd4166c4ef01f104de4328731026e09947b482091ee20104777871d10b62c4459a87e703de041c1664865877a04da3a8c7e703421d4242dcccb1a4a359c68f4265874a09923ecc7e7034207cc3a8c097141a0932398c3bb026d1c76012807516723bfa282c00b041232f4374447d8e8a1de209cc5db0b9e258209bc505026e04e4020847d03921c741d384d3145d1c7609b80411a0e1c7423e81c90a0a1f9c09b8f69042e01047778a2f0ede1cc457682cc8e631a1c2648d251a32349c25a866f114511f628287e7015204dc7b4821704260104012871d1a0e11f40388ac30f461bb43778b4d0206025c3ad8f8d05320e1c26c8e87165a438238ec137008232da282c13700823bbc282460d81b6328a23ec13700823bbc7228f72847b2b8c5738298826f3da410b8213027208f40e4813708fa179654b81a100561e142f287e688fb04dc11e81c91ed204e41b5c1a1152e00ac3f382131ab909ce06d80e90c1907b6012875915f904de1e08137007a01f4086823d166a2afc43281c9004a3bbc7f8806f1e0613643758a7f0ef607b458081d5212e33320f6c1af04ea09341b785bc826f08f443283c1098609cc11e81ed1ed2085c09c8eef1fae04dc1d3805d03aa264c34388a3199a333c3378cc6826f00940d783a3106e1be41ed877b0dd61d6485f8387026e3312139cabf047b08f40d0802b1ed21f9c09c81f3152e1e1410b8213074e11f46b7423d86d600f403e810d047a07b47b481391dde0e9c02e8273041200940368af301ee34fc03a86f113ca3fc44048eaf0782207c29a8de50a473cbc1da8f7286d7148c0fb823d03da3da410481391dde0e9c02e899309920f0438e836b1091148e0f68f6904123bbc3988d3e847b00f442d807d021a08f4139c1f7078201b459a80f9101508f642d803d00fa04345768139074606bc0f68f69042e084c7778507041201b41118d3f15e603dc4f2880f1fe2202c26c823d04ea20441e08a7f053209cc2658f7e84e71364404868b0c3e153c410852322ae171c3ec82731dc61d44406485b82720e8c0f68f6904123bbc37c8f7307821c760128ceb1a2d0b3687f80b483db0b3438e81c91ed2068454b802b0f0a1f9c10b8213027207b42f2c3a708fb2b0c3d1809721fe0a620f6c1c903422a5c01587e704262b340f683a6859b04e442d871d08fa07247b48217042609341b782cd15da07545648acb05310b3638e847d059a264c26483c10bca0ffc2b388868e3b04e438e885b80ba216a38ec03d0e3a00ac0f9878507822a0c47e8ca521fe0d1a47ec06d158204041ff88fc9adf07cc6aec3a7158607b63d1809703d9329603683ff166a03e447ec56711f9264e0fb85f68e3b3da410480251dde0f044c9871d0eb6159c1c249939ade329a371c6e322a9216e0d783a684db025c0894139827232948108eef160221940ea8ccd0b3e220211dc5d70a3904e67b4823b1aba3da465290210082009477780690a0a35d44228071106607dc37688810eb60e1c29a826d10b604e44c98df49aeb40847778cb5194e0824338875f1d5e35be50c8cb89abb3bbc0209021194a3da41048d5d1a7e07dc4224d3f804a34fa6b3cf070ce108ee11d88449abb396c6ef8f071bbe19c472c4ca5a04201047778ca50a0934fe2a88d179986345c6844ca5835e00f40348ca500f9141665b8b290e62341a132cf6904260ef47b890211dde06bc034850507ce025c1328f950e42439c2e48d21890a105a68bc0751d2e2862677c0d701a20c3c18a824c8a0b183c30985c30b9a14121b5c4b106d533ae0748d008bab246c49986931269172e2e585d4994b025c05a82b7057e09342bc8556994300f4041824b189b025c5064c1783b22eb2566c1d915992eee56480e915f12ebe40f88110d3a2092060c0c1018a002c1db81c496a303a46884b3987f63442596ccb701ce33b2594c1d519950c4e0ab8b1306252c560cf819305312c4658880e701da36ba588cd8d01d2386a587c3fb1a1d2c060ea8cc895fb0e1c26c857c93d327a435089e695e332bc0748aa31e0511f60ec847c95df07cc54b4ae587920f6a569cad3159f03a46734abf83b23fa2551c3fb1a012a5e0d184f9162a2382548d0291a012a160ec8b8e946302c465b4a2f83b233b24fbca8517c2128c5f449e187660ed42f749a582562ab24c9c3cd1ee5264625c8f1e9203042414c48fb8812127c33789f68f27) (ReplayFast.packedGroup 6 0x21c65b8cb107d6324c07d88010ede1de48058cba87d70f1465b855900ba2e2401083c319622a0c0f8802d03461e147bd80ef1956191c0ed87e909b23e040ab8e89055a0d1a1e8c09307863dec1e2808700ba0a441e88b9b172a15642cc84b107b21dec3bc90c90ec620045cb8b870aa20c242038031071d0a462a480878522021c6614291812601741e282911726341416c8d0685230fac27d84d901260f0c0f883c5005a01745c98d011a0e00841c3875f1e663abc148853d1a151546077810d20123a6a29ec1a30ede3a241238ce51de208240aa812903b640f21f5c09303e200b40d1838b0afe01747c08b131be601fc4ae8ee68127024c1f58c008a173bd412243eb812601741f58b928977043404143eb8976024c1f5805d05da341468386fb03e61d94375850b215e07b433085508a1732bc67590ae89a72a5c37644bb812601745c984bb003a00dc1f5809315de341c0ee87b300e112ee65780938126017425d844d16e112ee2a4809317ed030e086848c8127017401280930a1614f426984bb1732167c06190b1150a136451f44bb8dc60f4443184bb17c514f6163850b804a0f4483f90951969024e02e809307d60f4428582c70dc62e6c5ca81f309f2238451c8657150a26445cf450b804a0f4483f81a3004a017404983d1071632dc0f984f911c2055c1d48f250aae32c47ec861f1fd9134e2698b991736077406144d38b32167c5f8440183de1dba1f5c3eb198601742008b730a923082200c3d100ba329c2008b8a8977167c3794401804a41fa1f5c08708020fac02e844d8a922db2200cbf707d70f441f581d51ee50fae02e8b8903aa009c1ebc79300e10e0602e8b6c858f01745c440ad8972168c1f14087815a021c1e28d06810f021c6578a911801024608680d0810f02b41c08d07010e32bc0fb8c010cc200dc01381ed0975021e6578c0119ca074c09580370aa200347e69109155a3fc478183eb0de21ba427684df152a3abc3b180a9142a0b1c0488086870301745c9430b8496011c3d542d99d7a3e6437d42918c82361a056c041052202b4132c3bf17ed02b62b2805d176235a405682648523010402e80b305220efc5b68bf901623acc3ab876322c230141dd8c0307fe0fec25688d711a6165c25f8c0c852301746618b9309d60996759875f0eae323c0eb8f330ec6160488f41af8e8a1e3418541ab80023f92099c38102663f7c1ce41378c3227f2061c3cd144a00043ce906b11a102a6095919880bb02a4148805d05b102a606183d700bb02a41df80a91ed20824132805d026e06ac74c8c090ab2301c5ff84e10b2a0f4428585850f721eec3ac8767070e000446841ab81862582054c0c3015206ac1488cc2835702a4061803d035606bc2ac85990522329c6648401198e0c2464a84b5142e134c3bc440184a21dec864840085233dc40f88750835f02a40d580c300ba00f46658cb715562a9c68f87e7034207c41e18f711a22025c25887f3142e0ac43bd815716721d6414841ab879a030c01e81ab035e166465384b507b21de42268cc706123254269c801080111be0ed8fca889b16642268401878633120d7c1ab0186017466541ab835e00a401e80611ee2025c50681f1049902a609b8c01035601740618137079a1664200853d17ee2fe481084b507b21dec78a80a9180e0e9c73e81c903b6134c5fe40a9841216641e683d90f021efc23785090efa1dcc3bc87630ef61d6478a81371496291c0618bf90fce02a40d087cb17fe154c60285bd057e0adc2a784d90f8a252a2a9c4091fca10dc0008617149e0e1a29ec0c3026e2fe40d08ca10fcd1006061813700562fe209ccaab154e0a62061c0c314463da2061c0c300ba3bbc69240c382720efc061436b89ce39a2061c13501863acc3af8eaf03322c847b441b1804e2d92061c1b100ba341c02e8d1f196e12d406141b1826a06bc0d88eb30ebe3abc0cc8b21027200a401e8ca100c106c602e8f690412341c09c8029007a06bc030805d03622bb418480b5056e1f14095856119460f347618441078634420d8c139005200f40d7806101521f2c013805d1a3233ec65b84b5081206c41e18b3885b33bbc09b8c0a8357017409b8c0883330b64759413980ba04dc7b48209191e302203dc66f13f5017602e83c5026e1c645fc405d807a01f47b4821704260dac1e281371dde009c2a9813915da043403d840102f606ac02e8a6b0ce2139c0cc850b0a7a1674606419994ee29cc0cc4401877a1002338ca5d14b216f2200c3c5026e300409c8aed06d607241e28137007a3bbc126867114ee29cc200836f0fe519c609b836b1ed2084c10b855302722bb401e807d021a01ec1e283cd11fa21945fb875b181a1df425c83d880f704d40e483c50ce208fc03d8a5514a60662338c1c91326093452a8a530f5504e609c83bd078a04dc60041398aa604d47b4821704120dac0e483c5026e00f47778139035608fc338873114ee29cc200834700f51cc67778137078a3da41048553027219c411f82170e6101ee39a86590bfe01ec16d473190ca3d2c3ad84930efa285c60341398aa63da410483c5026e3bbc09c867190b619c46458c4f0e6119c647e86708803074c62c413987aa0dac0e4824d06ea04dc1e2899314aa154c7b48217042600f403e8eef1e2201a41d38401020e04e41a344018226)) (q (ReplayFast.packedGroup 6 0xba417186ff120a0b8448346ff85e60b9c48846fb8df61bfc4d4869d14091bfe34d86b3136d1bee35786ad0d2a26b204cc097013201f2338c68d10ed18967a888a28c3301fc1aa807c8bdf32d468780e9180d1676015900700cd01be071806e811f0fcc04f808e8b071bfc39185ee8aa7424c8be454d8f5a001475f90b487c301241cd43dd800a3a92199c1f3034613e40ab432b8c4a153a143c1830e7d097612e825f226909f602e808484a33a94107872b046901ae03582230aa20cac375877b0c32154c540806b04a209f407a83df0972083c5b5427d80d6088c143827d06fe0cac375877b0de23abc79f86190aa615342c18a8104b609648088b6b079a28643388b070cc207f4196425184a20cae2ce854d0b062a04035822300e63fbc1f080d901b60f7419581fd1571094630c855306662a0403586eb0ef6215412886fb22620f341e4909d16551bee1078b4e84a301ac54085830a9a0ccc2a986f10c323abc375877b04a21bec25e8553150212d444e46fb96ba083c50c895f03fa2bea30cc5530666153454086fb010218641ee810d07c21bac3bd82511e6a2d1237dc6fb00d6088c143827d06fe096c12c854d0cc20cbc06c8ab50b06167403986eb0ef6154c7bc8a808df71bec540855307c21bac3bd833300d6163c28987150e323cd45a947198dd61dec25c91108df72a042ce855307c21bac3bd867107921bbc7c6833300d62cc437d8b1c8e2b2a042ce83e10dde3e34199806b16ce2d1c37dc4b906ca03a46ea80808ce30f7c89884b916a5154e1998a8100d616e42d385b70aa62dac5b38f5d16620f241e08b53210e0f8230cc287051602042c886770225154e1e0806b0b4e167454083e10dde3adc2a98b4f01d2009442e455380d616dc199855307960f242c8867716ae3d74591455387c21bac3bd8a810e1e0f84375877b06662a041ed84a51f522d121f0c59d0a9a160c30c806a8667154c523806b1502160c10483e120221cb4375854d0666198430cc22300e63fbc06c8bbb03fa0caa1f0c54d0666198432c863d0ce2160c540855314f22d4c25880e922861bbc3758eb70ef6116c1d99130866716742a68583150201ac12d82590c3201cc7f780d901b60ccc0fe83e11571186630c86710a9a01ac10485831502096c12c86f10dd63cfc757877b046e08d41ad832d03fa0f0437d81831e6a2be237dcaff0df63cbc1da91308c331c541e086188e2b2a0433885830aa6291c2588cf68c330a240358223050e088433882090b062a042a98a65004a01c43788f3f20222d4c30c9063163919c6338806b0b721c541e08b528e2b0a240358223050e08842db86710df6160c54085530c320f0458e8e9514c91bee1e08b468ce3160c54085530df619c43bd86eb2286291a37dca810962112c03585b70b72088c14482870442160c2a983d507921bec5508289050e088430c831114b118662ed828b0c311bee13e828b16ce2cc485080b90996290c379c0b10ffd19c63878a808b7b16dc764454d80d62a04546835f044616f4143827d06ee15ec2a645bd8b7a2a3230cc513208a25a22dec06b1502160c111828704fa0ddc1af88428b07160c2cec553148d16561d98f6e8b07073c035458183fa13e472e432b850e09f412d825906560ccc32c837e8aa70f1403582230aa30f54042454d84b60964287c85910c20bac43b413b85120a1c13e828b027103c621383da80d72a040788a8700ba01ac5478549145201043718a3d078228da035c06b148e017412e825f0092006c017813b154e07cc5168a9b096203a485f90891fe21bbc1d984d91d6e15f431e845a80d70f541e08aa700d6291a1ecc4b50a1d03c60788a8700ba096c1ec821b213a153474d8a3b0a922c8a2a6c3c505120a1c13e828b151e29f409c855b0a9a0f24837915487b3096c1ec8e9b153d0f6653e8aaf07b215361e18a9a87b30f341ec40f1950e0f54143828b08da03c4089854c8a1b3b743b240c9803a143406d8007019115363e887a3155e021c54740f187962a1c02e80f11536240c3bd86eb0a9a291c1e2843b05120a1c13e828b1dba04e22a6d085145903c602e83e101b203c425283cb145a291c287cf1b0fc111de12e825f1dd1112649082eb12210f7607983e08677203c40682df1021002e01281d900ea2ab4374800b1d26446a176c6e9217d0a8e0248ac30326067c812807c831b03e43f6412789861b2a05fc1270aa202fc1e6805d00420bb48868c06817f02fc093c05d00822db205fc551010e02fc02e82ed17fd02fe2cc83cd0ab2017401082ed03320f743bd8759070e13a426e8a4500420f341ee877b0eb20e1c3c087bf0a9a441c3c18ef30efa1dcc78b87790092149411184b501623a841fc8059006a00cc36c8127031a30141848bf5017e1124092876d054639d20c6c6d90a9a157c3b687a90e2a143c0c68583055211dc21b4127824e047c151833b0e79154602e855100822de22a8c05d05da300229ecf251b5d0fae7918e7d000230f43d643d995121c3a148c1db07b1024e3768f171d41021e043829101260f1465b42d989b21cd2043c08705220b640cc8ca685230fac049805d052213ee1e28b9a87d7017404382d907d50f662cc84b10c8e2b841ec43eb8a920f460cc8b8a85b3024c02e83c507a20fac65b8b8905b232d21f5c3d101260f0c0f88f7b078a) (ReplayFast.packedGroup 6 0x97c7fd49ed804246724f1c67d0b21097e12f808d2231277627c8c0693a703a4541499393a6264c07380eb1805275e4cf8bdd0b191b06360862290f720cc440853911051d3e3a7887a93ab241466845218a4219fc2c84177808605dc28f4989857626224e9cac117ed27460e88c2280270694015806900260ac40aa499393a22b3c4c98c5293a32b0461249cf807e3db204dc2b70692234414c809b092126de1a58349010126ce21689e4935b028c6904241856a09041bb436786720d9a18dc2ad06360dda4d1c04b073926868078082933f16340ba8590932703ac5fe49919ed205a48bc472b804a1cac87e498982d223424c2c9fd13fe1a944d3496f80e21bac3bd90d892cf2b5470f4963855a0ad40ad4961804246524afc02120ad2576146827f0375256e2ad81d120b525663ae875b1d6e1df48b484568eff125c21d877e92af2c5412545558aaa19aa22dc2fb08b52556206839c92a72b0c568494b903e08bc40849498c32044a1cdc04d0a360e6a3f2c64720b20fec3f242cb8596021249dc4a91e39025604a80b49273156c0ed8f4c926b0dcc364493388962cd47dd43dd839e0f743d847db87f61f6c3b08e13004a1ec465449218762439a48ac6510bb924462618fa90995241e03f8045048e2cfc58a49059012207c118881091fb1adc7d046238572188a46fc3551e9123461aa8f4284c717a417b8262919b0c9c77245f58bea3f52138c5f5056609c2052c0a5207502a60e980a8911f2a048148a9a827720a41de888f0275231629988829133278c21489ec911f20a41df888e91271a5446f488f950e0104523484b83b604ac275855b1d66212c756875f05d64602434c1d5143d21962ad8509079a16642c2425b84b6097c8784861875e231205ec0490179217600e8f448e833d9c748874090570b7c150482980d62a4a413c85f05be21a2346c48906b2028c34285d30839178e44f88a10d1a228a23cc4791262178c497447988f224ec35389368fc732643068d3288eb11d40e781d51b891db61a686848eab0d3435e837e8e1b2cd434b8c028a5300ac29446d583a231ea34bcbf701be2fd230dc70d0c3515560ee855483c31db463d81e1187519ae8a98c208bc3077c44d4529832a181a227cee1089e30740748d30889f113c7704295852a2b1a227c0df01c630ba0b5c16b089d11e6351882288eb311c0e58c3a85df2454177893288e717842944453893a3d020b5c0d908a605aa238c47908e620ac238882688e711cc23a8898818f07640634173869205cc08e42ef85de23fa1b4c04d06d1178e35085e28c83307462a80e518f1181e09781588c0330cc0438c268bff03840768d5a88f3228c449847910510ba617485e30d4e1a3c49a45e392761ab449945e18eaa275c29989d48a5f0104676452d98263032294c9d3139e14b44e844558a52256c505852f1411114e22a8453110d140e023807c889f05ac40c844f102905ae411888f08a222820b3c16b02cd118e77d8fe71fc910c625883fd81d216521cbc6411d690aa60108ecc84df008436a8f66813300f4381806300ca186404c914482a320840a8881b0bc2207a0b3c16700350546410881f072e202415486970a72208c40686070bf6178c40a81510c020ff20a8c15105621fb4218881908c60ffa0a8c809103e0544405822d1dea093467085fb04de196c1ff4397904217fc40687e30a4a14b4409881d02da2f742688395072e205c83d84290bfa1fb428182bb00be19ac74543fd8fda10c42148819102e118c1fe45e18bc214cc303459587f61654792485989623edc387441b8f46106c03e485590aa381c0c08be290ab060c0c38bc48aeb45846c941c58ab604ac2ba8f9d0389200667682c51a6510ae21588011b6d212e0138dc88a6f175c7ff452f8a5e255a294c84b0a6e255429489588a6f14dc2988a06909714e4296853312a5200627084e71ae1106e052841a8f2f013c05c45838b061e5a3f3c6eb14391d4e323892a85fb433c51342f9803a3b32029c03700a50bd617a82f9060a0bfc4c542f985ea25bc181896285eb0be417e82f512cd179e35482e506ce1d4c2f3473186ae3eca2a0c5411f611bee18082ef13090b8617082fb05e626220cbc6fb032e252439889b28ce306040c58cc8832f19b43384179832e05e23e5c1ef21fd1e860ba8af684bb09743d044d789ea135a165c3a505951f160f988e085530aa488a42c9813e407a129c253059111fe1e9847e8f7742ac88547b99dd642ba3d9ceed0fc11eb61cf83e68f530f1413e4519803e440226bc1310a32135a316c7dd008a086c59f862c8b431f74381908c80a70f2402942518b4209423c9c55921951e163c2879313461aa44f947938d1e1a744d0478593de267c34989f08f072134428856b10951dde1fd81cf13c91dce7b285d70a3d1dbe336847a8027005c00980648edb077c0f38de68ea31864110473f8d321abc4ee473da32e19c639e89490e6219c239ec6950d3a1a3c4da47318d5e1a643528a128bb70a2c2ed841689a70094269472d8e5a2332269c4d300e90e260128f9b07111cb627084e7187d1cae376875b1c551c8e0778e208e33160c3bb47158612043474d80471eaa020237fc10d091d14ae25885b122621dec7c18f150a55135600e807482e305c426a851e8d2f14e43f142e9927224dc34b892e85c7))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fec5fa852b021a3a6c5fe80810a060b3a029c7590ec63c5c02946078ad2300a0cec01f0a92154c2b48c0307aa06744ee8c0707aa302c043801f181645543c08f3f0ef601ac3038bfb0b4e09ea303cea907922db45258bfb17fa00ac0d4858103fa181c589826902b2158410790250252417c0e38bf50582035a2b4c7090ad208941ea808700ba2e72389c565026a0f5404291550efa3c5c3bc87630ef61d6425883d50446021c029470987aa007c2a483c5033916ce2d980848aa7007c2a987090e251d56081866d09011c4e86d877b0eb23b542a483d50e3e1c4a397c22300a51c7e1e0827c8e270f045c047098786154a2aac0870109067613e819d01090d8e2aa8ce106c633420b7d041007a3da41108f89050205bc04a80608dc3021c5ce45698a92007a2a9c5690aa60f5413e425584aa28b2368cd8501760eac43f4601843607e22d8c6471eed154e00f855322aa1dec3ac854917163acc5cd419d810e2fca02ac5630ded014e01b802100a645f402a819d070d154e00f85530b62436a2d9c0871cdd16c63bd87590a923acc5f24569879215a42d6c3c5180515a61e2907517f115561af8c568aa715245df453f81d6037c5d0453d8b6e28d200fc01f19590db633b84c282c72d8c3df8162803f007c1b68041044a007a20fc06b204a0202112c5650aa1007e00f805d0449007e65b801f083e0db2293c1fd11c10b6616c838688a3022c88c43dd8dd63aa41ee441f88a20f0420f82c6893b1f6c6d6441f84f21ba43b181cf13ca00941e48f1d1aee16e43ed83c91b66114c33b841f16c21632228c3c1004a0f241eb89f3058f0b1c6be43d78fb636c21b6c01f17ed0b1e3ed8c22854f1f6c6b541ad8ef63c5449c401f803e0b1c0d64225803e2e220d6c3d5035a159404241ad803e0f543d483c5176d058e3c090de81e306b42b4401f995a058c00f803707923acc27580f083f3184c66c401f83f2058c00f8cad044a0a9c6184225878207e411283d702c604d42d88cad006e1e541b6850922fa1dac3738eb1121630ba1ebccad02c616c41ea86d10c0236e40ea8708844b07e40b18cad044a30c400f82a787ae04d42aa42258b6207e40b18cad044a0a9c0e4836d87921e54284917d0eca1d9c375877d1ece0f6c6158a7f095e259461a42a7803e00dc10d87950b222364284851522fa1d943b586eb0eb21b9c02a817b048a2bf41a6821b00d61aec31a8685146e0dbc4c987e117ed07e61e181f902c6007c09a8cad078a36dc2158a27070d07e665685b102c6007c1e482250a7a28940fc806b15b618b2112ccad0b6208940b1801f032232b2112c3d5010e36c20b1c2a7044a00842d88cad006e0f241b6816308a201046db86d10e1216cc2a981c91b7a086c0ec8ced1f7a05ec7ac86e10dbe1d643b187550a4e45f2228cc31221a30ba0b1c22302c625fc0208c2e86db0a9c11280210b62088c65683d50aca058c0438021078232e41b684510a121e52228c03722fa28543b2876b0dd61d6437387e10eaa0e1473f84511b590db61e48c2b185e16cc4b68c3507b6259453f42a78b6232b41ea8087044a0a9c3ce87130b62068c65683c9196e0104619853f0b5a30d439783db00822944035817904360db424e8f7d0e3e22521b6ca5100d60db41ba89a1204a127624e8c2c946f40944d047138b62008465683c90e260104285479d854e2bbc2d8450b9e4a30aa199c1f306661f140d1821b0a150a9e11280210b6232b401b8c21008235c43688d730f2a14248be8a1507821d946b586eb0eb21f842288384844b0f0c65685b1078a14fc11283c900420a9c3ce85530b3e16646db479d80420f24035879d221a2b7c49dc1f10436241a2a9cdbb221a36e2153c021195a0f1429f83c9054e166429e42a7995a16c41128553054d1cbe010804f07aa1dec3bc87590ec60e1c8be83a90e5d154e0f881a30aa51e760108713879214f22a9c21b048d0a9e01083c91e4a36c20b1c3c9232a20bc3ce897f0aa63e3c26685eb0efa058c78b8713054e45fa2d8cca9146e16c449d8cb6946f14fc65640f19d9e1d5c3ad87630efa03c4859493b878224ea516c12b03ae156c8278c88927724ec2a84a29920635fa49dcca9195a0f14514802107922fdc0e7893a945330ac6be801d039e0f5a513cad51fed28961e4801f1e4908961128d6a92b312a41fd895920b127ce0e789f28da30f5412bc0871959095612a82570da1150e0b6854317b9288e31386c6860741a405642ff86060bfc428446ba24a11aa50eca1d01b6350a50ecf2919252196024909d041221941ce4a178b523cd22d5c5ab1d8928561e48ae520d60e4223ec47d12050dee1a682b90d7a0dea36dc1690b1d19262f78ff1180d17a61418fb884c717a413186db0c91284e77c8ce486cf30240e88bfa845308a41b34a0b8c6a17c47d641e583ca32da504c1d919a127fe14182930375179e19b85e685170a2c4ff499180ba2642165c05d0595281e02e8b8e8df70bec37d4755804a0e1a10ec2b90ea905e610e8178809b013489d46c18be21b02502c59917dd27fe1418dc081c32ac4873400b81c2002a4d2c1d91349157e1e9855e8bfb076455644038bfa100a4fdc3150f99198e2f886350cc507ae1a481ea84c70a7413140c1858a03024f9c5a7144924661418f0c8893112416f82f7123127c61ff83f493df) (ReplayFast.packedGroup 6 0x11ea11ac4c7106d061e25482c707fa061c891909d04122fec2db91110f023cfc11a4523876a3d5a1fec28716d90b1e163854919e90b1e2919029003d0a1e1e283fd0a7a0b1c1438cc321423fac682453d850e017466a43fd850e3002163c54919e60a1e1e283c1050d0a9e6b681cf09390a1e14383fd054e0b1a24ec3cb0a790a9e8508cc90b6e01745fc82a7037211d425a8cf687fb15241438cc0858f017461b805d0782358c49c8dc4850f0f141fe85bd050e0b1c01190a100ba12747f781df0de21bb43758eaf0eb61dec7cb87990782113c3d28f751ee616e41da87111cd91e9601187a48f3323dc18883c11cc11276011849d09ce351406d84b50b2a0f04703449d9fe20f0450e42c7850e008c2de90a100ba0f041638fef0dda1d6c7cb849c8e5f252403e42878b7a42843978287180d1cbe02e8bfa8b7b0ff42a4801f0b7a1cbc38f879911f212d47f786f11d5e077c47f83b519ee16e471b87118e223ea247cc0270b7a10c400f479980ba007c0138dfb143a1e92397c01f0b7a152439781df12de0f044bf472f8782242a2dec027003e0ff42a48c150e3e241c62f45238a922ffa1fec05d0a920f042de83fd021a0204104879921421cbc4b784750a46434a3ccc2090782017447c879917fe3fbc291c6f11d5e148a3ccc05d004e37ec2188c4287fb009c2de83c112da42843cc895107fa398463c83cb03be3dca1fec02709620ff48508027037a32024a8d0a100ba312c2188e068f4b12c42ca4799804e139c7cb87610eb6384c3be87990b6e3fac4a88f3518ed1e6602e8799210601743d2496d878216f4485896d03be15244b7897f9c5e0f2c47f496f8962009c1fe496d878215240138c61037a317a485c54900ba009c6fd902b1e4916f61e0805d003e4284485810d0102082416385bd093a30ba2dec5bd12d9242e00f90a100ba242c24e80271f2e1d843ad8e130efa09e45148d7c9217242c615496d850e308a49cc025086124b61e59090923f00942ca490b804e30b46178f851f2d241e25880df0b2923fe7b98c5e91f307540e58c4291e70da414c4895885e221a434c02303aa25ba3cec1870f3900fe0d0802b007e286a42ccc451b8621a470147db8b1e16440b886791e6e3a323cec1d3143d06d63c7808b0035059e0b381b4814307f40504549878215223b7c6ad123d1dae4ff8f308933126463a454980a61524680406f80de420c64945498aca15240298af08ecf03a48a186f10dde3cfc7c68365046e397c09147658cf619d426246b98d723e822a4c5490eca0efc604476580a6341a3a8c15b02e21152371c6e317b62f0c1438bbc8e5f301c5fd828717f11c4e1ff85e510291c3e0018c1e8dc719c470181871b85152602983bd078a3002146c28d17ba3bda1c0c8f717d5064646c890680a715240c8855100a601041c08b9a83230f042a4819107022e52298cbc50b722fa20c8c19100a50e0602e8380889b1d4403f440f81d2344a1c0c3d5010a0f041c0438b83923c7a1c0c38107150f260ec8f7287170e2c00f80530dc6335a1c0c38b003e014c1e481cf1ee506ae4c78f2680a7014c02e840f03561132127cb7d049e2dba0bfc1db2169014e2a883c10356300c1c0840f0716014c1e4870f0ef21d8c881852507aa013c1d7877d1e2e12c438984c315da02c402c87f90a6205fa389c3af10f90e060d583810716014c0d5852507aa0e9c1ff8bfb0bca16dc4de4055888a0152384c01111f11a5e2b08e66887f10fc02a4235839608d2303c05d170516ce0ea80231d7516062d1889c8a9315242074191804a06422b4c77b0eb228ba2a9cf2518f9140e6f58c191b9513ee01289f2844b101c3b741ab878608940d5819c844b089402e806d0716014c2d4852507aa13ce1d588808597131c43e41ab8aaa01b41e483d5071606ac00f850309620f6c4b682ca835701b41c5850322ba1dec3ac85a9079206aa20fc84b1a91103e1c5801e872312c400f41ab89c206ac1c142cb8f5213ea13ac8d9127506ae78a855b1f4a3b720b9cde910963872029c503003e06ac2a9805302e6301c1e4870f00ba0b2c4ee8275035212c41e483d5072207f42c08527183218f41938313098e1a5c49788f311fe2164116898e872312c41ea810113260ffc26185e5125909d60d4827509e601ac0bc839103fa16042938b1304d609a432885dd083e409c20789f087231de43b181a909620f241ea8101132615a42848391000206422b4c54f0b1a0de433b84cb06c6246a281c553003e014c0b9844c8357154c0298c0302e7140c00f8569035500fe00b803f02e605522b4c3c90e1e1de43b187dd043600c47df41ab844a06aa281c1ab0aca01ac1ea8503169224ec0424503835601ac281455587aa1ea2281c555044906ae03581ab07aa15a43d4801f096215fc09a83c90e1e1dec3bc877d0eb21d8c78b83c50a062fc22b4c06b078a15442aac1f1146506ae1ea83c51cd22d2c04281f10c5906761e28d1080a7007c3038553033a014c60283c922aa1de43b181ab1e4914ae0fe8c1880a7007c02987090aca0f54389855507920f54295843b1dba43ba295c7a917d9140e1ea872f01090b3e010895080a70b3c2b2801f07aa155409a83d51cca12943d4808515ca2f9c111877b0ef2014c3be42cf87aa0f142d9419d803e181c0ce856918160f2450283d5017e)) (q (ReplayFast.packedGroup 6 0x334417385630b6e0592173c94b101505766728cd1120a11242db815c85bf257415a826685ab0bd42de881105e620320cacce519a233c41a485b90be60576439884d045620ea09ec579016d04d60d2802b139e13b205bc1350086008c07080b7032a04f40ae857c832b00ac0d282b100c10576021802b028e0b7a05bc135004600ac05b80e1032a057400c81010046055c2be8ed71ff2303c283880b103e206c4068821101e1464356853305ce386462a891f19c906560118135005602dc0708195034a04fc1be833b01fe15ec4e7862906920b5426f433b88ee303c283881f10220cec35786a9175e2084505882288ef008c09f81a50056010c27889cf08ee13b641c82d5053a034a19dccf10a5a0cea16fc2df00c104d6080813482a313b40a886af0d3a22b2157c7f1109e10bc4234151914e1a644554135832a0384011882912ba099c15780b70fae04d42b2899302a116f642189f510a10bee408882305f6202a1a4cce519a233c42dc88a9114e1a944394195816e03840ca42d5837e18e416a899f0b9506561be899302022414404881b103e204429a83631b0102de0ca80b700860d2415d805f22b60e621a4c0e1032a0b7e4c9810105be24142f48a0c85bf0ffc131c98f102902de07081951326040440d80b70ed6207c40489050a6a336a0cac1950c9a008c131802b008601840d2813d037e194c03190a901c2264c08082df0d760d241bb42df8d1604d440d881f10222084406880f0a6620aa150c881118a21fa131c1950c9a1a2c0708023026a264c08088291036207c131895d04ce0af415782b510422034408853305420b7c0df880e84c7207c40d88090a6a336c116857b10150656011857d058e00ac021806100c6008c0a3813f005611dc0ca81a5132604042de85e1215217140df826304821af41a4c3490b21098e3458023026a159413145e18d9e1b1c33c82408b7b236448884c311be19dc216428787360a1a2d9c6cb0d9e19e47c845638e76301a178c91d122e0b7c48642eb85d6265c4c382f1131914c635686b31369087e14e821e8a0f1f348a785068a4726142918a030d5e26aa291c6a90d4e1a844d442eb9256244c17589088a3333840e68cf08a1f009455b44f18c2a271211ac4c7046a21bc115884889db21cc43a869510f1137e287882705ca0bdc42b44998d9e19d47e744498c8217fc6a380e31c310d5614c83b10735099e4ff82670375098e406880f10462044224862f04c50a761ac83550b21099e74686da82a3207c406881b102217b414e82670e723b6c3c487d51d0a207428d8f2d10421abc0a840e18202038219bcff1070631ac6368f9f18510bbe635849918d90386070802303e6137c19b857c81c3264c07082ef19c9137e2fd8ef121f604f224bc5dd0822061a23ac3fb19cd10b62c6839509210a9601181f305490dee0aa824c85c30b844b586fb13160b9c4ca434d9fe2321c63f89ed170905560cf804b1d15022646c81f300220064044808d02aa057488c819f162a08544f1433783e613f40a68ef104990bbe01181f310160a94406830105ce208c31b880e848b086412242e186b60b844b542458b220d3412242c793260404153c3b110250a9610c8591069a0922143c5bf044b012c1cc40e180ba086c3e7859106b20894070821b0b221f3c02e85bc844b008c10d85910f9a1f3c1ac835d03e62364111813b021a40340cf824506ea0dec2638fa1050e264c08082251e760bba143c21b0f9e16441ac810d1f4233c4112c993020211e20dfc7cd229e3daa011c3c5004501661ac8fa0804701640118cc28303467c672405980461524679822500460a9c52f8a63050e2de42898f5d0412012455e83c1073a31146358407030241641fd812b03961d7c3ab87611d563cfc75786e709da137c79781bf076e158c0c08519046601640038033006a0a9419b83ef0e090a9e1e0802303aa0c4468042258782008c6008225050e008c2d98bda844b0a1c89180230dc6089431987611c263fbc42c42259c96380c0ef8f871ecd008e1e0802283671774206818787620e62070c11301462482011c28700462e2c0118cc500462fe401185491982008c891801d037a0a1c0c38cc903660ec425480e08367371c2db81b9054d061e561804900d6144c2c6839d030e19ec20684f1062207242be863d12b1061e3bb8dc680470a1c1638187044a008c2d981b317c22f8c55e85e1178906ce5f185130b1a19dc5f484b3157a2f1429881df19ed008e0c38869092e0a1c1638187044a148c0d986f30926061c11282c7050e427410484751ece27943788f3f004612cc670842d02bd008e01186770b1a1bfc2898d5b10aa381c06382331c320d6c32c86ca8de738140ef89b302bd148e385821b157a1f3c2c885bd1cc1125e3858186890f2274350889e87fb12241ce41b383664272112c187058e12a484e820903aa008c03886f11d5e3cbc1da8f1c83670824011812b03aa3d9c78e85230de1061e60181b30876125c1e58187058e012448187790ee2301c28982250b1906ce25482c7030e0ff414387110f46040c02481b3030231246118309000630420d9c2870f461c0c02481b3106620dc1d884c30a26121c2c641b3850e06dc0d982bb0a2616341ce8489185a130c379471184362af42c887cf190216f62448920844b08941ce453d880e) (ReplayFast.packedGroup 6 0x7f426b81a504d21cdc053c335065a0ffc38e80f9091e10e4508409f8986008c27e809f0096189c05381eb0056010c7a3857709e204241bf86c7033619d405b410980ba012a04fc0a7011e0dbc15c8371056e12ac2638577078a0ffc04f812f021227f44f3842f11c904be1ff812f131e16d409b412f93d227aa053c023009600ac0218f470aee13f427881530c4e029c26086c9033619d433c80b787fe0064097911920060a62053c023011e012c0218577078a07f4053814d1d160cb419a80cf01f1029e01184fd02a6023c31385770d9e12ac29181fd016e3384053810982a2342a05bc023011e07f412640a7934e25f4115894e813f1364324404b82ca008c26b808f03fa029c0258829013e042405b88d90afa197448a40b783fa10341b481bb016d05960538023011e07f413490a7050a20a404f84d70afa197432881b2814f042404f8577105223640c381eb032a05940534195811e04241b884ca830f236441485770212027c0a98165014e0a7433f849082cb23640118483081a061c2c89119069e0fb20a9c5770046023c0fe826902a613bc3d141538046023c0fe82690aee0cd41e280f8828b0ad40504109878a012c011808f03fa051429581551052027c7af84d70afa197432885dd081a0da4246829d02a6099c14c810902c9054e04f8f5f0046023c414814503fa15f432e84d70ca217742068152830f104c1aa41558f921ca40ab415384d2429c0c341458046023c02583c51052027c7af81fd0aee054c0f582df02aa0da4246848b028a19ec0ca89f12231059638680f902c90556011808f009620a416f81eb013e07f4209840d076244641cd83ed0b960c3c16982b90e1a05920a9c04b0aee008c0478829013e3d7c0fe815506d21234245829d0cf622940a2c269028a054c7a44155804610341d8911907da18e43658bcd032e33844358881045e2112044c6a70a61012e01183c50096023c044852b0995029e1d8822481130f14025808f0aee02241b984ca8113088c09d802303fa0934053814d066a022407c404b8046023c04f822302760a9446c81fd09ae05542be8e870cba194402581b282ab008c047809f044604ec15288d903fa135c27e821906de087c116867b0bba097c20681551346162c123422d91b2267c480848e843f1c3407c82a68433008c111813b054a23640fe824d014e053c0a08b15013a02942464215804200945b6415d8e1a20620a8cce10b6e348a09acd351ea2189435888ac824f04d409340a791b2088c09d802303fa0a941bd409f8046023c0fe809f0ca215dc32c80a7063e1db40ab899f0b220ad411f81ba814f023c04f8659014e087c7d04135826a24dc358891c826b1acc3b74127926224bc357891a814f027c04786590982029a05bcb1308c20fd2053c0a70046023c0fe809f0cba15dc32c80b702a2338472b889d10de08bc42440b78f923c3c0ab40a7813e16444cf88d9011e15dc328865d0046135c1118e87043204ec02584970531027e1e28023011e07f426b88d90afa13f4053825904d205340a28153024e0c3418e81eb0096006c09a809f03361db431185d3080613040b58d1501c2057410a8d0505de073c05b42158b72128c4fb883b031639820aece050946380204fc8d903d6012c1b9876d0ba6061c04f8416826b23644cf863b08a20a62093c023011e07f42be80a702a605140a6826904b2236409a812702ba066e33a86792232012c00d808b07e623ca0aec08f004607f41e2857d014e053409a81271db21f2419880d90982136411684ab0a45049e09384c70f92065c6708d0b1e7608d209ed1470d9104d6011808f03fa15f40538153028a0534134825911b2085412140a7826a20a4053895d04ce0af415d83b107fe1d3a053c023026a20a404781fd0afa236426b819502ba07ac09e819b06e219d488c83b1014d05960b288211012207c29c8cda814f012c1cd8287053202cc053419b843a131c1bf89190eda0adc2e9840311e904f60ae83c50046023c0fe857d09fa136409e84c306e207f42be84fd144504f62638623033608b472b813d0bdd05761e28023011e07f419a832d02ba03e20cdc19b01c104d6011808f03fa15f446c8223027604d40cf82a502aa2c54025809d00f908561d88219042a012c05283988337066c45586911151066e356869b115904f644e889f0a7220da09ac3b10046023c0fe8195048a088c09d88d9078a0934261836f06e60a1c255813501a21c34492413581f20c3c06b40e1890e228205bc84f105a14e4426408f878a008c09e804301c2023c0f5819a811f02dc01184fd027a00ac04780958a02010c4718060811f008c09e802b016e03844c98101011e04d40d28141012904d61ff890504c5023e08089930086008c015806107fe20a47458135011e41ea09ac141008613c409a42f3808613c40158067073205040528838833700ac1bb8fa303350b9e367836d0d91029e20880a6827b040409e42d590e6219c17288a8845b0d34685415d819a1e8a09ec0b70aee008c09e80b709fa057477880e110520b7c11682d505fe217c182883e85ab20344058301104508b6668899302c906560088f3882cb202c40f822d1011057605b8577016e0594011814d0bea038409e88d902ba264c17d415d804606540ae86c90cea27ba0b2c0e1027a02dc2bb82d519ca))) (q (q (ReplayFast.packedGroup 6 0x33fc25580a68133026404785490086019c0098023016e049c0a0899f0b1a147c2e385d1078219920a0cfa106b204be1ab8080824f0f140fe83c10ca2055c08484c7119a0c4c3868126816f008c2a4804300ce004c3e480a58af6055a04cd0730045023e2a4804300ce15dc009406b8d5e390a033c06b162d004e02180230a92004c04c80671f5219dc0f5820913ae267c2c683c5078214ac0a6857d02e2147c0e485d11ed6090418d815b020200ac1d782eb011d019e05280990026008c033814d007a327c045c37d028a0dfa033c023014a0264009804313ae15e4308867f0cf6446404580b706fe0adc03340a5804605040a683c100860ebc04c87870a92029449f857d03fa04ba0a6c1f30af905061e083c500860ebc04c87870a9202dc08484f3110a1a8444140b78086004c04c89d70cfe18441e083c50f0e152410d879509962f7414089a1021a03e467f870d08f1029616f81f3047e064c7ee857c8133004c0218023013219dc36586c913ae267c2c684bd228e0f14295851f0b8e0e9c28088dd0b3a0b1a04cc023014a004c46c803d193e0264050caed107102660218099014a0e9c05b409598c637fc6cb8e31012a02843b340b7804615f40fe81f30782010c2a480b7127e04ba04cc043074e0262052c043075e008c04c83c50782010c2a4857d03e60292097ce431c2a37fc71880a10c8a276a04cc3c1008615241e2857901320296084888110d61aa4442409980861e542a1824c8027010c1d380230026236401580988027008c00981fd03fe0f04163404b98c60c44718403f875621fc4358833110214d41188dfe8027008c01f857d11b2010c14689d70cea44640258013011700ac0d28141036a20e2009c043074e008c02588d90afa010c146802b00ca004c3c7404b8a92010c045803f0afa13641e0804b0756275c05286bd05be21ea052c0430756022c2be84d90a9221ac4408845045e37e46fe8bc1059e35e2045c023007e23642be804313ae19d488c828d078a0f0404580a5049a0dd410d879513422f741498113020227ba052c0430a861e52045c8d9078a15f426c80230782010c2a48373049a053c0a08b15029a0294045833507ea03641fb812e807f0f0401f40b78f920e9c39489450b3902862da85b91c4d00fe1e2803f004605440fe837d0a92010c01f8151039202dc05084ab098e148c011802b0086183c0a9415182a215f20aac1cf17fd04de09b8cd1039e31420a8c023014200ac02181510c22054e1d3809882a3010c4eb41099c5a390c67085b70211019e1d3802b1282019c15687ea826f07340ec8c42825f0e2419b8c610efe317a084ce2d1c6e31a40dc8d9c813f0fcc04f40a18782028205bce2d18d2390c71f849d19c1028602183af02b9025671384af1c61023e70a8ce518a233447638bc68097389c5e98e3113da38e201fc043004615240f9857d078a0f0446c84d909ea13f44eb8ed90142131c255808f009600fc2c7851f02ee0a4c1d38a0d200100fe01181f3008600fa025c5231c5a38dc634804b1c7d023e3e48623012a023a050c02303e6010c2be89d7051a1a142e983c1075613045e68673095610544dd89cb08422702047c32d011d027e052841c812b1f2431182e0811f33946288e1119d2012e012919c8087008c021804b1052144c2c686351dee236427c84d7011e0a2c33b82610a9e3f642f890e312aa1772047c5131dee163446c84f91eba135c7d086b911fa1aec5848499034e098420889a28097010c01183c50a4e0f04025806b14c2060459b404b8086008c27c83c10a26163429387cd0f8a3bdc46c83c500960a2c33b82610a9e3f641bc870921c60e745ec80d709be303c07f89d48097010c01184f911c2144c2c68ef711b2135c02586750a2601240bc839d17be05242a7861f0c3a0a6420885dc8097144c77b86850ba617142898049073a25a45ef828302920caa021c3c10046023c025802b008613c404a852b016e02840a281090342027a084c1fd02ae2c4c77a830d07fe0fb480b87ba8143008c29584cb005607f4585804309e2135c050867f025e04242ee840d091504260fe826b0cba0cb41a8848e8143008c29584cb0142069401581fd161614a402184f109ae0a642be865d0ca205442ee40a1804600ac02180a1021102de011808f012a14ac25584c70096054c09b828f02aa227c0b2805f22ce105c1f880b682cb008c04780950a56057625582ca82ab04dc13f828f0096010c011802b0a9504de011808f012a012c01581fd1616010c27884d702aa20e40ae857d0cba194409b85dc82bb010c051807c82ab008c04780950a5612ac263804b005607f45858529008613c4050815716260a641e28061012e15f419380d102b9054e011808f03fa02542958154825f194416883ec816f227c44a87fe814f21bc44f86af1139027e0f5837e8137174c33988f4812b008c27e804b008613c401585771e8e027c0538911099619dc4cf80950c4e0b9c0f5809b05e6409421640958096029c011808f0aee00ac26584fd06e2025417340a78096027c2bb802309fa023c05b8627014e07ac0978f3d06fd04be025809f004602dc0d0812e82a3104c09bc08b13e1029e0118577078a13f40fe84d7025e0534053412f808600ac084c061016a104c87640b78046023c025809f0056010c2bb83c509fa) (ReplayFast.packedGroup 6 0x34f20acc447129a1bd470e41559ab238bc67482c50f46076c16b884082a705cc0cc855922ca34f47a78de2828b3dec090c0d9007d0316010814480df056409080410436073403783d5002600840aa81bd1b6901be0ac8121039a086c0e983d50276056409081cd0026078c10d804100422b0c3e780bd0206043428d861b00de40947f886e90dda1bbc375829b1d263c5c7c68eb70ef607a425881b92112048c22f83b30bce03140a941e989b2324c2158d9f1d0e20020f1c21b029a074e00f815581d205520e6c04107aa004c02991231c6504860ac812103a607320a2c5a90289074e891805307aa004c63083cb0876240c3bd8edd18c90736029912318bd0486029821b07aa004c0e6812118ca30c43e78103021a1c3a090c1cd03c6014c090801f03a6318a090c1cd03c6086c3e7810d07aa00841d890e7090a12a401f8121089d078e05b814d843601240a687ce839b014c10d83d50026008463d8c2b18be01243e7814d18f202f43a68ebd0b52138428483b50ebe078c79986d7092612e42b7853b18fe18f430b8f3c82b307340f981e903d605620ffc2c503b227820f4cd111a26014c67a81e903fe087c112822b09b21dec37590af15a61cd468680ad1a29087e1e680211b5a36ac84b859f2162025451a84d91b66076410f422ba12e23dc7304225804242c41678e6083ff07a47c9870d215e1bac3bd90971a1d07a61e681ff15de0f540118453071600842298f1f07b61dec3be86eb0eb23c5c857838709b207a407386d30a0507a66b58db303d2087e39a8d8883ff2bbc2b081ff021a1f3c1048cc5043307540958fab21a507fe1e681ff0432087c26c8ff104e63dca10fc1f705ba0f340108f7303aa09cc181850284330f3460783d883ff0f340108d6b192607544d28f1f21a6362425986ed1b661d6c16c41f383e607ac60541f398fa30ac1e680210ad225d20f5c3cd22d9073602081cd1815074e75e8f21142d0736020802107aa0f3405f850a838b02cc3ff41bf81661fc20ddc6e1172106d60eb81db197d010e7578e93008505de0bb8b828367373c2718e308143276405088ca82ab12d400e81550fc1069e30680b1096a1eca0d0c9750ef61bac30687e0833702c45fb4197896a2ca478e41959bde21920c9c3e91ad506160c28a2c832313dc34086590661063e1da814f81be11040ed814e815b02b42d1809481cb03ac0728c92830f02c4654418196ea2dbc8258b8082ef2e0405f8b7082e3112c4318b8882db2e042d48b7e82cb0f540098b9c82bb34ac5d4413d83ee196409e83348267012484e87a30426041c099415999724214375877b01ea43020a9c1531925055637686ef1e2e3e340a9c0b10832116408f414f829e16c20a8c3cd0521053e16285828153074c0548a1905ca0cf20a6c51307fa164a0a5ceaf1d2627820a3c50916c501ee204807a828b13840f14109804e042209bc05319f9049e32c85268003000423141218b522722084c4eb0d6a412207fc3f301a903060248bd7167a048470b40b780a62ffa052ce9d0835028621489c280d7163c14e8ed280330064035402980520e8c12e409f8406213204cc20f039e0f747c5404383b20302011c3c100461a2c00984ab098e340c2c08d1a80470f041e28099013e1a2c26380a50026008c33784a7016e010c1b28e010142311205bc0230b4a3352052c3c5013e0264011805d014a31ac59d8b78814b3404050c74505d9027e6578099813216e434584c9013d02661e0868b098e026404fc4a31139026604c80130b46337c2d1805d173a0f2c01083c50aa502661e08098812b012433783cb09461de404a847f0ee2082428487cf219a0e7204cc68b098e026425185808133004c65c8d13004a24b204ac0490b46128c1e9866f0f021de423f87bf0ee214243da839d076e14f2047c79b0901010e500818f134d008e684801380861524009802306660f041e2812681172b0c706406b8022027a025c2890095019e0eb81c480970a4c14a403f89521652009c549008601ac03380130cae00fc36086c3074e023c150887d1c4e12a4718403f80461524021806700d6004c32c808f007e19340df83c5011604dc04c8657074e012c4b8814719c604044c98094813300fc2a4804300ce004c035865311b9025649382f10a6624a201fc08f012a00fc011806b0a92010c03380130cb20f1404581370ca6195c025803d00563cac3a84095811e15240218067002601ac32c80230d6e00fc015858d02e217d40ad403f8a92010c047803f01170f1401181f30a92010c033801300d6194c32c808b0d760dd404a8591047e464a04ac06b01161524021806700261aec4eb408b804607cc2a4804300ce004c035864d0cb2195c0df88d91a5e086c3ca824d02da067c4d087db201a052c07f82e319c501ae01185490086019c009806b012a15dc0f5808a812b07cc10d819080d70f141e08099011e152402180670026008c05b806b005600f40528109012a051401e8c9f11b202820a2c45502e215ec0ac40959bfe318c0e78094824f334c5ff815516062792035c0b7011e1524021806700d6004a052c7c91dae0292035c3ab10d600fc76b888311020a8403540b78132236401181f30a92010c033821b0f2a09340b68521033e28da04cc3c10131029e4e5873f1335026604c85490086019c00984c11dae)) (q (ReplayFast.packedGroup 6 0x256029800b00aa00b404a84b101d602b4062860710b62ddc5be8561035e10ec3a290a30c7a01bc3808eaf16fe02a43e28b72818b03ac7dd40ad812a03ac0298fbb1f262dda04acb71182e0c42026c0250099002e02a802d001602540298bcf174e2f241629123078a1e8c5f38be505ae16644334095801600b402a8053012a281c1e280ad2246007c1c88bd5023a2e8a056c0ad018a2eac0a88ba8818b12c4062811d17e5031622084b100a60f3417e8bd502ba0b142b087a30e021e3438c810308b6048a056cbb71772324c1e6904a8017015401683d50016004c0568b7b015f01045f240ad805a015400580ab07aa004c04a80ad16de01045d440ad896202b45ba8181031e2e02056c025215e010484886f10dd233b47578e9303fd02ae1ea801316e201045db400b812a014c0058bc9174e2dec5e78be7004a42bc02482c50bfa1414063400b801602ac5b78bab004a0f3484840ab896202ac5c18bcb004a42bc16281d921221bc40a586e881570f3454483da80172dc45dc8bad0016324a053c041215e2f943f38bea812b02545e48bb301ba2e9a04ac0e50a7e2eb2045c055005a281a041ca2b170d01e621d8b8103f60f6a02acb8d005b00b41ea8085078200b41ea8085005a335c016802107aa004c57a8cde80a303d4792404d81da00fa016c02d078600b41e0813b00a201e4029804d19f6014c01083d5008202fc6308a5d14b6295c63383cb059e23dc10d874d09b213ac27484dd0ef6318c61c8ea91dba05e42218447088a170460a908b001200c401a80330106403414d8e870e863144161817e809b04ec016805100f20254604804d1a32032416788f709b21dec37590af01ce33b46518d1f09ce332c74380551a4a086c1ae808a80ab0f2c47b877b00aa0b3c68f84db15522a9467680210eb20e142f5844b07aa02b40378d270886196c3258a31076202cc467404d98122b0c68c83cb059e23dc25284d90ef63c7c37590af01ce33b430681d51996068c743810f201a084c02640958082029c04a83cb0e9a301a053c041009230141e588f7094a1de43b880a70436109428987cf080e1d542c940a787aa02fc0208c0a812b0104602406fa12e15843db405180a6014467d805300822ffa028c05100f200b409d806f015603147c980af07aa0ec451880b31586183405388b101ee07bc04a40c5879a04ec15180c5021a00847b9897503b21dec67687591fc6043a062c3cd034102ae0378c08814f358473b90e901b612d437686eb1fe23c5c3bd8fc30a6a0f8a037c3d5027601441518ac300f2010405f8c0b04360d740a68f05146e1f3c23683d5096a02c41d890e7090a1224463893d1302273415f894702c2029c1a1405180f2014c037805119f501be03c806f181202ac05780c504361f3c081810d034d03166fb870b1ced02be0a68d24815700841e6819680a3014c01083d5008202fc61c8a5b14ae0142037c3d5027601e40248ac3008202fc037821b029a327c3e780bd0e5a02ec081851b146e0a6c01083870ec21b9c3ae8f8d07aa12d40588ea10762031409280350066260c5368a690e4d01be0108a75188229c4028c1d702563acc03787170ebe1d5c05580af00a205f47578254812b012410d835d029a327c3e78a37017a0434743826906de3b7c268865f0b8a0b6a03cccb700822fda037c4eb1d66075c6478ecf0ebe257c0b080331d5e0612016c02107aa014c016806f0026448c7198079037a38ea03cc7d10206014c89183d50026043400f80031a9d01be016806f21e607ac0ce402d80de04ec016827500f2448c1ea839102421f7402287d10e06086c2b28053012a28cc0fc811302164034741824b0b42444c15c84c701c233fa089c29d022501e609091230fa2014c71780790ab6042c00f8d4d106223da090c7dd008a1f4489180530222043403c8391018a33e4381821b03f20a640788391003e014c64d8ce3023b156c0a740958aca1b4203cc7dd008a1c0c10d912308160a6449d8dcf0366212c0788e10805b01bc0108121005a02540fa8145026e03bc03c800f00fe08240f581e2812b01bc090802d004205140378121005a02540f48053003e38f46eb84eb059d02560cc859922ca06b465f402d82762a6401681f503a63dec0778d1300a6102c01085590b3245944b087790efa136478b8e87160a1fcc03e80a3032a38bc3cf8d4c805b2a6409d80951ef607c406c81531a263dec0f8802d00424434029840b0ab216648b289610ef61df426c8ea91e2e2c1403f861900fa0d1c1048213020e032c0cf801b02ae04a408e8e9f1c32076c0e041539532014c0aa81591abe353402487a3032a028c397409580a6102c09d817302a606642ac859922ca32fc6e78de30ef606d484e87a3012a3c5475485730412084c0838deb0c7a070c3d582c105a904860378021037204843918145026f073409b81e9a13a08240f1cc8f199907365158199192904860108121028a0732090c021024238820e6c1cd03c6107c6a041e3839a008401f80df01ca363a0e6ca2b0332324c0a88d388373014c037813b081606e40fa81d31a2600841e6859922ca25843be84d91e2e3a1c0e641d39a26066466241b983a606e407d8f7a83a7014c08687a319e90736582904c8373014c0b981990ab2459465f8dcf0ef606d4024909d1d520c2410481c3058a) (ReplayFast.packedGroup 6 0x512071c0e301c906ae0d58050832b065426588d2835702140d581a6835f0c5474d80f8835b0ec446141aba05200a20d3c3c50015032600e8f870f61020e40f83291151019e064808309d60b1403340f5808203d20cfc55b033d068e16280e4828f190c323814683431724789400d897e0f9c33b84bf001a1632063c7e5018d051626187ff094212b40a2419f83b6190c3f44199881206620cec677097e123c1f3899f1ea60e842c680a30ee504762f287fa818f04740634199871e1da43ba8436832f03a45fd402f805e020a0cac4b7095a051a035c1f900d504f61b9813c831f28c45cd418b879e414a025c2810095061636687310d9d060e396888883030ef4009417f8162014a002c005154505f60028a1282f3001477c4177800a396a0b9c00519c905c60028c7282df0014638416d800a369a0b2c0051851058e0028c7482c30014682415d800a2d020acc0050b75055e0028e5882ab00146ef4153800a38a20a8c0051ca5053e0028da4829b0014683414b800a39320a3c0051ca105160028e48826f00146d0412d800a340a090c0051a11044e0028d0a821f001472a40f7800a393a07ac0051af503b60028da881cb001464e40e1800a354a06ec0051aa9036e0028d3a819300146a840c7800a2e92062c0051a9503060028e24817b001467940b7800a3732057c00518b902b60028e228157001458c40a7800a38b2045c0051bb9020e0028dda80f300146f0406f800a31ba029c005172501460028d00809b001466a403f877a00a60028cae803f0eb41f3400b9802001600f8025001602ac00283d50116004c207803f015600141ea804d0115002e1ea800b00ba007c05580050116004c1eb401f80a20016002918300f10016062801f00160f3400284b5017a169c1ef87810f7e02dc1d180a6803f002c02e8005003e00a461185a707460f8428483cd02c500161ea808b002600140298db9018a322c01280ab086239aa029c00500a602ac1ea808b0026002c02e806f004a12d404190291c15020e862911080df0f5404580131b0609e4375877b222212a41e08db080a70014028c08b07aa004c00587a9181500161e6807909f60f3403c85a7015e014c00583d50f52014486f877b1f061e043df8f3f0eb23aa42f28c07105e0e0c5248a451806001426d84e50ac2083c34b827b00de10fc69681c7087a1d241a0405380f2020c00583d50f52088c02980ad17fd020e1e18082815f0f5400587a917ed02b6005802b07aa022c009816f018101e61e680ad00f202bc25a81ab00160f543d480bc815f01e405683cd018a02bc05e40c58aaa002a05ec07917f502be04584b51ee60f6c0e4877b03da198450440ad80f232a2055c3c1011502a60fa85f6814f051c1f0409587f610d2045c0790aa1020e60381b117f101e602e800a80ab00bc6e74051895212d4615402f830604ac0e58250805b208421487ec801b0e547a9400b801a0f54021802d00a62e44005802d00aa448c5ce400b87aa002c111800d0109002e005802f00aa014403c80ef1ef600b41e84079805e0f0c028802d01062e52028c02d001a2e6a017c00d07aa010c017402d801a0f54016804384460212006c3c5008600340b24043808600345b64043a30600ba006c3c107aa004c02183c5005a169c1e68021105e00342f240438086344a006c3c1005a073c016800d2306014c1ea8013062238d2006c3c1001a010c1ea804d8026344a021c02107aa004c028400d87aa00b484e820900420f342d390df226e2584417877b0f021df40ef87bf0dae3c5c00685250316387c05e8509025900362f5800d0aca0fe4021855d0dee161c2c28631099a3eba021c6090c161622017c055005a00bc1e08b6d00822e6a017c02d005e2e540b88b6c805f085401f8b94803700bc00d400b80160f0c0298055005a0f54026801301520f5402680130086015401680950092086c25d80ab16da0f5400980e7215e1bac3bd804107010136029802d009a007c5458b7707922f1a026c08b005a029c5b680ad009a42bc375877b00f223dc5f640ad96e22ed460b889a814f3e4c021404d81ce2db2021c00b0786014c02a802d07aa013400980a700862e8c5bb8bd1178e290475c8bd480870f54009809507aa004c0218b6f16e2093c5be8b81088e1bf42ad83cb0771010e10d87cf02060f540098042814f0f540098053014e02a65bb804117a9029e10d83d500261f3c0a68103012a010c5b78b7f170205b4162855b09c2076c6ab854d0ae1010e55d90af00821bc43748043175102562978b74809b002c02a802d012a0f541e0817715e6013204ac02d1711013685786eb0ef601045f99177176d002e0168b95005a01540058053009a0f540098a0722461f4400f8bd5021a156c520871b17a10136005804d005a015450383c5012a2e740a88b9a812b2ee400f8049061211f45da404d80aa00b41ea804d16f6025400980ae812b2dec5e48bb317ce01e61e683c8809b002c02a802d009a014c10d8079175a2dd45e390bf00921f9c25d8ce880f3086c1ea801300a602ac258809516ee012425d8b7d079601e204ac0eb0962086c1ea8013217e1bbc3758eb70ef6029c1ea801300a604343e7820b17a9013602a802d07aa02540268bad179602fc676404d87aa0154016804d02ed02560168095175a2dd401287df007d)))) (q (q (q (ReplayFast.packedGroup 6 0x6e1dd8133077a033c0dd86870036017400f83bf031e01ec26290eb0f5a02940c58db51cc640a4641418b8cde23ec47580b11b3101ee06783bf026601ec1de81bb0d0e062a0c7c0cf077e04cc03d83bd03761a1c00d81990317017400f84c5031e02c425b818b11d61a5434e88e7057223020c7c18f186506660678597098a1eb444e8803014a109c44b418b816212dc26288e48267033c00d8d1d077a017400f83bb031606641cf83bf0266017400f80410ada31fa0ccc0cf098a0f9a0c5ce711cf610ec82c84950ada0f4c3ab8e470ee20e7c8964133808231a203dc3bd019e06ec0da81770096017400f8299158601ec68e8b69166601042b68a7b07862d5203dc17700960ef406781bb0d0e06d414c81330c2a08f44a98add15d6165c03d4133826605de022810700f904ce0dd81b50096172c14c860f0c2a06ec0678687077a017400f80b1096e04cc0bb8b5f16b2165c02088e514ce0f0c2624177958618543378b2f006e0f3c2048893033104ce47688db11de23ac35085f911e1006e111813b003504be262808c8037006c03e808d019e0eec262401b8776006c1df8133020e06ec0678687077a012c02e84c507ce0eb456182990f96199c0808993025e131417487870f0a175425b8566811b2d0c1f3401b8266041c1dd805d0166033c26283bf07ce2d0c1d6807f003602345ef839d0f42171c31088f48267041c067804b00ba3e9c099412f80ba007c678818b02ee04ba099c3bb098a14dc1f3851d075a2d0c1ce401b80ba04cc00d41bb842e042c04041b5844604ea0d0cd8506d6379a00bc21b0495003e025821b0fba1e54125800f002e0f9c4a18962831f01046dd418d818603e20c3c3bf01ad05b606e87fc8297200c3fb82310fdd035e06180f90e1a035c389405b845e08c402d84d4825f01747fe40d780da0ffc06b801f206a2cd407c812f077a20546888ff3161e0e94409412f87f6205206bc0d7004a159c1c287611c263c0c13c8b35019e32a206bc04f0166030c058806d166a0632061c091019e1c52048c0cf030205b481a83bb1f2602441df80d701660ffc06187fb131e17940f38b3881af05b41df83bb0302033c06b8205035e388206bd0351f2602440df80c38162007a048c0cf030206f403681bb01860b24048816d077604040da810d01ae0c5481a80b3025e052c7b0825b030e0eb45768309204e3d940078017226606843f88783031d061e059801f116625cc0c3818f0b5e32ea061c06d02da0604067810d018612441f28e9b1c4227ec0da8844837b09940b641bb821a02020daccb703ba27420b6c181019e0212097c3191fa1033e067812f000a04343e8412f819e0c240228015021a3d8412d8111077e04bc74187d8825f0434040821b0612005406b804500922d0c14f8353149a033c184804500920434040821b025e3d942eb8b43077a172427f80150122035c0888f6b061e0c643d383bf00ba007c341862108e61cf47368c8d02da39e2097c10d0186124425f812e819f3a6c71080cf036905c60b881b9808205320dac09101e6043406b87cd08ca123a0d9ccb103630eec01441ad83ce1d020d5c3a1003d06561e7850d22c1064e27b847082eb2264217842313f1014e21d8174803f064c02981dd1712043c1dd8b9501d23c2a006c4bf001a007a029c053173501561f38ac322461e8c8738055135a174c01d4053877a014a0c9cb6d077e014a071c00b01c601420c5ccbb01ce30320bbc0b1197505d624a90b682db4164020876119c2384c288415380921ef2088c1111589052e0868f62800f001c715412f8d06044409741478182126c0a24137809e02ca04ac023022500ee847812f0d1100e64b38ebc800f10241e783fb092a10ec3ab875d0ec61dc43ba8eb71fca0e340c5847b0866025422b8007007200ec1a2862b0bbe0aac8b183ef0e86133c2e04001887600047b740678296051c03340ab958602aa087c10f00a5048610d87dd01021684022810b12ad043e087871f0009043e009827c81d703ac45b897b085e25da075c0eb116a10a44bc40eb8846108445c40dd81ba223421487fa81bb108c2108804818b037404380c481c3053405ec0bd0026021c09040bf826e02fc087409f80260012017c02f19ae01745ca4055809218643d1804b073e439c05184170b7e1eac74185c90ba6187c12686c90e4207bc3344043832630ea017cb9501d6010c01e802f0056088c2bf8152805f027c0b6802f013e05b401e82230afe3da430c822102ea41941f58054813f166c2b282230afe03841d289911f6a027a0b6c7c11991054e7b489910c320184438822081d734441de80e18afe0012063c39f16b502a630f8556808702a40e78043077e1b52054c1cf0b5900160028050803b05dc0438152800b06ac00e80a900ba0ffc00281b08153017401484ad02fe02cc0548f93098605b2054c05d005202cc0bf84ad0092186456182230276031c1ff800502da05cc0ca81ad09862bb474180a8818f00a43d18103078a017407584ad018e000c07041b1875202cc014817f118505c60b2816f017e05c200ec1ab003a002c02e805300ba00a40bf80e9095a012484286ef1f1a45bc08f416d87fe0014469401d828a05b400e80af82e2021c057416d80ba06ea00ec01d210a1bb484080bc828b095c0b640c1821e021c06040e58162) (ReplayFast.packedGroup 6 0xef4005400f801606041e080048017002c020814d001e0eec688400f801e24cc005c017003230241de800a8037323c61d40198036007400c401b803a006c00b800f00ba007c63b8c1b0f2230b200ec3bb0015006e00583bb001e11b4005801b0f46004c024872f0146439c1cf804b22463a0428e85c70c4e088c09d909d1586234429b83e50f15006e00b80230016007461381050776006a011c01d088e01740ca801e803b005c0078bf48037309c0018c5e8033005c06b800a802f0efc00540158776061a005c1a700160f0c00a91230009005600c80150036088c09d805d003e008c1e18f7b127600ec06c86f9003a051400b843b028e01543ab878d1d7a16c40b9805108020582011c0150036088c09d800f0062008c00e40318032005401886f9008a1ccc00b4055888e411a022c079010e02da018c0150036088c09d800f00471f443ee87030026011414e82988033005400d82230276003c0a8801901821f443ee893b0e06004c022808b05322cfc0fa884b02e500668918058802b005402c4017801e031200ad12301c2012c00d8223027604445768299043624ec00a8173001e25943e88103002e28cc0e481130c8600643e9835b03460c1c3a58e931d7e42d4237812b01b500661e18178802f448c02e83ab0096006c111813b02222bb414c821b127600540b98965001e007c1e1806702fa03ec33387530061005602e80f103ea243a009c2832029003e007805700aa005400980af0f46003c02a8057002a005c0118162802b017400f800f00ae0154010801500de005c0b1801902e605bc270819e804704340114057801e0f140a6805d003e003c0108019002e05cc02b84e1033e044a00cc01900d61f7407781f5224101ae02a800f00150066007801900b30f0c00240558102015202bc015001e0582028c113025a0e5c028405580da006600781710782028200ac00f0032005400b80cf078602540b84019802e086c00c80490a261f3c2128bd90b25006610d8017019e00642c88ed900b23f8200cc0cf0446003c09d821b03f2015c00a83c30afe149400b805d0112015404785910f2a3b642a28fe100d60acc15c807b02fe132445f80190d66232a044c0cf002a0f0c007801700ba007c0768d1d02c60be40534055819e022410d81f9002a005c2c88ed90eda3f8402a868d056e02ac23584690f1502ae0078017099102260078017099201de291808900ee1aac35189ae80ef02244d886b1141d0056067800f000a00540078013078d005600b82230276028410d87dd146600542c88ed900ee0352050c00f00090156111813b0f2a19f428a8054811f017415f800f0036088c09d80570171006647288bb118222f4474833905ee1aa40ac87c30f8e1c94771821104ee08a200bc223001e04ec00b8005043607e402b80cf098601743ee91230fa21c0c1858e9d0216028402a4017802e003c04783c302e1005e04780cf0cae005c0fb837301e6064419a813d126a23841384017801e00a402e800f02e602ac00f80b1078a005c249800b01ce2ba400c40ab801e02f2047c00f0786002c040c00f002606e203dc013011d00663dc811e802f0f0c067800f00ba006407980b302e6005c03d87a3019a05dc02e80b30052088c09d807b00962b0c3d5805d003e02c43ff87f70fea128417280bf100e195c0a8407b80ba007c0a280c1016212843ff40178446003c09d801304361c0c0bb81f901021eac08580168033033c111800f0276017400c8107021601ec10d87dd22461c0c05281f906164034050ce831e620af4430407b8782006408383c30446003c09d805d003e0284561804b0f5601ec04780b10fda1ffc08c87f68143003c067805d003e051406080b10942071200cc0cf001e1e8c06880d3002a00643ee81930181023e111816501ea053a02bc283051e041c4d04055a01a268201dc0f7010e02b2018c1550f3a055a00dc0ab010e18040ae40178496092458a8206801f003c0678177077a005c00d804900620e7c01d85db0b9e0e7201dc01b077a05dc067800f002e00c41cf8ac30376012c3d5803b07ca3d2a01dc01b009242741de8177019e003c00b8031073e01541ce804b15861eac0dd82990a821e842e883bb0a6e09341f281c900760eec02e801f077e06143d782bf0f96015c020808d9672279202bc5e503361cb446a405582ee003c0258ac30f560ef40678031073e42741dd81bb082e174c01d83e51e961ebc365824d06520c5c07f40318776012c87383e10bb6105c02a823a8037017405983bb019e017400f801b016232cc656856d1961006e067800f077601741de801b075a02940bb81bb009600c409c861f07fe05b2018c3bb077e0ffc020811c80370eec02e801f077e006c3fc805d003e01040cd401b87fe28c459c88c2802f003c1dd80cf02ee0ef40dd804b00ba007c3ee9123043600c4052808103f2040c0da87ab02420a643e98017017602341d6817b21760af424980a107fe00843ca85910a1219b4747818b0036015c2b58cfa80af05d4464401b87fe006c02b86df0ec603741c9405780ae02c4659401b879e4584204808f0ed1003e111813b019e006c10d812f03f2448c0bb83bd0376012c14c862d1d0603c41dd83bf098a003c103412f8fba0eec097418b919e277c21489c68267127c25b8cb28037006c03dc05d0165)) (q (ReplayFast.packedGroup 6 0x1fec40185e5045e016c3f889930bde07f4062403f801e011c338808a802b0efc1de803b01e20ffc00a803d00fa013c059803f052e262400b8847105a03cc03d403f81e200fc1ff8015002e0aba01fc015007a01f40278029016600fc078827107fe009c1ad803b002e211c03d835f0fe203bc08a86bf10160b3423a403f90e2008a016c6550c05005607883ff004e0054031803f02ee00ac027803b0112019401680a10bde045404a87fb111602d411882bb1069025607885e51f922ce2032c0f10e0600a41ff8177007a01f430c80b306b604040658065108e213403d8231105a030406385bf1e22183c07540658e0600ac01e80b306520524030806507ca02ba016c02d1015022601e8619014e02244388060805b03c41ff881500f6005401e807d0c3202cc1ad8905029203045ef80c71e22205c307802c807f03c4015803d00fa03e4386872f012a00ec405402980a200a40378c0c805303c4028802901e2014401383bd1a2a014404090bf1a4e1bc437481e70e0e3ccc694803f1d82458c691815319fd00fe028855b1a4d00a60c38d1c804f00a4013806f17ed009e078803f001e073c86986e90ec6033c01380970136032406f409b839e434c376875b0de23ccc37480cf05ba026c2ac81ad0f2613a426e905901e2014456b8ad91b560f4c2af86dd0db1026e02880f1039e434c3788eaf019236cc6d78127227a35aa04bc05101e2003c01f81cf21a61bb43ad8027196a3af4319826f09b241646d98daf0a5635aa01fc3bd01e209940078025007e02f40368daf12b636b2036c777001d00fe65b803d00fa013c059803f194e00ac031801f15be184c2e185cd0c1e13fc239403f84ca013c104855b0431009e00780f1004e00fc07a806d03ca0124066402782e6025c01383bd19d9009e2ad817300de309401281cf20b6009c6b280631b15025e03780f11b120324612408f81e2264a025c2b90095021607884c4810700ec03fc3bd00f1014603c8051077a00ea03bc0dd015a0adc034405180a201be1df807880a303c4028868b00de01dc2628133001e21bc078868b011e0d8406a8d8880ef03c406180fd012d01be028808501e201bc08280b901f205dc03f8077001d01fe05a813704fe02dc027407781e201e4037868b020a02e41de8017098a0c9406c809b00fe01dc20283e680ff03c403c868b077a131403b810721c601fc30c8083029616bc51880b6820f2f342a383e6820b03c404d806f0d16025c2628ed9065e3f6403b409781e2025a04dc0f100de1a2c1948141012f388438680f107fe204440a807b06ca159a037c0f100f21a2c0378329012e03c4345809b00f6159c1b28135102221bc62d81170fed026e07883ff112221b434f888680df03c4345806f098a026c43c88770d2221ba04dc09b115e1aac451409b8d261a7c450406f81e202e4710870d104a2044349882280a3021403c868b00de014406e83230572026c07f80f107fe1a2c26285e302d612dc65840ff81e2061c03c409b81e2061c07880dd056e0ae404384c501361db205bc0f100f21a2c262914b0d0a17141f380b700ed03ee078870c816f02f43104085810a03ec4294085909a03c403c83bd010a210c35786a9109e02dc428408580f2021442788450d5a0f9442440fb909a1a3c34a869d10a2213c751884280f303c404f8078817303c405c408390e6020c355889c81ef079c2d540f5813a2fda078c3bb01e103ce118884c81e30f0403c40ef90921fc408d884281db00f405d8e8b00560182073c1cf0cd50386015804c81bf36c46d581530ae903561fd8bf7039e035206ec9b70095036e05986190b7e01f2056c9b70159035e0178e6a80030fec602800117fd001e0038b5881ab27945fb40598aca027463c8c9700b1034e5878d0d073e458458140d198f631942b68c82819f06c40c340b387760efc4478a46813b0efc03c4097830e1312045c1370fdd01360608060807700ec1df804d03a2053201dc08b03ba00ec04540078c0a288400380b28077073c01d40038882000c06f810320a200f403e40958506027404b8f3700c204fc04a40cd8202264c40540c782ee1c0c14c40c5a2e22d4205fc2b70f2d018e01580bf017a0192027c03d00fd007e0328989003d011e0278046803f018c00f406580ca007a030c061003d01a6034801e8183069400f405f80be007a05fc1a9003d02f61d2801e805700ac00f403d807a007a05cc1af020100e601c800e8047183c01140b78d6e198a005c1530015018e01e806280cb00f40324061807a0182059cac3164d009e64781d709d604ac75580270ab63b2c113800e815f2acc2d940ad856a012a050c0a100ad003e02680ad077e003a056c04d015a0eec02b40ada05200c2055c0211ece279437486ed0ec63c5c22e400b8016031a053c00b089902860058196812b002c0b3408f80160d8a045c00b06cd02260058f88810f002c48c408580160872040c00b19c101ee005898e80f3002c042406f80160c82035c00b1c11019e0058e0e80bb002c58640598016311a02bc00b19ad01560058d7c809b002c026405180160df2025c00b06fd01260058204808f002c0db40458016371a020c00b1b8900ee0058cdc8063002c6544023857e234200ec04702d201fa00cc4a1092a30aa00bc00b0405003e0058bfa801b0674006400b801e) (ReplayFast.packedGroup 5 0x2fc0644009801e00cc00580088067003c00181e700ca00dc02d810b00e2031a004c003012200dc03685110dda3c5c3788eaf03ce02dc05a855b13ca3a847e1826f0bd60fe40048033006a062426e903d216a0834113833f04a61d1c233885d0c7e4542038c0030b36015c1f0851721ce14440d686f109b23cfc038808d02f6082405487cf01c60d2c0684065812200dc001808100ca030c08580c10b36026201bc0030aca02ac00781b3013a00dc07f80ad01261442055c0030aca027400783cf05522fdc0e780aa8123000c2b2809c811705ec0454039816212b482c875d0ec23e3437380911d42040c2ec4015802a00e2014c0150051001600280f680f3036c03c401f802a007a02cc0f100b1018e0318078822306ac03c40bd817a01e200cc0f10031006e078801a80470054011410f81e2159a005c00b00f101460288d1c801b003403c404381e2010a017c0f1005d04360788b0e8217054c03c4107853e01e2082c0f10bc902660028098820303c43b240fd81e2103a07cc0f1167103d607881a081e7005446840ef81e2113a075c0f103c10206028808080f703c403d40e5802a409a071c0150b7d037e00a900c81bb005432740d981e20ffa06bc0f101f10356002812281a7001443640d1800a21ca067c00510dd03360028842819700144ce40c9800a21aa035c0f100d5031e0788db0818b03c463d40c381e2014463f40c180a203c473940b981e236ba02ac0f100a902de0788b1e816b03c458d40b381e22a72057c0f11cd502b60788c76814f03c46f140a1802a177204fc3e700f1026e0028998812f014465d409581e23442048c005024902360028236811700141194071800a08e2036c0f118bd019602880f11c6d016e0788d92808303c40204057873e01e2023c0f11ad500fe0788c78804f12fc03c400380fe000c078803b0119000e04e800301e2001463d8bf71906126c05880d120b21e8c3ae81031f1a0492001c0f100f20efc5fb8c7b0186000c60f4015816601e2002c0f1002a027c04e80f1004e00540878005016204dc01f818d0122038c3f6403f81e2009c00a810f026e039201cc03d0c32031c044402981e208245a4802901ae04a438188de805303c401d903d1cd10086078803918f50056078818701e2009c00a813707fe008401f852500de011c014805700f62ce40f380710dd21bb43b18f17016240a40698fc30462232a02bc027016203c409b88d700da27941178056808f03c409b85e501621fea014c027205203c401f8027002a00a4023835f00ad011e05880f119ce015c093815f198900fe0138015016203c4013801500de003c09b83ff007e))) (q (q (ReplayFast.packedGroup 4 0xc0378005017a03ec06c80d7001e01ec491400f800601bc03f8001000a018c01280fb215e1bb43ad800f1e1203aa007c00f001600dc010806f0006000400280bd020e03ec85786f11e7e09b40458068801b000401984ad007201ca002c07f00020014041800d07f603d4372400d93ca0002002c06f00020024001807f001600940068083002203bc03a86f11d5e00ac785802f015e00a4002801280233f24000400d80fe00ec03f80010fc603e4287400181fe0002002c003006e009c04f80bd001900060378c050032000c0058105000a044400080bd01b2292c0088c4d01a50046001807f00360184008802b01da060a00dc00b000601fc00e80df01c20ad405d872d0195000600d80fb0001001601b800b0006001406c809b13761b1462689bf00d2230c00e82b5085201e44dc401b80fe008400180c50036018c02c40399dd6035201bc037012d005e00b803b019900de007800301b203fc02880850942033c03b808700962834088883c806b12b406a40338206002a010c2090011003e00286188017001403e40098006013a002c03d0007000c2b2809d001e00140048039000900263958bf6800b024400480030aca001401f8bf701620082002c00f0012000c00281e7021a2792004c009012200dc036819b00ae1e8c3fc90e70146) (ReplayFast.packedGroup 3 0x9400381e700a60172003c00100fe03fc003400f800202cc4e98f0a801b000403f800d001e03a40878031194e042465b400f80de000c03f800d005e010c059800f00aa043c08480b8801f0024007800100de01fc01b808f01fa03941b88016801b01fc00090af0dda1bbc3ad8f8d001a00447598094802303fc01980a7008e128406a400d8022000403f80ff215e1bbc75b800d07f63bec2698db509d635b2008c07f00de00040198011215e1bbc7c680e7006a03aa008c07f0076000403f8021004a01d43788eaf002201ac64480408023000403f80ff004a01d43778eb707f63bec269804509d6019a007c177000b)) (q (ReplayFast.packedGroup 2 0x52000c00b0012000c041800d0056001c438802301e63134158808900020334005800301fe0014037807f001200dc006813101b200ac003801f022202941008143009200b406e80a10d92040436740018012002c0018001001a00ac003887101e60ac400f805f010634dc0ad40078166000407f89d3001e) (ReplayFast.packedGroup 0 0x1800d0056001c00280010099001600480050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26936 : (runProg 6 (evenMask 217) (s26936,get4 s26936 0) p26936).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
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
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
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
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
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
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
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
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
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
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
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
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h34 h36 h38 h44 h71 h72 h74 h80 h85 h98 h102 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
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
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s26936 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4745 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1141,(R Z5849 u120 120),Z1141,Z1141⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R Z6909 u10 10) u74 74),(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2982 121),Z7661,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),(R (R (R (R Z4864 u8 8) u36 36) u72 72) u120 120),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103)⟩,⟨(R u91 Z1380 91),(R (R (R Z6174 u10 10) u74 74) u80 80),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2407,Z7027,Z2407,Z2407⟩,Z3258⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R Z5098 u120 120),(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1518,Z6387,Z1518,Z1518⟩,⟨(R Z2590 u98 98),(R (R Z7266 u10 10) u74 74),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3469⟩,⟨⟨Z1001,(R Z5544 u36 36),Z1001,Z1001⟩,⟨(R Z1658 u80 80),Z6728,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2813,(R Z7430 u80 80),Z2813,Z2813⟩,Z3694⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R (R Z4765 u8 8) u72 72),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R Z1196 u85 85),Z5942,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2226 44),(R Z6932 u80 80),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R Z3099 u108 108),Z7732,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4887 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1398 27),(R (R Z6218 u10 10) u74 74),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2442 44),(R (R Z7184 u10 10) u74 74),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3275⟩,⟨⟨Z800,Z5146,Z800,Z800⟩,⟨Z1540,Z6580,Z1540,Z1540⟩,⟨Z2645,(R (R Z7288 u10 10) u74 74),Z2645,Z2645⟩,Z3524⟩,⟨⟨Z1027,Z5723,Z1027,Z1027⟩,⟨Z1851,Z6768,Z1851,Z1851⟩,⟨Z2866,(R Z7463 u80 80),Z2866,Z2866⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4801 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1238,Z6025,Z1238,Z1238⟩,⟨(R u37 Z2285 37),Z6957,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3172,Z7791,Z3172,Z3172⟩⟩,⟨⟨(R Z639 u5 5),Z5005,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1447,Z6269,Z1447,Z1447⟩,⟨(R Z2482 u108 108),(R (R Z7206 u10 10) u74 74),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3303⟩,⟨⟨Z913,(R (R Z5378 u36 36) u120 120),Z913,Z913⟩,⟨(R u27 Z1566 27),Z6624,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2676,Z7318,Z2676,Z2676⟩,Z3575⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R Z5761 u36 36),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u102 (R u101 Z1939 101) 102),Z6820,(R u102 (R u101 Z1939 101) 102),(R u102 (R u101 Z1939 101) 102)⟩,⟨(R u57 Z2929 57),Z7503,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3825⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4838 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1307,Z6070,Z1307,Z1307⟩,⟨(R u102 Z2366 102),Z7004,(R u102 Z2366 102),(R u102 Z2366 102)⟩,⟨Z3204,Z7833,Z3204,Z3204⟩⟩,⟨⟨Z679,Z5033,Z679,Z679⟩,⟨Z1502,(R Z6337 u80 80),Z1502,Z1502⟩,⟨(R u34 Z2553 34),(R (R Z7237 u10 10) u74 74),(R u34 Z2553 34),(R u34 Z2553 34)⟩,Z3352⟩,⟨⟨(R u27 Z941 27),Z5431,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1621,Z6692,Z1621,Z1621⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7395,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3641⟩,⟨⟨Z1108,Z5789,Z1108,Z1108⟩,⟨(R (R Z2036 u8 8) u36 36),Z6869,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨(R u57 Z2948 57),Z7544,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4752 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1148,Z5854,Z1148,Z1148⟩,⟨(R u44 Z2175 44),(R (R Z6914 u10 10) u74 74),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7675,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4870 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1384 91),(R (R Z6188 u10 10) u74 74),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2427,Z7031,Z2427,Z2427⟩,Z3263⟩,⟨⟨Z763,(R Z5117 u36 36),Z763,Z763⟩,⟨Z1525,Z6464,Z1525,Z1525⟩,⟨Z2594,(R (R Z7270 u10 10) u74 74),Z2594,Z2594⟩,Z3475⟩,⟨⟨Z1006,Z5596,Z1006,Z1006⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R (R Z6749 u10 10) u74 74) u80 80),(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨Z2831,(R Z7438 u80 80),Z2831,Z2831⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4777 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1210,Z5954,Z1210,Z1210⟩,⟨(R u44 Z2233 44),(R Z6938 u80 80),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R Z3103 u108 108),Z7773,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z565,(R (R (R Z4899 u8 8) u72 72) u120 120),Z565,Z565⟩,⟨(R u27 Z1403 27),(R (R Z6223 u10 10) u74 74),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u44 Z2446 44),(R (R (R Z7190 u10 10) u74 74) u80 80),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3279⟩,⟨⟨Z830,(R Z5154 u36 36),Z830,Z830⟩,⟨Z1546,Z6593,Z1546,Z1546⟩,⟨Z2649,(R (R Z7292 u10 10) u74 74),Z2649,Z2649⟩,Z3540⟩,⟨⟨Z1031,Z5735,Z1031,Z1031⟩,⟨(R (R Z1866 u98 98) u108 108),Z6776,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨Z2871,(R Z7467 u80 80),Z2871,Z2871⟩,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4806 u8 8) u72 72),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z6035 u10 10) u74 74),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u37 Z2296 37),Z6977,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3180,Z7803,Z3180,Z3180⟩⟩,⟨⟨(R Z644 u5 5),(R Z5015 u36 36),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u21 Z1461 21),(R Z6294 u80 80),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z7211 u10 10) u74 74),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,(R Z3312 u120 120)⟩,⟨⟨Z921,Z5387,Z921,Z921⟩,⟨(R u91 Z1584 91),Z6660,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2688,Z7351,Z2688,Z2688⟩,Z3596⟩,⟨⟨Z1095,(R (R Z5770 u36 36) u120 120),Z1095,Z1095⟩,⟨(R u37 Z1959 37),Z6833,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2933 121),Z7508,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3833⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4847 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1344,Z6085,Z1344,Z1344⟩,⟨(R u102 Z2373 102),Z7008,(R u102 Z2373 102),(R u102 Z2373 102)⟩,⟨Z3209,Z7837,Z3209,Z3209⟩⟩,⟨⟨Z686,Z5040,Z686,Z686⟩,⟨Z1506,(R Z6341 u80 80),Z1506,Z1506⟩,⟨(R u34 Z2558 34),(R (R Z7243 u10 10) u74 74),(R u34 Z2558 34),(R u34 Z2558 34)⟩,Z3372⟩,⟨⟨(R u91 Z967 91),Z5443,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1629,Z6708,Z1629,Z1629⟩,⟨Z2758,(R Z7403 u80 80),Z2758,Z2758⟩,Z3647⟩,⟨⟨Z1112,Z5799,Z1112,Z1112⟩,⟨(R u57 Z2070 57),Z6873,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2953 57),Z7555,(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4757 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1173 u7 7),(R Z5870 u120 120),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z2211,Z6920,Z2211,Z2211⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7699,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u27 Z528 27),(R (R Z4875 u8 8) u72 72),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1389 91),(R (R Z6201 u10 10) u74 74),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2434 u103 103) u109 109),Z7036,(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,Z3267⟩,⟨⟨(R u71 Z770 71),Z5127,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1530,Z6500,Z1530,Z1530⟩,⟨Z2621,(R (R Z7280 u10 10) u74 74),Z2621,Z2621⟩,Z3508⟩,⟨⟨Z1015,(R Z5628 u120 120),Z1015,Z1015⟩,⟨(R (R Z1788 u33 33) u36 36),(R (R Z6755 u10 10) u74 74),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R (R (R Z2856 u103 103) u117 117) u120 120),(R Z7453 u80 80),(R (R (R Z2856 u103 103) u117 117) u120 120),(R (R (R Z2856 u103 103) u117 117) u120 120)⟩,Z3745⟩⟩,⟨⟨⟨Z88,(R (R Z4787 u8 8) u72 72),Z88,Z88⟩,⟨Z1219,(R Z5971 u80 80),Z1219,Z1219⟩,⟨(R u44 Z2242 44),(R Z6943 u80 80),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z3117 57),Z7783,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u44 Z583 44),(R Z4911 u36 36),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1423 91),(R (R Z6227 u10 10) u74 74),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2450,(R (R (R Z7196 u10 10) u74 74) u80 80),Z2450,Z2450⟩,Z3283⟩,⟨⟨(R u65 Z866 65),Z5175,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1550,Z6598,Z1550,Z1550⟩,⟨Z2656,(R Z7303 u80 80),Z2656,Z2656⟩,Z3550⟩,⟨⟨Z1035,(R Z5748 u120 120),Z1035,Z1035⟩,⟨(R (R Z1870 u98 98) u108 108),(R Z6785 u80 80),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2875,(R Z7477 u80 80),Z2875,Z2875⟩,Z3813⟩⟩,⟨⟨⟨Z149,(R (R Z4811 u8 8) u72 72),Z149,Z149⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6044 u80 80),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2342,Z6983,Z2342,Z2342⟩,⟨Z3193,Z7807,Z3193,Z3193⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z5021,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1477,(R Z6316 u80 80),Z1477,Z1477⟩,⟨(R u121 Z2516 121),(R (R Z7227 u10 10) u74 74),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3317⟩,⟨⟨Z927,Z5400,Z927,Z927⟩,⟨(R u91 Z1591 91),Z6669,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2696 u120 120),Z7371,(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3613⟩,⟨⟨(R u21 Z1099 21),(R (R Z5775 u36 36) u120 120),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1970 37),Z6851,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2939 121),Z7534,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3841⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z4853 u8 8) u72 72),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R Z1357 u74 74),Z6093,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2388,Z7013,Z2388,Z2388⟩,⟨Z3234,Z7841,Z3234,Z3234⟩⟩,⟨⟨Z706,Z5056,Z706,Z706⟩,⟨Z1510,Z6368,Z1510,Z1510⟩,⟨Z2568,(R (R Z7247 u10 10) u74 74),Z2568,Z2568⟩,Z3378⟩,⟨⟨(R u91 Z977 91),(R Z5467 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1645,(R Z6716 u80 80),Z1645,Z1645⟩,⟨(R Z2776 u38 38),(R Z7408 u80 80),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3665⟩,⟨⟨Z1133,(R Z5813 u120 120),Z1133,Z1133⟩,⟨(R u121 Z2093 121),Z6878,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2973 121),Z7559,(R u121 Z2973 121),(R u121 Z2973 121)⟩,(R (R Z4736 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4761 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1183,Z5918,Z1183,Z1183⟩,⟨(R Z2220 u108 108),Z6926,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u44 Z3069 44),Z7719,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4882 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1393 91),(R (R Z6209 u10 10) u74 74),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2438,(R (R Z7177 u10 10) u74 74),Z2438,Z2438⟩,Z3271⟩,⟨⟨Z793,Z5136,Z793,Z793⟩,⟨Z1536,Z6572,Z1536,Z1536⟩,⟨Z2632,(R (R Z7284 u10 10) u74 74),Z2632,Z2632⟩,Z3517⟩,⟨⟨Z1021,(R Z5708 u36 36),Z1021,Z1021⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z6760 u10 10) u74 74),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2862,(R Z7458 u80 80),Z2862,Z2862⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4793 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1227 u8 8),Z6009,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6950,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z3144 121),Z7787,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4963,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u91 Z1427 91),Z6238,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2455,(R (R (R Z7200 u10 10) u74 74) u80 80),Z2455,Z2455⟩,Z3293⟩,⟨⟨Z898,(R Z5189 u120 120),Z898,Z898⟩,⟨(R u27 Z1558 27),Z6611,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2665,Z7309,Z2665,Z2665⟩,Z3568⟩,⟨⟨Z1039,(R Z5753 u36 36),Z1039,Z1039⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R Z6791 u80 80),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨Z2879,(R Z7484 u80 80),Z2879,Z2879⟩,Z3820⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z4827 u8 8) u72 72),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6066,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2351 u38 38),Z6990,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3199,Z7812,Z3199,Z3199⟩⟩,⟨⟨Z671,Z5026,Z671,Z671⟩,⟨(R Z1495 u85 85),(R Z6327 u80 80),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2541,(R (R Z7233 u10 10) u74 74),Z2541,Z2541⟩,Z3327⟩,⟨⟨Z932,(R Z5408 u120 120),Z932,Z932⟩,⟨(R u91 Z1598 91),Z6680,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u37 Z2703 37),Z7383,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3633⟩,⟨⟨(R u21 Z1103 21),(R (R Z5783 u36 36) u120 120),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R (R Z2032 u36 36) u38 38),Z6857,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨(R u121 Z2943 121),Z7538,(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3864⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4858 u8 8) u72 72),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u27 Z1368 27),Z6098,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2401,Z7023,Z2401,Z2401⟩,⟨Z3246,Z7850,Z3246,Z3246⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z5091,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨Z1514,Z6378,Z1514,Z1514⟩,⟨Z2580,(R (R Z7261 u10 10) u74 74),Z2580,Z2580⟩,Z3441⟩,⟨⟨Z985,Z5478,Z985,Z985⟩,⟨Z1654,Z6723,Z1654,Z1654⟩,⟨(R u102 Z2798 102),(R Z7425 u80 80),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3689⟩,⟨⟨Z1137,Z5825,Z1137,Z1137⟩,⟨(R u44 (R u34 Z2119 34) 44),(R (R Z6903 u10 10) u74 74),(R u44 (R u34 Z2119 34) 44),(R u44 (R u34 Z2119 34) 44)⟩,⟨(R u121 Z2978 121),Z7652,(R u121 Z2978 121),(R u121 Z2978 121)⟩,(R (R (R Z4741 u8 8) u36 36) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4747 u8 8) u72 72) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1144 u85 85),Z5850,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R Z2168 u74 74) u98 98),(R (R Z6911 u10 10) u74 74),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨Z2998,Z7663,Z2998,Z2998⟩⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R (R Z4865 u8 8) u36 36) u72 72),(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R u91 Z1381 91),(R (R (R Z6176 u10 10) u74 74) u80 80),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2414,Z7028,Z2414,Z2414⟩,Z3259⟩,⟨⟨Z724,Z5100,Z724,Z724⟩,⟨Z1519,Z6392,Z1519,Z1519⟩,⟨(R Z2591 u98 98),(R (R Z7267 u10 10) u74 74),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3470⟩,⟨⟨Z1002,(R Z5545 u36 36),Z1002,Z1002⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),Z6729,(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨Z2827,(R Z7432 u80 80),Z2827,Z2827⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4766 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1201,Z5946,Z1201,Z1201⟩,⟨(R u44 Z2227 44),(R Z6934 u80 80),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z3100,Z7770,Z3100,Z3100⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4888 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1399 27),(R (R Z6220 u10 10) u74 74),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2443,(R (R Z7185 u10 10) u74 74),Z2443,Z2443⟩,Z3276⟩,⟨⟨(R Z801 u8 8),(R Z5148 u36 36),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1541,Z6582,Z1541,Z1541⟩,⟨Z2646,(R (R Z7289 u10 10) u74 74),Z2646,Z2646⟩,Z3525⟩,⟨⟨Z1028,Z5724,Z1028,Z1028⟩,⟨Z1854,Z6770,Z1854,Z1854⟩,⟨Z2867,(R Z7464 u80 80),Z2867,Z2867⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4802 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1248 u72 72),Z6026,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u37 Z2287 37),Z6973,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3173,Z7793,Z3173,Z3173⟩⟩,⟨⟨(R Z640 u5 5),(R Z5012 u36 36),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u21 Z1449 21),Z6277,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z7207 u10 10) u74 74),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3306⟩,⟨⟨Z916,(R Z5379 u36 36),Z916,Z916⟩,⟨(R u27 Z1571 27),Z6653,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2677,Z7337,Z2677,Z2677⟩,Z3579⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R (R Z5764 u36 36) u120 120),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u102 (R u101 Z1940 101) 102),Z6821,(R u102 (R u101 Z1940 101) 102),(R u102 (R u101 Z1940 101) 102)⟩,⟨(R u121 Z2930 121),Z7504,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3826⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4842 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1329,Z6071,Z1329,Z1329⟩,⟨Z2367,Z7005,Z2367,Z2367⟩,⟨Z3205,Z7834,Z3205,Z3205⟩⟩,⟨⟨Z680,Z5035,Z680,Z680⟩,⟨Z1503,(R Z6338 u80 80),Z1503,Z1503⟩,⟨Z2554,(R (R Z7239 u10 10) u74 74),Z2554,Z2554⟩,Z3353⟩,⟨⟨(R u27 Z945 27),Z5432,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1622,Z6693,Z1622,Z1622⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z7399 u80 80),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3642⟩,⟨⟨Z1109,Z5790,Z1109,Z1109⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6870,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R u57 Z2949 57),Z7552,(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4753 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 Z1149 21),(R Z5857 u120 120),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u44 Z2179 44),(R (R Z6915 u10 10) u74 74),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7676,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4872 u8 8) u72 72) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1385 91),(R (R Z6189 u10 10) u74 74),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2429 u103 103) u109 109),Z7032,(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,Z3264⟩,⟨⟨(R u71 Z764 71),Z5121,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1526,Z6469,Z1526,Z1526⟩,⟨Z2600,(R (R Z7271 u10 10) u74 74),Z2600,Z2600⟩,Z3491⟩,⟨⟨Z1008,Z5606,Z1008,Z1008⟩,⟨Z1765,(R (R Z6750 u10 10) u74 74),Z1765,Z1765⟩,⟨Z2850,(R Z7440 u80 80),Z2850,Z2850⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4783 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1212,Z5955,Z1212,Z1212⟩,⟨(R u44 Z2235 44),(R Z6940 u80 80),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z3106 57),Z7774,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z570,(R (R (R Z4900 u8 8) u72 72) u120 120),Z570,Z570⟩,⟨(R u27 Z1404 27),(R (R Z6224 u10 10) u74 74),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u44 Z2447 44),(R (R (R Z7191 u10 10) u74 74) u80 80),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3280⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z5155 u36 36),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1547,Z6594,Z1547,Z1547⟩,⟨Z2651,(R Z7298 u80 80),Z2651,Z2651⟩,Z3545⟩,⟨⟨Z1032,Z5736,Z1032,Z1032⟩,⟨(R Z1867 u98 98),Z6777,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2872,(R Z7474 u80 80),Z2872,Z2872⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4807 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z6036 u10 10) u74 74),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2329,Z6978,Z2329,Z2329⟩,⟨Z3181,Z7804,Z3181,Z3181⟩⟩,⟨⟨Z645,(R (R Z5017 u36 36) u120 120),Z645,Z645⟩,⟨(R u21 Z1467 21),(R Z6296 u80 80),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z7212 u10 10) u74 74),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,(R Z3314 u120 120)⟩,⟨⟨Z923,Z5390,Z923,Z923⟩,⟨(R u91 Z1585 91),Z6664,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2689,Z7362,Z2689,Z2689⟩,Z3598⟩,⟨⟨(R u21 Z1096 21),(R Z5771 u36 36),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u37 Z1960 37),Z6837,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2935 121),Z7516,(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3835⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R (R Z4849 u8 8) u36 36) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1351,Z6086,Z1351,Z1351⟩,⟨(R Z2378 u109 109),Z7010,(R Z2378 u109 109),(R Z2378 u109 109)⟩,⟨Z3210,Z7838,Z3210,Z3210⟩⟩,⟨⟨Z687,Z5041,Z687,Z687⟩,⟨Z1507,(R Z6344 u80 80),Z1507,Z1507⟩,⟨(R u34 Z2560 34),(R (R Z7244 u10 10) u74 74),(R u34 Z2560 34),(R u34 Z2560 34)⟩,Z3373⟩,⟨⟨(R u91 Z970 91),Z5452,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1634,Z6710,Z1634,Z1634⟩,⟨Z2764,(R Z7405 u80 80),Z2764,Z2764⟩,Z3651⟩,⟨⟨Z1114,Z5800,Z1114,Z1114⟩,⟨(R u57 Z2074 57),Z6875,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2954 57),Z7556,(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z3888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1180 71),(R Z5871 u120 120),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨Z2214,Z6921,Z2214,Z2214⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7700,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z534,(R (R Z4876 u8 8) u72 72),Z534,Z534⟩,⟨(R u91 Z1390 91),(R (R Z6202 u10 10) u74 74),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2435,(R (R (R Z7173 u10 10) u74 74) u80 80),Z2435,Z2435⟩,Z3268⟩,⟨⟨(R Z773 u80 80),(R Z5128 u36 36),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1533,Z6509,Z1533,Z1533⟩,⟨Z2626,(R (R Z7281 u10 10) u74 74),Z2626,Z2626⟩,Z3509⟩,⟨⟨Z1016,Z5660,Z1016,Z1016⟩,⟨(R (R Z1789 u33 33) u36 36),(R (R Z6756 u10 10) u74 74),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R (R Z2857 u103 103) u120 120),(R Z7455 u80 80),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1222 u8 8),Z5985,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R Z6944 u80 80),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u57 Z3118 57),Z7784,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),(R Z4956 u36 36),(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨(R u91 Z1424 91),(R (R Z6228 u10 10) u74 74),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2452 44),(R (R (R Z7197 u10 10) u74 74) u80 80),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3284⟩,⟨⟨(R Z878 u85 85),Z5176,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1551,Z6600,Z1551,Z1551⟩,⟨Z2658,(R Z7304 u80 80),Z2658,Z2658⟩,Z3551⟩,⟨⟨Z1036,(R Z5749 u120 120),Z1036,Z1036⟩,⟨(R u37 Z1879 37),(R Z6787 u80 80),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2876,(R Z7478 u80 80),Z2876,Z2876⟩,Z3814⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4812 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6058,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2345,Z6986,Z2345,Z2345⟩,⟨Z3195,Z7809,Z3195,Z3195⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z5022,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1483,(R Z6317 u80 80),Z1483,Z1483⟩,⟨(R u121 Z2523 121),(R (R Z7229 u10 10) u74 74),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3321⟩,⟨⟨Z929,Z5403,Z929,Z929⟩,⟨(R u91 Z1592 91),Z6670,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2697,Z7374,Z2697,Z2697⟩,Z3619⟩,⟨⟨(R u21 Z1100 21),(R Z5776 u36 36),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u37 Z1972 37),Z6852,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2940 121),Z7535,(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3854⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z4855 u8 8) u72 72) u120 120),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R Z1358 u74 74),Z6094,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2389,Z7014,Z2389,Z2389⟩,⟨Z3236,Z7842,Z3236,Z3236⟩⟩,⟨⟨Z707,Z5081,Z707,Z707⟩,⟨Z1511,Z6369,Z1511,Z1511⟩,⟨Z2571,(R (R Z7257 u10 10) u74 74),Z2571,Z2571⟩,Z3380⟩,⟨⟨(R u91 Z979 91),(R (R Z5469 u36 36) u120 120),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1647,Z6717,Z1647,Z1647⟩,⟨(R Z2777 u38 38),(R Z7409 u80 80),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3666⟩,⟨⟨Z1134,Z5816,Z1134,Z1134⟩,⟨(R u121 Z2106 121),Z6881,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2974 121),Z7561,(R u121 Z2974 121),(R u121 Z2974 121)⟩,(R (R Z4738 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z4762 u8 8) u72 72),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u71 Z1184 71),Z5922,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R Z2221 u108 108),Z6927,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z3074,Z7720,Z3074,Z3074⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4884 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1394,(R (R Z6210 u10 10) u74 74),Z1394,Z1394⟩,⟨Z2439,(R (R Z7179 u10 10) u74 74),Z2439,Z2439⟩,Z3272⟩,⟨⟨Z796,Z5141,Z796,Z796⟩,⟨Z1537,Z6577,Z1537,Z1537⟩,⟨Z2639,(R (R Z7285 u10 10) u74 74),Z2639,Z2639⟩,Z3519⟩,⟨⟨Z1022,(R Z5710 u36 36),Z1022,Z1022⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z6761 u10 10) u74 74),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2863,(R Z7459 u80 80),Z2863,Z2863⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4795 u8 8) u72 72) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1228,Z6010,Z1228,Z1228⟩,⟨(R u37 Z2278 37),Z6953,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R (R Z3155 u109 109) u117 117),Z7788,(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),Z4972,(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨(R u91 Z1428 91),Z6257,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2463,(R (R (R Z7201 u10 10) u74 74) u80 80),Z2463,Z2463⟩,Z3294⟩,⟨⟨Z906,Z5190,Z906,Z906⟩,⟨(R u27 Z1559 27),Z6616,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2668 u36 36),Z7312,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3570⟩,⟨⟨Z1040,(R Z5754 u36 36),Z1040,Z1040⟩,⟨(R u102 (R u101 Z1933 101) 102),(R Z6792 u80 80),(R u102 (R u101 Z1933 101) 102),(R u102 (R u101 Z1933 101) 102)⟩,⟨Z2884,(R Z7486 u80 80),Z2884,Z2884⟩,Z3821⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R (R Z4828 u8 8) u36 36) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6067,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2353 u38 38),Z6991,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3200,Z7815,Z3200,Z3200⟩⟩,⟨⟨Z673,Z5028,Z673,Z673⟩,⟨(R Z1499 u85 85),(R Z6328 u80 80),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u34 Z2544 34),(R (R Z7234 u10 10) u74 74),(R u34 Z2544 34),(R u34 Z2544 34)⟩,Z3339⟩,⟨⟨Z933,Z5409,Z933,Z933⟩,⟨Z1606,Z6681,Z1606,Z1606⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7384,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3635⟩,⟨⟨(R u21 Z1104 21),(R (R Z5784 u36 36) u120 120),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6859,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2944 121),Z7540,(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z3866⟩⟩,⟨⟨⟨(R u71 Z343 71),(R (R (R Z4859 u8 8) u36 36) u72 72),(R u71 Z343 71),(R u71 Z343 71)⟩,⟨(R u27 Z1377 27),Z6100,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2403,Z7024,Z2403,Z2403⟩,⟨Z3251,Z7852,Z3251,Z3251⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R Z5092 u36 36),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1515,Z6382,Z1515,Z1515⟩,⟨Z2582,(R (R Z7262 u10 10) u74 74),Z2582,Z2582⟩,Z3443⟩,⟨⟨Z989,Z5485,Z989,Z989⟩,⟨(R Z1655 u80 80),Z6725,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u102 Z2799 102),(R Z7426 u80 80),(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3690⟩,⟨⟨Z1138,(R Z5834 u120 120),Z1138,Z1138⟩,⟨(R u44 (R u34 Z2128 34) 44),(R (R Z6905 u10 10) u74 74),(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,⟨(R u121 Z2979 121),Z7654,(R u121 Z2979 121),(R u121 Z2979 121)⟩,(R (R Z4742 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4748 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1145 u85 85),Z5851,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R Z6912 u10 10) u74 74),(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨Z2999,Z7673,Z2999,Z2999⟩⟩,⟨⟨(R u1 Z417 1),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1382 91),(R (R Z6185 u10 10) u74 74),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2415,Z7029,Z2415,Z2415⟩,Z3260⟩,⟨⟨Z728,Z5115,Z728,Z728⟩,⟨Z1520,Z6393,Z1520,Z1520⟩,⟨(R Z2592 u98 98),(R (R Z7268 u10 10) u74 74),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3472⟩,⟨⟨Z1003,Z5587,Z1003,Z1003⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),Z6730,(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38)⟩,⟨Z2829,(R Z7433 u80 80),Z2829,Z2829⟩,Z3697⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R (R Z4767 u8 8) u72 72),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1206,Z5950,Z1206,Z1206⟩,⟨(R u44 Z2229 44),(R Z6935 u80 80),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R Z3101 u108 108),Z7771,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4891 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1400 27),(R (R Z6221 u10 10) u74 74),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2444,(R (R Z7186 u10 10) u74 74),Z2444,Z2444⟩,Z3277⟩,⟨⟨(R Z802 u8 8),(R Z5150 u36 36),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1543,Z6590,Z1543,Z1543⟩,⟨Z2647,(R (R Z7290 u10 10) u74 74),Z2647,Z2647⟩,Z3536⟩,⟨⟨Z1029,(R Z5728 u120 120),Z1029,Z1029⟩,⟨Z1863,Z6771,Z1863,Z1863⟩,⟨Z2868,(R Z7465 u80 80),Z2868,Z2868⟩,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1249 u120 120),(R (R Z6033 u10 10) u74 74),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u37 Z2290 37),Z6974,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3174,Z7794,Z3174,Z3174⟩⟩,⟨⟨(R Z642 u5 5),(R Z5013 u36 36),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u21 Z1455 21),Z6285,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z7209 u10 10) u74 74),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3309⟩,⟨⟨Z918,Z5382,Z918,Z918⟩,⟨(R u27 Z1572 27),Z6654,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2681,Z7339,Z2681,Z2681⟩,Z3589⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R Z5765 u36 36),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u102 (R u101 Z1941 101) 102),Z6823,(R u102 (R u101 Z1941 101) 102),(R u102 (R u101 Z1941 101) 102)⟩,⟨(R u121 Z2931 121),Z7506,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3830⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4843 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1330 u10 10),Z6078,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u102 Z2370 102),Z7006,(R u102 Z2370 102),(R u102 Z2370 102)⟩,⟨Z3207,Z7835,Z3207,Z3207⟩⟩,⟨⟨Z681,(R Z5038 u120 120),Z681,Z681⟩,⟨Z1504,(R Z6339 u80 80),Z1504,Z1504⟩,⟨(R u34 Z2555 34),(R (R Z7240 u10 10) u74 74),(R u34 Z2555 34),(R u34 Z2555 34)⟩,Z3355⟩,⟨⟨(R u27 Z954 27),(R Z5439 u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1626,Z6697,Z1626,Z1626⟩,⟨Z2753,(R Z7400 u80 80),Z2753,Z2753⟩,Z3644⟩,⟨⟨Z1110,Z5793,Z1110,Z1110⟩,⟨(R u102 Z2048 102),Z6871,(R u102 Z2048 102),(R u102 Z2048 102)⟩,⟨(R u57 Z2950 57),Z7553,(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R (R Z4755 u8 8) u72 72),(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u21 Z1150 21),(R Z5863 u120 120),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨Z2207,(R (R Z6916 u10 10) u74 74),Z2207,Z2207⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7677,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4873 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1387 91),(R (R Z6190 u10 10) u74 74),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2430 u103 103) u109 109),Z7033,(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,Z3265⟩,⟨⟨(R u71 Z765 71),(R Z5123 u120 120),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1527,Z6476,Z1527,Z1527⟩,⟨Z2616,(R (R Z7278 u10 10) u74 74),Z2616,Z2616⟩,Z3495⟩,⟨⟨Z1011,(R Z5615 u36 36),Z1011,Z1011⟩,⟨(R (R Z1786 u33 33) u36 36),(R (R Z6752 u10 10) u74 74),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R (R (R Z2853 u103 103) u117 117) u120 120),(R Z7441 u80 80),(R (R (R Z2853 u103 103) u117 117) u120 120),(R (R (R Z2853 u103 103) u117 117) u120 120)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4784 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1214,(R (R Z5962 u10 10) u74 74),Z1214,Z1214⟩,⟨(R u44 Z2236 44),(R Z6941 u80 80),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z3111 57),Z7775,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u44 Z572 44),(R (R Z4902 u8 8) u72 72),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u91 Z1421 91),(R (R Z6225 u10 10) u74 74),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2448 44),(R (R (R Z7193 u10 10) u74 74) u80 80),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3281⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5158,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1548,Z6595,Z1548,Z1548⟩,⟨Z2652,(R Z7299 u80 80),Z2652,Z2652⟩,Z3546⟩,⟨⟨Z1033,Z5737,Z1033,Z1033⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z6782 u80 80),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2873,(R Z7475 u80 80),Z2873,Z2873⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4809 u8 8) u72 72) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z6041 u80 80),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2335,Z6979,Z2335,Z2335⟩,⟨Z3186,Z7805,Z3186,Z3186⟩⟩,⟨⟨Z647,(R Z5018 u36 36),Z647,Z647⟩,⟨Z1470,(R Z6308 u80 80),Z1470,Z1470⟩,⟨(R u57 Z2490 57),(R (R Z7213 u10 10) u74 74),(R u57 Z2490 57),(R u57 Z2490 57)⟩,(R Z3315 u120 120)⟩,⟨⟨Z924,Z5394,Z924,Z924⟩,⟨(R u91 Z1586 91),Z6665,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2693,Z7364,Z2693,Z2693⟩,Z3602⟩,⟨⟨(R u21 Z1097 21),(R Z5773 u36 36),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u37 Z1961 37),Z6848,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2936 121),Z7531,(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3839⟩⟩,⟨⟨⟨Z247,(R (R Z4850 u8 8) u72 72),Z247,Z247⟩,⟨(R Z1354 u74 74),Z6087,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2382,Z7011,Z2382,Z2382⟩,⟨Z3211,Z7839,Z3211,Z3211⟩⟩,⟨⟨Z691,(R Z5053 u120 120),Z691,Z691⟩,⟨Z1508,Z6357,Z1508,Z1508⟩,⟨(R u34 Z2561 34),(R (R Z7245 u10 10) u74 74),(R u34 Z2561 34),(R u34 Z2561 34)⟩,Z3375⟩,⟨⟨(R u91 Z971 91),(R Z5460 u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1641,(R (R Z6714 u10 10) u74 74),Z1641,Z1641⟩,⟨Z2766,(R Z7406 u80 80),Z2766,Z2766⟩,Z3661⟩,⟨⟨Z1115,Z5804,Z1115,Z1115⟩,⟨(R u57 Z2076 57),Z6876,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2955 57),Z7557,(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R (R Z4733 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4759 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1181,Z5874,Z1181,Z1181⟩,⟨(R Z2217 u108 108),Z6923,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7701,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4877 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1391 91),(R (R Z6203 u10 10) u74 74),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2436 44),(R (R Z7174 u10 10) u74 74),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3269⟩,⟨⟨Z789,Z5131,Z789,Z789⟩,⟨Z1534,Z6525,Z1534,Z1534⟩,⟨Z2627,(R (R Z7282 u10 10) u74 74),Z2627,Z2627⟩,Z3512⟩,⟨⟨Z1018,Z5661,Z1018,Z1018⟩,⟨Z1799,(R (R Z6758 u10 10) u74 74),Z1799,Z1799⟩,⟨Z2860,(R Z7456 u80 80),Z2860,Z2860⟩,Z3747⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4790 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1224 u8 8),Z6005,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z6945 u80 80),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z3132 121),Z7785,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),Z4957,(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R u91 Z1425 91),(R (R Z6230 u10 10) u74 74),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u44 Z2453 44),(R (R (R Z7198 u10 10) u74 74) u80 80),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3288⟩,⟨⟨Z883,Z5177,Z883,Z883⟩,⟨Z1552,Z6605,Z1552,Z1552⟩,⟨Z2660,(R Z7305 u80 80),Z2660,Z2660⟩,Z3563⟩,⟨⟨Z1037,Z5750,Z1037,Z1037⟩,⟨(R u37 Z1880 37),(R Z6788 u80 80),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2877,(R Z7480 u80 80),Z2877,Z2877⟩,Z3816⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R (R Z4822 u8 8) u72 72) u120 120),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6060,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2348,Z6988,Z2348,Z2348⟩,⟨Z3197,Z7810,Z3197,Z3197⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z5023,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1489,(R Z6320 u80 80),Z1489,Z1489⟩,⟨(R u121 Z2529 121),(R (R Z7230 u10 10) u74 74),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3322⟩,⟨⟨Z930,(R Z5404 u120 120),Z930,Z930⟩,⟨(R u91 Z1596 91),Z6672,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2698 u120 120),Z7375,(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3620⟩,⟨⟨(R u21 Z1101 21),(R (R Z5779 u36 36) u120 120),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2011,Z6853,Z2011,Z2011⟩,⟨(R u121 Z2941 121),Z7536,(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3859⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z4856 u8 8) u72 72),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u27 Z1362 27),Z6095,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2392,Z7015,Z2392,Z2392⟩,⟨Z3239,Z7843,Z3239,Z3239⟩⟩,⟨⟨Z717,Z5089,Z717,Z717⟩,⟨Z1512,Z6372,Z1512,Z1512⟩,⟨Z2574,(R (R Z7259 u10 10) u74 74),Z2574,Z2574⟩,Z3408⟩,⟨⟨(R u91 Z980 91),(R Z5470 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1650,Z6720,Z1650,Z1650⟩,⟨(R Z2778 u38 38),(R Z7410 u80 80),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3668⟩,⟨⟨Z1135,Z5820,Z1135,Z1135⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R Z6901 u10 10) u74 74),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨(R u121 Z2976 121),Z7562,(R u121 Z2976 121),(R u121 Z2976 121)⟩,(R (R Z4739 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4763 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1193 71),Z5930,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z2222,Z6928,Z2222,Z2222⟩,⟨Z3089,Z7721,Z3089,Z3089⟩⟩,⟨⟨(R u91 Z550 91),(R (R (R Z4885 u8 8) u72 72) u120 120),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1395 27),(R (R Z6212 u10 10) u74 74),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 Z2440 44),(R (R Z7180 u10 10) u74 74),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3273⟩,⟨⟨(R Z798 u8 8),(R Z5144 u120 120),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1538,Z6578,Z1538,Z1538⟩,⟨Z2642,(R (R Z7286 u10 10) u74 74),Z2642,Z2642⟩,Z3521⟩,⟨⟨Z1025,Z5719,Z1025,Z1025⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z6762 u10 10) u74 74),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2864,(R Z7460 u80 80),Z2864,Z2864⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4796 u8 8) u72 72),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1229,Z6018,Z1229,Z1229⟩,⟨(R u37 Z2281 37),Z6955,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3158,Z7789,Z3158,Z3158⟩⟩,⟨⟨Z618,Z4984,Z618,Z618⟩,⟨(R u91 Z1429 91),Z6261,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2464,(R (R Z7203 u10 10) u74 74),Z2464,Z2464⟩,Z3297⟩,⟨⟨Z908,(R Z5375 u36 36),Z908,Z908⟩,⟨(R u27 Z1560 27),Z6620,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2670 u36 36),Z7314,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3572⟩,⟨⟨Z1041,(R (R Z5757 u36 36) u120 120),Z1041,Z1041⟩,⟨(R u102 (R u101 Z1934 101) 102),Z6798,(R u102 (R u101 Z1934 101) 102),(R u102 (R u101 Z1934 101) 102)⟩,⟨(R u57 Z2918 57),(R Z7487 u80 80),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3823⟩⟩,⟨⟨⟨Z183,(R (R (R Z4834 u8 8) u72 72) u120 120),Z183,Z183⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6068,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2354 u38 38),Z7001,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3202,Z7816,Z3202,Z3202⟩⟩,⟨⟨Z674,Z5029,Z674,Z674⟩,⟨Z1500,(R Z6332 u80 80),Z1500,Z1500⟩,⟨(R u34 Z2547 34),(R (R Z7235 u10 10) u74 74),(R u34 Z2547 34),(R u34 Z2547 34)⟩,Z3341⟩,⟨⟨Z934,(R Z5412 u120 120),Z934,Z934⟩,⟨Z1609,Z6682,Z1609,Z1609⟩,⟨(R u37 Z2712 37),Z7385,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3637⟩,⟨⟨(R u21 Z1105 21),(R (R Z5785 u36 36) u120 120),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z6860,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2945 121),Z7541,(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3868⟩⟩,⟨⟨⟨(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),(R (R (R Z4861 u8 8) u36 36) u72 72),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103)⟩,⟨(R u91 Z1378 91),(R (R Z6170 u10 10) u74 74),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2404,Z7025,Z2404,Z2404⟩,Z3252⟩,⟨⟨(R Z721 u80 80),Z5093,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1516,Z6385,Z1516,Z1516⟩,⟨Z2585,(R (R Z7263 u10 10) u74 74),Z2585,Z2585⟩,Z3446⟩,⟨⟨Z992,(R Z5490 u120 120),Z992,Z992⟩,⟨(R Z1656 u80 80),Z6726,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R Z2801 u117 117) u120 120),(R Z7428 u80 80),(R (R Z2801 u117 117) u120 120),(R (R Z2801 u117 117) u120 120)⟩,Z3691⟩,⟨⟨Z1139,(R Z5847 u120 120),Z1139,Z1139⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z6906 u10 10) u74 74),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2980 121),Z7655,(R u121 Z2980 121),(R u121 Z2980 121)⟩,(R (R Z4743 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4749 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1146 u85 85),(R Z5853 u120 120),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2170,(R (R Z6913 u10 10) u74 74),Z2170,Z2170⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7674,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z429 u10 10),(R (R Z4869 u8 8) u72 72),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u91 Z1383 91),(R (R Z6186 u10 10) u74 74),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2418,Z7030,Z2418,Z2418⟩,Z3262⟩,⟨⟨(R u71 Z761 71),Z5116,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1524,Z6398,Z1524,Z1524⟩,⟨(R Z2593 u98 98),(R (R Z7269 u10 10) u74 74),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3473⟩,⟨⟨Z1005,(R Z5588 u36 36),Z1005,Z1005⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R Z6748 u10 10) u74 74),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨Z2830,(R Z7435 u80 80),Z2830,Z2830⟩,Z3726⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R (R Z4776 u8 8) u72 72),(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1208,Z5953,Z1208,Z1208⟩,⟨(R u44 Z2230 44),(R Z6937 u80 80),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R Z3102 u108 108),Z7772,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z560,(R (R (R Z4898 u8 8) u72 72) u120 120),Z560,Z560⟩,⟨(R u27 Z1402 27),(R (R Z6222 u10 10) u74 74),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2445,(R (R (R Z7188 u10 10) u74 74) u80 80),Z2445,Z2445⟩,Z3278⟩,⟨⟨(R Z803 u8 8),(R Z5151 u36 36),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1545,Z6592,Z1545,Z1545⟩,⟨Z2648,(R (R Z7291 u10 10) u74 74),Z2648,Z2648⟩,Z3539⟩,⟨⟨Z1030,(R Z5734 u120 120),Z1030,Z1030⟩,⟨(R (R Z1865 u98 98) u108 108),Z6773,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2869,(R Z7466 u80 80),Z2869,Z2869⟩,Z3786⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4804 u8 8) u72 72),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z6034 u10 10) u74 74),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u37 Z2291 37),Z6976,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3178,Z7795,Z3178,Z3178⟩⟩,⟨⟨(R Z643 u5 5),(R Z5014 u36 36),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u21 Z1456 21),(R Z6293 u80 80),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R Z2485 u80 80),(R (R Z7210 u10 10) u74 74),(R Z2485 u80 80),(R Z2485 u80 80)⟩,(R Z3311 u120 120)⟩,⟨⟨Z920,Z5383,Z920,Z920⟩,⟨(R u91 Z1580 91),Z6658,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2687,Z7349,Z2687,Z2687⟩,Z3591⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R Z5766 u36 36),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u102 (R Z1957 u98 98) 102),Z6830,(R u102 (R Z1957 u98 98) 102),(R u102 (R Z1957 u98 98) 102)⟩,⟨(R u121 Z2932 121),Z7507,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3832⟩⟩,⟨⟨⟨Z191,(R (R (R Z4845 u8 8) u72 72) u120 120),Z191,Z191⟩,⟨(R Z1331 u10 10),Z6084,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2371,Z7007,Z2371,Z2371⟩,⟨Z3208,Z7836,Z3208,Z3208⟩⟩,⟨⟨Z685,Z5039,Z685,Z685⟩,⟨Z1505,(R Z6340 u80 80),Z1505,Z1505⟩,⟨(R u34 Z2557 34),(R (R Z7242 u10 10) u74 74),(R u34 Z2557 34),(R u34 Z2557 34)⟩,Z3359⟩,⟨⟨(R u91 Z964 91),Z5441,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1628,Z6698,Z1628,Z1628⟩,⟨Z2754,(R Z7402 u80 80),Z2754,Z2754⟩,Z3645⟩,⟨⟨Z1111,(R Z5798 u120 120),Z1111,Z1111⟩,⟨(R (R (R Z2062 u72 72) u103 103) u120 120),Z6872,(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R (R Z2062 u72 72) u103 103) u120 120)⟩,⟨(R u57 Z2951 57),Z7554,(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4756 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1152 21),(R Z5869 u120 120),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2209,(R Z6917 u80 80),Z2209,Z2209⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7679,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z4874 u8 8) u72 72),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1388 91),(R (R Z6198 u10 10) u74 74),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2432 u103 103) u109 109),Z7034,(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,Z3266⟩,⟨⟨(R u71 Z768 71),Z5124,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1529,Z6497,Z1529,Z1529⟩,⟨Z2618,(R (R Z7279 u10 10) u74 74),Z2618,Z2618⟩,Z3496⟩,⟨⟨Z1013,Z5618,Z1013,Z1013⟩,⟨(R (R Z1787 u33 33) u36 36),(R (R Z6753 u10 10) u74 74),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R (R (R Z2855 u103 103) u117 117) u120 120),(R Z7442 u80 80),(R (R (R Z2855 u103 103) u117 117) u120 120),(R (R (R Z2855 u103 103) u117 117) u120 120)⟩,Z3743⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),(R (R Z4786 u8 8) u72 72),(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨Z1216,(R Z5969 u80 80),Z1216,Z1216⟩,⟨(R u44 Z2239 44),(R Z6942 u80 80),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z3112 57),Z7782,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z582,(R (R Z4903 u8 8) u72 72),Z582,Z582⟩,⟨(R u91 Z1422 91),(R (R Z6226 u10 10) u74 74),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2449,(R (R (R Z7194 u10 10) u74 74) u80 80),Z2449,Z2449⟩,Z3282⟩,⟨⟨(R u65 Z859 65),(R Z5174 u120 120),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1549,Z6596,Z1549,Z1549⟩,⟨Z2654,(R Z7301 u80 80),Z2654,Z2654⟩,Z3547⟩,⟨⟨Z1034,(R Z5747 u120 120),Z1034,Z1034⟩,⟨(R Z1869 u108 108),(R Z6784 u80 80),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2874,(R Z7476 u80 80),Z2874,Z2874⟩,Z3811⟩⟩,⟨⟨⟨Z141,(R (R Z4810 u8 8) u72 72),Z141,Z141⟩,⟨Z1254,(R Z6043 u80 80),Z1254,Z1254⟩,⟨Z2341,Z6980,Z2341,Z2341⟩,⟨Z3188,Z7806,Z3188,Z3188⟩⟩,⟨⟨Z650,(R Z5019 u36 36),Z650,Z650⟩,⟨Z1476,(R Z6314 u80 80),Z1476,Z1476⟩,⟨(R u57 Z2499 57),(R (R Z7214 u10 10) u74 74),(R u57 Z2499 57),(R u57 Z2499 57)⟩,(R Z3316 u120 120)⟩,⟨⟨Z925,(R Z5399 u120 120),Z925,Z925⟩,⟨(R u91 Z1590 91),Z6666,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2695 u120 120),Z7367,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3603⟩,⟨⟨(R u21 Z1098 21),(R Z5774 u36 36),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z1969 37),Z6850,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2938 121),Z7533,(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3840⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4852 u8 8) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1356 u74 74),Z6088,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2383,Z7012,Z2383,Z2383⟩,⟨Z3219,Z7840,Z3219,Z3219⟩⟩,⟨⟨Z705,Z5055,Z705,Z705⟩,⟨Z1509,Z6366,Z1509,Z1509⟩,⟨Z2563,(R (R Z7246 u10 10) u74 74),Z2563,Z2563⟩,Z3376⟩,⟨⟨(R u91 Z973 91),Z5462,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1643,Z6715,Z1643,Z1643⟩,⟨(R Z2774 u38 38),(R Z7407 u80 80),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3663⟩,⟨⟨Z1132,(R Z5812 u120 120),Z1132,Z1132⟩,⟨(R Z2086 u33 33),Z6877,(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨(R u57 Z2956 57),Z7558,(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R (R Z4735 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4760 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1182 71),(R Z5894 u80 80),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R Z2219 u108 108),Z6924,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z3052,Z7702,Z3052,Z3052⟩⟩,⟨⟨(R u91 Z544 91),(R (R (R Z4879 u8 8) u72 72) u120 120),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1392 91),(R (R Z6204 u10 10) u74 74),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2437,(R (R Z7176 u10 10) u74 74),Z2437,Z2437⟩,Z3270⟩,⟨⟨Z790,(R Z5134 u120 120),Z790,Z790⟩,⟨Z1535,Z6570,Z1535,Z1535⟩,⟨Z2630,(R (R Z7283 u10 10) u74 74),Z2630,Z2630⟩,Z3515⟩,⟨⟨Z1019,(R Z5670 u36 36),Z1019,Z1019⟩,⟨Z1801,(R (R Z6759 u10 10) u74 74),Z1801,Z1801⟩,⟨Z2861,(R Z7457 u80 80),Z2861,Z2861⟩,Z3749⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4792 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1225 u8 8),Z6006,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6947,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z3138 121),Z7786,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4958,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1426 91),(R Z6233 u80 80),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2454 44),(R (R (R Z7199 u10 10) u74 74) u80 80),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3291⟩,⟨⟨Z896,(R Z5187 u120 120),Z896,Z896⟩,⟨(R u27 Z1554 27),Z6606,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2662,Z7308,Z2662,Z2662⟩,Z3564⟩,⟨⟨Z1038,Z5751,Z1038,Z1038⟩,⟨(R u37 Z1885 37),(R Z6790 u80 80),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2878,(R Z7483 u80 80),Z2878,Z2878⟩,Z3817⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4826 u8 8) u72 72),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6065,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2350 u38 38),Z6989,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3198,Z7811,Z3198,Z3198⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R Z5025 u120 120),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R Z1494 u85 85),(R Z6325 u80 80),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R (R Z2537 u97 97) u117 117),(R (R Z7232 u10 10) u74 74),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3326⟩,⟨⟨Z931,Z5405,Z931,Z931⟩,⟨(R u91 Z1597 91),Z6674,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2699 u120 120),Z7376,(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3632⟩,⟨⟨(R u21 Z1102 21),(R Z5780 u36 36),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2019,Z6854,Z2019,Z2019⟩,⟨(R u121 Z2942 121),Z7537,(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3861⟩⟩,⟨⟨⟨(R u102 Z293 102),(R (R Z4857 u8 8) u72 72),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u27 Z1364 27),Z6096,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2394,Z7022,Z2394,Z2394⟩,⟨Z3245,Z7849,Z3245,Z3245⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z5090,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨Z1513,Z6377,Z1513,Z1513⟩,⟨Z2578,(R (R Z7260 u10 10) u74 74),Z2578,Z2578⟩,Z3425⟩,⟨⟨(R u91 Z982 91),Z5473,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1653 u80 80),Z6722,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u102 Z2796 102),(R Z7423 u80 80),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3670⟩,⟨⟨Z1136,Z5822,Z1136,Z1136⟩,⟨Z2117,(R (R (R Z6902 u10 10) u74 74) u80 80),Z2117,Z2117⟩,⟨(R u121 Z2977 121),Z7564,(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R (R Z4740 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R Z4764 u8 8) u72 72) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1194 71),Z5938,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u44 Z2224 44),Z6929,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z3096,Z7730,Z3096,Z3096⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4886 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1396 27),(R (R Z6214 u10 10) u74 74),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u44 Z2441 44),(R (R Z7182 u10 10) u74 74),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3274⟩,⟨⟨(R Z799 u8 8),Z5145,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1539,Z6579,Z1539,Z1539⟩,⟨Z2644,(R (R Z7287 u10 10) u74 74),Z2644,Z2644⟩,Z3522⟩,⟨⟨Z1026,(R Z5721 u120 120),Z1026,Z1026⟩,⟨Z1850,(R (R Z6763 u10 10) u74 74),Z1850,Z1850⟩,⟨Z2865,(R Z7462 u80 80),Z2865,Z2865⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4800 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1232,Z6021,Z1232,Z1232⟩,⟨(R u37 Z2284 37),Z6956,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3167,Z7790,Z3167,Z3167⟩⟩,⟨⟨Z622,(R Z5002 u36 36),Z622,Z622⟩,⟨(R u91 Z1430 91),Z6263,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2469,(R (R Z7204 u10 10) u74 74),Z2469,Z2469⟩,Z3302⟩,⟨⟨Z910,(R Z5376 u36 36),Z910,Z910⟩,⟨(R u27 Z1564 27),Z6621,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2672 u36 36),Z7316,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3574⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R Z5758 u36 36),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u102 (R u101 Z1935 101) 102),Z6800,(R u102 (R u101 Z1935 101) 102),(R u102 (R u101 Z1935 101) 102)⟩,⟨(R u57 Z2927 57),(R Z7488 u80 80),(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z3824⟩⟩,⟨⟨⟨Z187,(R (R Z4836 u8 8) u72 72),Z187,Z187⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6069,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2355 u38 38),Z7003,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3203,Z7817,Z3203,Z3203⟩⟩,⟨⟨Z675,(R Z5032 u120 120),Z675,Z675⟩,⟨Z1501,(R Z6336 u80 80),Z1501,Z1501⟩,⟨(R u34 Z2551 34),(R (R Z7236 u10 10) u74 74),(R u34 Z2551 34),(R u34 Z2551 34)⟩,Z3351⟩,⟨⟨Z935,(R Z5427 u120 120),Z935,Z935⟩,⟨Z1620,Z6684,Z1620,Z1620⟩,⟨(R u37 Z2714 37),Z7386,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3639⟩,⟨⟨Z1107,(R Z5786 u36 36),Z1107,Z1107⟩,⟨(R (R Z2035 u8 8) u38 38),Z6861,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u57 Z2947 57),Z7543,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3873⟩⟩,⟨⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),(R (R (R Z4862 u8 8) u36 36) u72 72),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103)⟩,⟨(R u91 Z1379 91),(R (R (R Z6173 u10 10) u74 74) u80 80),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2406,Z7026,Z2406,Z2406⟩,Z3257⟩,⟨⟨(R Z722 u74 74),Z5095,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1517,Z6386,Z1517,Z1517⟩,⟨(R Z2588 u98 98),(R (R Z7264 u10 10) u74 74),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3449⟩,⟨⟨Z995,Z5493,Z995,Z995⟩,⟨(R Z1657 u80 80),Z6727,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2806,(R Z7429 u80 80),Z2806,Z2806⟩,Z3692⟩,⟨⟨Z1140,(R Z5848 u120 120),Z1140,Z1140⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R Z6908 u10 10) u74 74),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2981 121),Z7656,(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R (R Z4744 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26936 ok26936)
