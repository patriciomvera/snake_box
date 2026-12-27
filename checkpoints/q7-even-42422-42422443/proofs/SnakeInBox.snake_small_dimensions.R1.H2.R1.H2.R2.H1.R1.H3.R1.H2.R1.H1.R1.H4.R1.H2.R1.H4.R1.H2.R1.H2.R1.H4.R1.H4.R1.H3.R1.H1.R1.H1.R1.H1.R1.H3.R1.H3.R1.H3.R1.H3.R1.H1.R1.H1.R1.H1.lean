import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s37717 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440961) (lf 140750776959046) (lf 57349)) (node (lf 89464347826474012186542088) (lf 900812294920142876) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1695823) (lf 98416625942554) (lf 1695823) (lf 1695823)) (node (lf 139104396091621) (lf 1044912086343712780) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1171595) (lf 3408249) (lf 1044956066809086012) (lf 1171595)) (node (lf 132503030849705) (lf 123158725460008) (lf 132503030849705) (lf 132503030849705)) (node (lf 8120868889) (lf 135802974240838) (lf 8120868889) (lf 8120868889)) (node (lf 9224480056518695862450) (lf 7231916388498450808846) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10671546503) (lf 1144021519011135528) (lf 9445777921807710224476) (lf 10671546503)) (node (lf 12416524441) (lf 1008911882130030650) (lf 12416524441) (lf 12416524441)) (node (lf 9371954918371161194654) (lf 1153006175592333320) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 114852675792889672658419772) (lf 122056126218266) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1297071879068287000) (lf 131955758227542) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 8657575993) (lf 135801497583624) (lf 8657575993) (lf 8657575993)) (node (lf 131407143297191) (lf 1044957166320730120) (lf 131407143297191) (lf 131407143297191)) (node (lf 3547567) (lf 8191147092427720228900) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597573) (lf 3178833) (lf 129757942218856) (lf 1597573)) (node (lf 26941055082509) (lf 9297969746852769595420) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714383) (lf 98417297195044) (lf 16040714383) (lf 16040714383)) (node (lf 13503584176538449985582) (lf 9445624755439914237964) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 11745222791) (lf 3211649) (lf 1153029265336959044) (lf 11745222791)) (node (lf 417827) (lf 1117024660258488360) (lf 417827) (lf 417827)) (node (lf 14967070931) (lf 135805658841168) (lf 14967070931) (lf 14967070931)) (node (lf 16980549845) (lf 8191237152325639897102) (lf 16980549845) (lf 16980549845))) (node (node (lf 85232590957989897410068490) (lf 1116999921649516590) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 68723839311931) (lf 131956429291584) (lf 68723839311931) (lf 68723839311931)) (node (lf 15772442787) (lf 13288128520) (lf 15772442787) (lf 15772442787)) (node (lf 70927023726687) (lf 1044919782925107226) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 88255274414894044227608610) (lf 1117019164512288870) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1630403) (lf 130849266098184) (lf 1630403) (lf 1630403)) (node (lf 136904835916005) (lf 8117206980551277395980) (lf 136904835916005) (lf 136904835916005)) (node (lf 3260687) (lf 8707755005684329529380) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483134469) (lf 3162463) (lf 891809488611885104) (lf 2483134469)) (node (lf 129753983254668) (lf 131954818383900) (lf 129753983254668) (lf 129753983254668)) (node (lf 6241820755) (lf 655411) (lf 6241820755) (lf 6241820755)) (node (lf 9372022478413690945710) (lf 9445777877827245113356) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14161207443) (lf 878304192388087836) (lf 1153030364848586822) (lf 14161207443)) (node (lf 1515699) (lf 963880282963492908) (lf 1515699) (lf 1515699)) (node (lf 123709890977949) (lf 76971182751752) (lf 123709890977949) (lf 123709890977949)) (node (lf 113643749955258445950943288) (lf 1071934784022380558) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 51131384569869) (lf 1144021520219095098) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570745373) (lf 1117018065336205412) (lf 68723570745373) (lf 68723570745373)) (node (lf 130307497681061) (lf 108856349261832) (lf 130307497681061) (lf 130307497681061)) (node (lf 2105473) (lf 8781541976481743814682) (lf 2105473) (lf 2105473))) (node (node (lf 8412526040113757855906) (lf 7895918115857467949080) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12027664488512300269574) (lf 1112497969007476748) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136904835670185) (lf 90169349013516) (lf 136904835670185) (lf 136904835670185)) (node (lf 3375401) (lf 107763951239216) (lf 3375401) (lf 3375401)))) (node (node (node (lf 4764852231) (lf 3178861) (lf 8707908134668730171440) (lf 4764852231)) (node (lf 855780697969049742) (lf 7084324435803647606824) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6376054807) (lf 1112497971423395888) (lf 6376054807) (lf 6376054807)) (node (lf 974965) (lf 738668409583337486) (lf 974965) (lf 974965))) (node (node (lf 954848893111255172) (lf 878307491057238046) (lf 1044956066809086032) (lf 954848893111255172)) (node (lf 4362543157) (lf 131956429144110) (lf 4362543157) (lf 4362543157)) (node (lf 69825364418591) (lf 1044913185854963720) (lf 69825364418591) (lf 69825364418591)) (node (lf 16980599019) (lf 6493992588950267789338) (lf 16980599019) (lf 16980599019))) (node (node (lf 52231030431759) (lf 15034024131) (lf 52231030431759) (lf 52231030431759)) (node (lf 12953575599) (lf 1144052858850623612) (lf 12953575599) (lf 12953575599)) (node (lf 9003074083391570215076) (lf 999907975236206600) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 141304224686305) (lf 8781713113267584204826) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 15503581351) (lf 1008923974476415000) (lf 15503581351) (lf 15503581351)) (node (lf 647235) (lf 738668412200583182) (lf 647235) (lf 647235)) (node (lf 16846282987) (lf 9395896332) (lf 16846282987) (lf 16846282987)) (node (lf 3522869) (lf 15972810812) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548869) (lf 3195205) (lf 15838576720) (lf 548869)) (node (lf 101716705222821) (lf 1080956280014962716) (lf 101716705222821) (lf 101716705222821)) (node (lf 5436465167) (lf 1112497969947000858) (lf 5436465167) (lf 5436465167)) (node (lf 1135039063399416036) (lf 882782498147827724) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1206988890263601156) (lf 3539321) (lf 1071984262045827132) (lf 1206988890263601156)) (node (lf 106114751766697) (lf 1117002670025932840) (lf 106114751766697) (lf 106114751766697)) (node (lf 1794139) (lf 1062958370958917683) (lf 1794139) (lf 1794139)) (node (lf 8121131061) (lf 8191147080333092323342) (lf 8121131061) (lf 8121131061))) (node (node (lf 1677910025) (lf 109964250415148) (lf 8781695136252470034526) (lf 1677910025)) (node (lf 1531963) (lf 131956429242426) (lf 1531963) (lf 1531963)) (node (lf 141302345490653) (lf 882795691481792520) (lf 141302345490653) (lf 141302345490653)) (node (lf 139105067180253) (lf 140747824168986) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 158333969596440) (lf 16107962379) (lf 158333969596440) (lf 158333969596440)) (node (lf 141300197695665) (lf 16576380936) (lf 141300197695665) (lf 141300197695665)) (node (lf 9076870068535266164902) (lf 1062977062656868360) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227913) (lf 990882084149493796) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597575) (lf 3293521) (lf 140753461313646) (lf 1597575)) (node (lf 59926672416781) (lf 900825489059872796) (lf 59926672416781) (lf 59926672416781)) (node (lf 22549241934) (lf 1112511164757819428) (lf 22549241934) (lf 22549241934)) (node (lf 132507192090799) (lf 1062926485121794060) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11879440525) (lf 13423370251) (lf 8781641078763290329156) (lf 11879440525)) (node (lf 1466531) (lf 900818893063749676) (lf 1466531) (lf 1466531)) (node (lf 16846119067) (lf 1112516666074136668) (lf 16846119067) (lf 16846119067)) (node (lf 16443416757) (lf 9445615749340171108366) (lf 16443416757) (lf 16443416757))) (node (node (lf 8043618171440365453450) (lf 123158390014004) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064438813) (lf 1117024661869101120) (lf 33539064438813) (lf 33539064438813)) (node (lf 59930430971973) (lf 15570108424) (lf 59930430971973) (lf 59930430971973)) (node (lf 115457101795695841518534718) (lf 882790194729222170) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 125905424130211) (lf 138554572242955) (lf 125905424130211) (lf 125905424130211)) (node (lf 1459221260487139394) (lf 806229005090111500) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 132506789404873) (lf 6051225687487578062860) (lf 132506789404873) (lf 132506789404873)) (node (lf 3162395) (lf 999889283538616356) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11074117765) (lf 3318163) (lf 8781541988576371720240) (lf 11074117765)) (node (lf 61026049777679) (lf 1008923974744850460) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327672045637) (lf 14765416540) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303419363561) (lf 7305604285601620901902) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14295441555) (lf 109964250284060) (lf 8781641079862801956934) (lf 14295441555)) (node (lf 2023609) (lf 131954818514988) (lf 2023609) (lf 2023609)) (node (lf 139103322218709) (lf 1062926485121237000) (lf 139103322218709) (lf 139103322218709)) (node (lf 1153058410315284712) (lf 8781641049076476379150) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14832345229) (lf 123158390112320) (lf 14832345229) (lf 14832345229)) (node (lf 1564735) (lf 1008923978502946900) (lf 1564735) (lf 1564735)) (node (lf 130307766132901) (lf 129749620326408) (lf 130307766132901) (lf 130307766132901)) (node (lf 70926889590849) (lf 1044919782925271066) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 8412526040113757855876) (lf 1008898685708599320) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127008023044231) (lf 990890333708189708) (lf 127008023044231) (lf 127008023044231)) (node (lf 9150634525732254580904) (lf 7305649320498383061004) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3359023) (lf 122057602613296) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355835527) (lf 3309933) (lf 990899676335603772) (lf 13355835527)) (node (lf 26941189365801) (lf 7084360464600666636328) (lf 26941189365801) (lf 26941189365801)) (node (lf 122609976631495) (lf 1112516663121346608) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007267) (lf 8707601871202370748430) (lf 2007267) (lf 2007267))) (node (node (lf 954862087519273092) (lf 1135014319085289502) (lf 1062971565098647632) (lf 954862087519273092)) (node (lf 4362543129) (lf 1008908583192444980) (lf 4362543129) (lf 4362543129)) (node (lf 12913288357382309134366) (lf 738675003700232200) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 17114816731) (lf 738675006653104154) (lf 17114816731) (lf 17114816731))) (node (node (lf 122608365592731) (lf 16107765955) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819325087) (lf 1135043461646352504) (lf 12819325087) (lf 12819325087)) (node (lf 61029942616135) (lf 1153030364848504840) (lf 61029942616135) (lf 61029942616135)) (node (lf 141303956119745) (lf 108862657576996) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 22542605918217) (lf 1117015863091724312) (lf 22542605918217) (lf 22542605918217)) (node (lf 876635) (lf 1112497969141694478) (lf 876635) (lf 876635)) (node (lf 68726792478765) (lf 129751768203276) (lf 68726792478765) (lf 68726792478765)) (node (lf 3473719) (lf 120959433146436) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 548871) (lf 3342661) (lf 127558113624156) (lf 548871)) (node (lf 828759099802173604) (lf 7084324429206577840156) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 7449862223) (lf 1112518860668239898) (lf 7449862223) (lf 7449862223)) (node (lf 1135039063399366828) (lf 8707745985290935238668) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 11610988677) (lf 3416479) (lf 8560181070686570725444) (lf 11610988677)) (node (lf 16174686381) (lf 1008923975550156840) (lf 16174686381) (lf 16174686381)) (node (lf 6241869851) (lf 1112519963132674118) (lf 6241869851) (lf 6241869851)) (node (lf 7852564565) (lf 891790796243042318) (lf 7852564565) (lf 7852564565))) (node (node (lf 12349284502) (lf 1116999921515298860) (lf 9445795942803289505896) (lf 12349284502)) (node (lf 94905178124558541550665754) (lf 963880284305670208) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17181712606) (lf 999889283538255880) (lf 17181712606) (lf 17181712606)) (node (lf 139104664527069) (lf 792718202181648410) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1017911383462019235) (lf 138553499082876) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 140750441922736) (lf 108863664209928) (lf 140750441922736) (lf 140750441922736)) (node (lf 57731273498665) (lf 1153051255569743880) (lf 57731273498665) (lf 57731273498665)) (node (lf 3195149) (lf 882795692287361060) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3227993) (lf 1071953475719888944) (lf 1335443)) (node (lf 59927477723149) (lf 8412580074508629049372) (lf 59927477723149) (lf 59927477723149)) (node (lf 6107603027) (lf 16577331248) (lf 6107603027) (lf 6107603027)) (node (lf 140203907735727) (lf 8560280119092047478796) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1441934) (lf 109964250251288) (lf 8707908145663846449220) (lf 1441934)) (node (lf 11363716799950966136882) (lf 900822191598682156) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 68725718556701) (lf 639588113840177160) (lf 68725718556701) (lf 68725718556701)) (node (lf 974951) (lf 8560181040999756775438) (lf 974951) (lf 974951))) (node (node (lf 4093878299) (lf 1116999922052169780) (lf 4093878299) (lf 4093878299)) (node (lf 35738221977629) (lf 123159665246294) (lf 35738221977629) (lf 35738221977629)) (node (lf 59930162274341) (lf 882802288551657480) (lf 59930162274341) (lf 59930162274341)) (node (lf 141304358887615) (lf 8707745992987516633114) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 99517413531813) (lf 1135043458626453624) (lf 99517413531813) (lf 99517413531813)) (node (lf 125908377215173) (lf 1112479277309526028) (lf 125908377215173) (lf 125908377215173)) (node (lf 136905372803301) (lf 7305604284502109274124) (lf 136905372803301) (lf 136905372803301)) (node (lf 3211553) (lf 8191345250811324891172) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221798021) (lf 3457381) (lf 1062946276331094064) (lf 13221798021)) (node (lf 11142328850567594819598) (lf 1144037461124431900) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 134705007206597) (lf 15838576691) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507057856689) (lf 8707556835206096961550) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10537345157) (lf 123155771842588) (lf 8781650087062056714310) (lf 10537345157)) (node (lf 1564839) (lf 131956429127724) (lf 1564839) (lf 1564839)) (node (lf 1135030266232520916) (lf 738668406630367240) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1153058410315186360) (lf 8781650056275731136526) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 2080595983) (lf 131954483134528) (lf 2080595983) (lf 2080595983)) (node (lf 8523358271) (lf 9150621006130030886998) (lf 8523358271) (lf 8523358271)) (node (lf 134706081079493) (lf 990899676335603720) (lf 134706081079493) (lf 134706081079493)) (node (lf 141304359002361) (lf 8191345245313766752282) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 6912598055) (lf 9150395792063801491480) (lf 6912598055) (lf 6912598055)) (node (lf 8486466154191170060422) (lf 1044933529236733964) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449976939) (lf 8560027917512914272268) (lf 7449976939) (lf 7449976939)) (node (lf 3211569) (lf 140749300564016) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1188963496369373188) (lf 3482023) (lf 990900775847247932) (lf 1188963496369373188)) (node (lf 1369121227842879528) (lf 1008908582387138600) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1108007568553951430) (lf 108856349261875) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023651) (lf 107761669537806) (lf 2023651) (lf 2023651))) (node (node (lf 5838725143) (lf 878307491728326696) (lf 1071986461069115472) (lf 5838725143)) (node (lf 8120639513) (lf 1008911881727377460) (lf 8120639513) (lf 8120639513)) (node (lf 123710025097375) (lf 882790193923571720) (lf 123710025097375) (lf 123710025097375)) (node (lf 9372081034554964132026) (lf 8781388854094412939290) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 999886538786652302) (lf 139651400097918) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114325151) (lf 135799081369608) (lf 17114325151) (lf 17114325151)) (node (lf 108203214782563847118798886) (lf 129749620490248) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 9482770506747171569856) (lf 127554355527716) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 57727649128485) (lf 9298275989428408090648) (lf 57727649128485) (lf 57727649128485)) (node (lf 1925327) (lf 1062927585371848718) (lf 1925327) (lf 1925327)) (node (lf 1639378441399517228) (lf 7305703363693911605260) (lf 1639378441399517228) (lf 1639378441399517228)) (node (lf 3440955) (lf 130855037943876) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1106053) (lf 3260743) (lf 127558247841886) (lf 1106053)) (node (lf 1044936280432255142) (lf 6862999529118679597084) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 16040714439) (lf 98417297031204) (lf 16040714439) (lf 16040714439)) (node (lf 69826438324271) (lf 8191246158425383026700) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9961593097067773902854) (lf 3408255) (lf 990899676335702084) (lf 9961593097067773902854)) (node (lf 16174817457) (lf 1135030262674980904) (lf 16174817457) (lf 16174817457)) (node (lf 14967087323) (lf 129749620490291) (lf 14967087323) (lf 14967087323)) (node (lf 16712114405) (lf 1071934784022216718) (lf 16712114405) (lf 16712114405))) (node (node (lf 85231410240267290920763402) (lf 109964250431534) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 137451504287898) (lf 131954818678848) (lf 137451504287898) (lf 137451504287898)) (node (lf 15772459235) (lf 1153011673150554120) (lf 15772459235) (lf 15772459235)) (node (lf 1153060609606910172) (lf 8781442897289941483546) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 55528357437477) (lf 1117018065000661092) (lf 55528357437477) (lf 55528357437477)) (node (lf 565315) (lf 7986610184) (lf 565315) (lf 565315)) (node (lf 1621353597059760168) (lf 78074720927756) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3326221) (lf 8781532974780047196196) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1089541) (lf 3244381) (lf 8191237171017337569328) (lf 1089541)) (node (lf 130303739076749) (lf 9298023790048298139676) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134419) (lf 13154803780) (lf 14430134419) (lf 14430134419)) (node (lf 9372026984762366017710) (lf 8560289126291302236172) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10109185075051814371347) (lf 1116999920173121560) (lf 999907975236288582) (lf 10109185075051814371347)) (node (lf 16443187381) (lf 1008911881190506540) (lf 16443187381) (lf 16443187381)) (node (lf 12839492372788973043740) (lf 792710503452475400) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2023655) (lf 990869989521752078) (lf 2023655) (lf 2023655))) (node (node (lf 51131384569883) (lf 123158390063162) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311901) (lf 138553499123836) (lf 68723839311901) (lf 68723839311901)) (node (lf 130307766132963) (lf 999895880608120840) (lf 130307766132963) (lf 130307766132963)) (node (lf 9445881521099734106302) (lf 8117459189826991996954) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 99517413499013) (lf 900805697581842456) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026937276495052932) (lf 882782497342382092) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136904835899561) (lf 8559982881516640485388) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326241) (lf 8781650068370359042084) (lf 3326241) (lf 3326241)))) (node (node (node (lf 2617319431) (lf 3457383) (lf 8707854091473201627184) (lf 2617319431)) (node (lf 131404458762415) (lf 1135039057962696732) (lf 131404458762415) (lf 131404458762415)) (node (lf 1098999269653364932) (lf 882803945067020336) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1085498367919587504) (lf 6493992582353198022670) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14295441541) (lf 1116999920441557020) (lf 8781713137456840015942) (lf 14295441541)) (node (lf 2023591) (lf 1080990365949673516) (lf 2023591) (lf 2023591)) (node (lf 1135030266232471708) (lf 882783596853706760) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8389615707) (lf 8781713106670514438158) (lf 8389615707) (lf 8389615707))) (node (node (lf 6375596055) (lf 116561655914580) (lf 6375596055) (lf 6375596055)) (node (lf 4228243487) (lf 138554573062268) (lf 4228243487) (lf 4228243487)) (node (lf 9003074085041039229124) (lf 1071964470836232200) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 141304358904033) (lf 8707863086577828479002) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 15503532199) (lf 131954818351128) (lf 15503532199) (lf 15503532199)) (node (lf 13490503876) (lf 1153019920293822476) (lf 13490503876) (lf 13490503876)) (node (lf 16040960235) (lf 96766418878476) (lf 16040960235) (lf 16040960235)) (node (lf 3375413) (lf 14764703804) (lf 3375413) (lf 3375413)))) (node (node (node (lf 106507) (lf 3473779) (lf 1071965570347876412) (lf 106507)) (node (lf 11879702701) (lf 1080969474959999016) (lf 11879702701) (lf 11879702701)) (node (lf 9076798001593970114710) (lf 990899682174271556) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056371) (lf 122055320911886) (lf 2056371) (lf 2056371))) (node (node (lf 10268893319) (lf 1035935127954047016) (lf 8707863122861712195676) (lf 10268893319)) (node (lf 16711622837) (lf 131956429193268) (lf 16711622837) (lf 16711622837)) (node (lf 140202699612319) (lf 999883785980035080) (lf 140202699612319) (lf 140202699612319)) (node (lf 70926889492541) (lf 107762474844186) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 2080612377) (lf 1117009268907638868) (lf 2080612377) (lf 2080612377)) (node (lf 4362575929) (lf 135800021008392) (lf 4362575929) (lf 4362575929)) (node (lf 131407277777095) (lf 1044956066809085960) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195139) (lf 7231916400593078714404) (lf 3195139) (lf 3195139))) (node (node (lf 57727649128457) (lf 7822131141761518780444) (lf 57727649128457) (lf 57727649128457)) (node (lf 1925339) (lf 738675004706947098) (lf 1925339) (lf 1925339)) (node (lf 132507057873069) (lf 882782497342455820) (lf 132507057873069) (lf 132507057873069)) (node (lf 3277117) (lf 122059079008326) (lf 3277117) (lf 3277117)))))) (node (node (node (node (node (lf 90117) (lf 3522881) (lf 14764703824) (lf 90117)) (node (lf 97318121824421) (lf 1008898685977034780) (lf 97318121824421) (lf 97318121824421)) (node (lf 5436465223) (lf 135800021286938) (lf 5436465223) (lf 5436465223)) (node (lf 132507057823917) (lf 1062926485121630220) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1269899) (lf 3424633) (lf 1062970465587003452) (lf 1269899)) (node (lf 12953460911) (lf 1026930677478359080) (lf 12953460911) (lf 12953460911)) (node (lf 189121772027928) (lf 1112510067527876678) (lf 189121772027928) (lf 189121772027928)) (node (lf 2007157) (lf 7305703364793423233038) (lf 2007157) (lf 2007157))) (node (node (lf 14429708439) (lf 878300894926897196) (lf 8781713149551467921500) (lf 14429708439)) (node (lf 16711622825) (lf 1080969476167958586) (lf 16711622825) (lf 16711622825)) (node (lf 9371954918371161129118) (lf 11006148616) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 114852675792889672658288700) (lf 127553684439066) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 158331687895064) (lf 1117010368419266646) (lf 158331687895064) (lf 158331687895064)) (node (lf 8657575985) (lf 4026949640) (lf 8657575985) (lf 8657575985)) (node (lf 9076870068535266394310) (lf 1062971565098647560) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3383707) (lf 8707655926492527198244) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1138823) (lf 3211601) (lf 130857453863016) (lf 1138823)) (node (lf 59926672416805) (lf 7084387479601361141788) (lf 59926672416805) (lf 59926672416805)) (node (lf 22549241934) (lf 135800692539428) (lf 22549241934) (lf 22549241934)) (node (lf 13503584176538181550126) (lf 990868890010124300) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 11745353871) (lf 3277185) (lf 8191345268403510935620) (lf 11745353871)) (node (lf 417811) (lf 1135039058768003112) (lf 417811) (lf 417811)) (node (lf 16846151899) (lf 140749501890640) (lf 16846151899) (lf 16846151899)) (node (lf 16980549813) (lf 8560172033800502018062) (lf 16980549813) (lf 16980549813))) (node (node (lf 102815008792731) (lf 1135014320159031342) (lf 102815008792731) (lf 102815008792731)) (node (lf 33539064504365) (lf 1117015865776078912) (lf 33539064504365) (lf 33539064504365)) (node (lf 8634112179769926238370) (lf 655368) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 115457138711704186634747966) (lf 1062934181703024666) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 88255274378863047984037892) (lf 1135033563021803622) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728707) (lf 130849870561288) (lf 1728707) (lf 1728707)) (node (lf 128108608659657) (lf 8559928838321111941132) (lf 128108608659657) (lf 128108608659657)) (node (lf 3326223) (lf 8781541981979301953572) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630618117) (lf 3211615) (lf 8117459201921619902512) (lf 4630618117)) (node (lf 1062946280693858444) (lf 1117002669220626460) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5704933445) (lf 1466448) (lf 5704933445) (lf 5704933445)) (node (lf 132507192107241) (lf 8781713105571002810380) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161240211) (lf 864776899690758172) (lf 8191345269503022563398) (lf 14161240211)) (node (lf 1564857) (lf 123158725492780) (lf 1564857) (lf 1564857)) (node (lf 139103053766869) (lf 990868890009567240) (lf 139103053766869) (lf 139103053766869)) (node (lf 141303956283577) (lf 8191345238716696985614) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10537361549) (lf 109964250579008) (lf 10537361549) (lf 10537361549)) (node (lf 95509714830349899919687724) (lf 131956832010342) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 125909316706469) (lf 120952453562376) (lf 125909316706469) (lf 125909316706469)) (node (lf 70927023841401) (lf 9445624763136495632410) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 8412490009117514285188) (lf 1080950782188306456) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12027736546106338197510) (lf 76971183071244) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9150666052579048063176) (lf 6493992581253686394892) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3408169) (lf 108863462883376) (lf 3408169) (lf 3408169)))) (node (node (node (lf 4764917767) (lf 3195245) (lf 8781695110963702595632) (lf 4764917767)) (node (lf 1071961176731410598) (lf 900814494748737576) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5839052823) (lf 135801497845808) (lf 5839052823) (lf 5839052823)) (node (lf 111830139851395718072385586) (lf 8117306060842591354894) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 954862087519273106) (lf 109964250300446) (lf 1062970465587003472) (lf 954862087519273106)) (node (lf 3825639465) (lf 1117015864568119342) (lf 3825639465) (lf 3825639465)) (node (lf 12913288357382577635406) (lf 1062927584632881160) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 16980599003) (lf 738675005310926874) (lf 16980599003) (lf 16980599003))) (node (node (lf 87421577519247) (lf 125357748936804) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575583) (lf 1080990369707769956) (lf 12953575583) (lf 12953575583)) (node (lf 9003074085041038983332) (lf 1044943972181000200) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 141304224686273) (lf 96768029491236) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 15503515783) (lf 9298122867041077215256) (lf 15503515783) (lf 15503515783)) (node (lf 745551) (lf 12013649934) (lf 745551) (lf 745551)) (node (lf 1126030764565946594) (lf 120955675049996) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3359031) (lf 17180917820) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 90119) (lf 3227973) (lf 15972810832) (lf 90119)) (node (lf 128104984289445) (lf 9150341751067296202780) (lf 128104984289445) (lf 128104984289445)) (node (lf 6375989319) (lf 135800021450778) (lf 6375989319) (lf 6375989319)) (node (lf 1080994218402152620) (lf 8117450174931155845132) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1206988891270258698) (lf 3187075) (lf 891820483728162884) (lf 1206988891270258698)) (node (lf 11879686313) (lf 1135017068535447592) (lf 11879686313) (lf 11879686313)) (node (lf 6376104027) (lf 1062958371697426502) (lf 6376104027) (lf 6376104027)) (node (lf 8389566565) (lf 8560081961807954444302) (lf 8389566565) (lf 8389566565))) (node (node (lf 1677910025) (lf 123156845395979) (lf 9445777922907221852254) (lf 1677910025)) (node (lf 34638710399003) (lf 1135030263882940474) (lf 34638710399003) (lf 34638710399003)) (node (lf 140752589668572) (lf 891802890870751240) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304224719085) (lf 792718200839471130) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 11208532131) (lf 16107962435) (lf 11208532131) (lf 11208532131)) (node (lf 106115624272048) (lf 107756703342600) (lf 106115624272048) (lf 106115624272048)) (node (lf 9076870067985174806694) (lf 1071984262045827080) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260681) (lf 1062939679261163556) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1204363) (lf 3342673) (lf 882802288551755824) (lf 1204363)) (node (lf 33538124849165) (lf 7822284264148849655836) (lf 33538124849165) (lf 33538124849165)) (node (lf 22549241934) (lf 1062939679999754276) (lf 22549241934) (lf 22549241934)) (node (lf 140203907735783) (lf 1071933684510752780) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1163404) (lf 878287699444989976) (lf 8560289157077627813956) (lf 1163404)) (node (lf 1466515) (lf 1008905284120641580) (lf 1466515) (lf 1466515)) (node (lf 9224371956933029675162) (lf 1112518865097424988) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9298276040562678857908) (lf 891790796914212878) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8043618172539877081226) (lf 1026927929504596020) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723570860077) (lf 1135039060378615872) (lf 68723570860077) (lf 68723570860077)) (node (lf 59930430971941) (lf 15838576648) (lf 59930430971941) (lf 59930430971941)) (node (lf 141304358985967) (lf 8117450182627737239578) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 99517413499043) (lf 138554572243011) (lf 99517413499043) (lf 99517413499043)) (node (lf 1459212463387459588) (lf 1112473779751305228) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 132506789404841) (lf 84671790792716) (lf 132506789404841) (lf 132506789404841)) (node (lf 3195163) (lf 1062939679261327396) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221601413) (lf 3342687) (lf 990888681219424304) (lf 13221601413)) (node (lf 11142112670088899641358) (lf 1035951070067343388) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 121510330785989) (lf 16577691740) (lf 121510330785989) (lf 121510330785989)) (node (lf 132507192074417) (lf 693632413309550606) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12147990675) (lf 954870333855924252) (lf 9445723866517553774662) (lf 12147990675)) (node (lf 1564851) (lf 1117002670294368300) (lf 1564851) (lf 1564851)) (node (lf 123709890928797) (lf 1071933684510195720) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445854497302812360888) (lf 9445723835731228196878) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 120956816408716) (lf 1026927930309902400) (lf 120956816408716) (lf 120956816408716)) (node (lf 4362592315) (lf 1117015867118256212) (lf 4362592315) (lf 4362592315)) (node (lf 134705812644037) (lf 130849266171912) (lf 134705812644037) (lf 134705812644037)) (node (lf 1729453183866994808) (lf 1062934181703188506) (lf 1729453183866994808) (lf 1729453183866994808))) (node (node (lf 1368103) (lf 1008900884731887640) (lf 1368103) (lf 1368103)) (node (lf 8486466157489772093634) (lf 990868891822161932) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9150666052579047833768) (lf 738667310071709708) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3408175) (lf 127555160834096) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13355901063) (lf 3342701) (lf 1044942872669356092) (lf 13355901063)) (node (lf 35737416622125) (lf 1080962877890134056) (lf 35737416622125) (lf 35737416622125)) (node (lf 122609976631447) (lf 1112519961656279088) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007251) (lf 8781388847497343172622) (lf 2007251) (lf 2007251))) (node (node (lf 1237015) (lf 878296496611885096) (lf 1071978764487606352) (lf 1237015)) (node (lf 8120705081) (lf 1080966177230372916) (lf 8120705081) (lf 8120705081)) (node (lf 123710025195735) (lf 10334978056) (lf 123710025195735) (lf 123710025195735)) (node (lf 17114816699) (lf 8117306067439661121562) (lf 17114816699) (lf 17114816699))) (node (node (lf 122606218043535) (lf 136352864755832) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325179) (lf 1144050660901109880) (lf 17114325179) (lf 17114325179)) (node (lf 57731273252903) (lf 120952453726216) (lf 57731273252903) (lf 57731273252903)) (node (lf 141303419248833) (lf 11006509092) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 26940786663433) (lf 1135030261601239064) (lf 26940786663433) (lf 26940786663433)) (node (lf 12175328519692063621130) (lf 135799216144398) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 68726792429613) (lf 130851279847436) (lf 68726792429613) (lf 68726792429613)) (node (lf 3522871) (lf 122058944790596) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 286739) (lf 3162439) (lf 129757136912476) (lf 286739)) (node (lf 8560118009301034123428) (lf 900814493943431196) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6375989263) (lf 12013830180) (lf 6375989263) (lf 6375989263)) (node (lf 1957999) (lf 9445615748240659480588) (lf 1957999) (lf 1957999))) (node (node (lf 11611119757) (lf 3539325) (lf 8707755023276515573828) (lf 11611119757)) (node (lf 12953460905) (lf 1080981569588084776) (lf 12953460905) (lf 12953460905)) (node (lf 8255168603) (lf 1153030368271532102) (lf 8255168603) (lf 8255168603)) (node (lf 7852564533) (lf 990869989521588238) (lf 7852564533) (lf 7852564533))) (node (node (lf 1269787) (lf 1135014320024813612) (lf 9445804950002544263272) (lf 1269787)) (node (lf 104466155454618) (lf 123158725656640) (lf 104466155454618) (lf 104466155454618)) (node (lf 17181712604) (lf 1044925280483049480) (lf 17181712604) (lf 17181712604)) (node (lf 9445872513900345131228) (lf 8117360110635189665818) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1351717) (lf 139653010710654) (lf 1351717) (lf 1351717)) (node (lf 1153027620231119024) (lf 135802974158856) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 66527500754985) (lf 1153052355081388040) (lf 66527500754985) (lf 66527500754985)) (node (lf 3244301) (lf 8117450188125295378468) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3277145) (lf 7305793455477668479024) (lf 1597587)) (node (lf 97318390243469) (lf 8486367050803601473564) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430150867) (lf 1466428) (lf 14430150867) (lf 14430150867)) (node (lf 131407411994799) (lf 8707854071681992327180) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1441932) (lf 123158389784600) (lf 8781713136357328388164) (lf 1441932)) (node (lf 11363716797751741530148) (lf 1008908582655574060) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1567320846287716436) (lf 693631310173929480) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 974935) (lf 8707754993589701623822) (lf 974935) (lf 974935))) (node (node (lf 6241361947) (lf 1135014320561684532) (lf 6241361947) (lf 6241361947)) (node (lf 68723839311925) (lf 125359359590500) (lf 68723839311925) (lf 68723839311925)) (node (lf 107598678076773038304280644) (lf 891809487940616200) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 141304358756543) (lf 8781532969282489057306) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 125905692598437) (lf 1144050657881211000) (lf 125905692598437) (lf 125905692598437)) (node (lf 954873085387358340) (lf 9395658764) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 132506789388489) (lf 693631313797922828) (lf 132506789388489) (lf 132506789388489)) (node (lf 3244321) (lf 8707854084876131860516) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1105927) (lf 3539301) (lf 1071953475720052784) (lf 1105927)) (node (lf 97318524477583) (lf 8486529180390187106332) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832804037) (lf 15839158380) (lf 14832804037) (lf 14832804037)) (node (lf 141303419347121) (lf 8781343811501069385742) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12147990681) (lf 123158389817372) (lf 9445732873716808532038) (lf 12147990681)) (node (lf 1564823) (lf 1117015864433901612) (lf 1564823) (lf 1564823)) (node (lf 1008927827197329564) (lf 9529573384) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2056315) (lf 8707908115977032499214) (lf 2056315) (lf 2056315))) (node (node (lf 4228112411) (lf 1116999922857476160) (lf 4228112411) (lf 4228112411)) (node (lf 4228341807) (lf 131956697989220) (lf 4228341807) (lf 4228341807)) (node (lf 134706081079461) (lf 999906875724562440) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304359002353) (lf 8560280126788628873242) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 11342766243) (lf 1008911879848329240) (lf 11342766243) (lf 11342766243)) (node (lf 8486466157489704943750) (lf 1062947927746248716) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8255283307) (lf 8707601870102859120652) (lf 8255283307) (lf 8255283307)) (node (lf 3244337) (lf 13153894460) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1188972292462395396) (lf 3359091) (lf 999907975236206652) (lf 1188972292462395396)) (node (lf 1369129474381430828) (lf 1080966176425066536) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1108007568553951382) (lf 108859637678140) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023603) (lf 108861181181966) (lf 2023603) (lf 2023603))) (node (node (lf 84023517438318590189256710) (lf 109964250382376) (lf 1153051255569743952) (lf 84023517438318590189256710)) (node (lf 12953526453) (lf 1080969475765305396) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862815) (lf 891797393312530440) (lf 140202833862815) (lf 140202833862815)) (node (lf 2072701) (lf 9445471640749164757018) (lf 2072701) (lf 2072701))) (node (node (lf 999903581552459926) (lf 123159530987604) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9371810785588751483038) (lf 98415820259336) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 108203214755541699262988326) (lf 130849266335752) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 9482770506746634698944) (lf 129753378816036) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 31338833158153) (lf 6641539521041959993372) (lf 31338833158153) (lf 31338833158153)) (node (lf 1695883) (lf 1112518859862933518) (lf 1695883) (lf 1695883)) (node (lf 13429788191944845590572) (lf 792710505600253964) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3473723) (lf 140750642741316) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 129757271130206) (lf 1138821)) (node (lf 1044936280432255140) (lf 7084360458003596869660) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 13893165199) (lf 135800692375588) (lf 13893165199) (lf 13893165199)) (node (lf 69826438291503) (lf 8560181039900245147660) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9961593105863866925062) (lf 3441023) (lf 999906875724660804) (lf 9961593105863866925062)) (node (lf 8855301943827497320616) (lf 1144037461929738280) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14832853203) (lf 129754385449040) (lf 14832853203) (lf 14832853203)) (node (lf 16712114389) (lf 7305793436785970806798) (lf 16712114389) (lf 16712114389))) (node (node (lf 85232590831888008332066826) (lf 123158389964846) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738222026805) (lf 1117002671636545600) (lf 35738222026805) (lf 35738222026805)) (node (lf 15369789603) (lf 11811553288) (lf 15369789603) (lf 15369789603)) (node (lf 1139548161054703836) (lf 882790193923850266) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 55528894308389) (lf 1135032463510175844) (lf 55528894308389) (lf 55528894308389)) (node (lf 581699) (lf 120958292295688) (lf 581699) (lf 581699)) (node (lf 1621361843598311464) (lf 639588116927201292) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3162383) (lf 9445615761434799013924) (lf 3162383) (lf 3162383)))) (node (node (node (lf 872488965) (lf 3277149) (lf 8560172052492199690288) (lf 872488965)) (node (lf 96768634421388) (lf 9371810766343270563868) (lf 96768634421388) (lf 96768634421388)) (node (lf 14698569875) (lf 13154312260) (lf 14698569875) (lf 14698569875)) (node (lf 8855513644349823500462) (lf 8707863078881247084556) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1237139) (lf 878288799225069596) (lf 1044943972181082182) (lf 1237139)) (node (lf 16443154597) (lf 1080969475228434476) (lf 16443154597) (lf 16443154597)) (node (lf 1567320846287667228) (lf 76969840574472) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 2023639) (lf 999877188910710798) (lf 2023639) (lf 2023639))) (node (node (lf 4093878285) (lf 131954483085370) (lf 4093878285) (lf 4093878285)) (node (lf 33538661785629) (lf 139653010751614) (lf 33538661785629) (lf 33538661785629)) (node (lf 128108474425541) (lf 1044931877552914440) (lf 128108474425541) (lf 128108474425541)) (node (lf 9445881521099733975230) (lf 8191246166121964421146) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 125906229502117) (lf 1008892088638734360) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 882803942651101196) (lf 1630279) (lf 1630279)) (node (lf 136905372803273) (lf 8707556834106585333772) (lf 136905372803273) (lf 136905372803273)) (node (lf 3195173) (lf 9445732855025110859812) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764803079) (lf 3539303) (lf 8781641067768174051376) (lf 4764803079)) (node (lf 131403519221903) (lf 131956429013022) (lf 131403519221903) (lf 131403519221903)) (node (lf 1761367) (lf 1112496871911751728) (lf 1761367) (lf 1761367)) (node (lf 1153054011731837104) (lf 738668408241160206) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14295670937) (lf 1135014318951071772) (lf 9445795924111591833670) (lf 14295670937)) (node (lf 2023575) (lf 9150422825756193669166) (lf 2023575) (lf 2023575)) (node (lf 1826911) (lf 78070694395912) (lf 1826911) (lf 1826911)) (node (lf 8389615675) (lf 9445795893325266255886) (lf 8389615675) (lf 8389615675))) (node (node (lf 6375596047) (lf 117661167542358) (lf 6375596047) (lf 6375596047)) (node (lf 8523341871) (lf 139654084690046) (lf 8523341871) (lf 8523341871)) (node (lf 9003074085041039229092) (lf 1153029265336860680) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 141304358904001) (lf 8781650062872800903194) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 11745419427) (lf 1135017067461705752) (lf 11745419427) (lf 11745419427)) (node (lf 127556839325892) (lf 693632411363393550) (lf 127556839325892) (lf 127556839325892)) (node (lf 15906726115) (lf 9395732492) (lf 15906726115) (lf 15906726115)) (node (lf 3391797) (lf 14898937916) (lf 3391797) (lf 3391797)))) (node (node (node (lf 122891) (lf 3539315) (lf 1153030364848504892) (lf 122891)) (node (lf 132503030849709) (lf 9298023796645367906344) (lf 132503030849709) (lf 132503030849709)) (node (lf 8120885333) (lf 999906881429028932) (lf 8120885333) (lf 8120885333)) (node (lf 1859795) (lf 127552879132686) (lf 1859795) (lf 1859795))) (node (node (lf 14429659287) (lf 131954482937896) (lf 8781650099156684619868) (lf 14429659287)) (node (lf 12953526441) (lf 1135030263480287284) (lf 12953526441) (lf 12953526441)) (node (lf 140202699579551) (lf 1044919782924828680) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926889361469) (lf 108861986488346) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 4362330141) (lf 123159664312331) (lf 4362330141) (lf 4362330141)) (node (lf 4362575921) (lf 135800692178952) (lf 4362575921) (lf 4362575921)) (node (lf 131407277777063) (lf 1062970465587003400) (lf 131407277777063) (lf 131407277777063)) (node (lf 3252619) (lf 7305703376888051138596) (lf 3252619) (lf 3252619))) (node (node (lf 57728185999369) (lf 1008893188418813980) (lf 57728185999369) (lf 57728185999369)) (node (lf 1794187) (lf 806234503587856410) (lf 1794187) (lf 1794187)) (node (lf 139104127639781) (lf 891789696731414540) (lf 139104127639781) (lf 139104127639781)) (node (lf 3309885) (lf 127556637229126) (lf 3309885) (lf 3309885)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 14898937936) (lf 155653)) (node (lf 128104447402149) (lf 8412471988117571960860) (lf 128104447402149) (lf 128104447402149)) (node (lf 6376005711) (lf 882803943590625306) (lf 6376005711) (lf 6376005711)) (node (lf 139104396091565) (lf 1071933684510588940) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1155085) (lf 3449251) (lf 1062971565098647612) (lf 1155085)) (node (lf 132504104607919) (lf 1035937876733116456) (lf 132504104607919) (lf 132504104607919)) (node (lf 189124053745688) (lf 999907980940656710) (lf 189124053745688) (lf 189124053745688)) (node (lf 8389599349) (lf 792711605111881742) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429642887) (lf 878304193461829676) (lf 9445795936206219739228) (lf 14429642887)) (node (lf 16711622809) (lf 9298023806540972556346) (lf 16711622809) (lf 16711622809)) (node (lf 9371954918370892693662) (lf 792723697592205320) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 114852565098911132447113276) (lf 129752707727386) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 158333969612828) (lf 125359359549540) (lf 158333969612828) (lf 158333969612828)) (node (lf 96718788228421268288241712) (lf 12012978184) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9076870068535266394278) (lf 1071978764487606280) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178761) (lf 8781442902787499622436) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1204359) (lf 3244369) (lf 130857722298476) (lf 1204359)) (node (lf 33538393350157) (lf 1008908581581832220) (lf 33538393350157) (lf 33538393350157)) (node (lf 22549241934) (lf 1112510065246175268) (lf 22549241934) (lf 22549241934)) (node (lf 132507192090855) (lf 999876089399083020) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 13892837519) (lf 3309953) (lf 8560280149878373056580) (lf 13892837519)) (node (lf 1482931) (lf 6862999537914772619308) (lf 1482931) (lf 1482931)) (node (lf 14967070875) (lf 140754065293392) (lf 14967070875) (lf 14967070875)) (node (lf 16443547861) (lf 8707745986390446866446) (lf 16443547861) (lf 16443547861))) (node (node (lf 6862900449933387776138) (lf 878307492533633076) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 33539064504349) (lf 1135030264285593664) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876069) (lf 14764703752) (lf 1876069) (lf 1876069)) (node (lf 115457138711704186634616894) (lf 1071941381091983386) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 88255274414894044026257412) (lf 1144040762276560998) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1859779) (lf 140754065293320) (lf 1859779) (lf 1859779)) (node (lf 128108608659625) (lf 8707502790911056789516) (lf 128108608659625) (lf 128108608659625)) (node (lf 3391763) (lf 9445624768634053771300) (lf 3391763) (lf 3391763)))) (node (node (node (lf 4630814725) (lf 3244383) (lf 8191246178216592326704) (lf 4630814725)) (node (lf 1433647) (lf 1135017067730141212) (lf 1433647) (lf 1433647)) (node (lf 51132995625029) (lf 974928) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303419363565) (lf 6051225688587089690638) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10537345171) (lf 878307490923020316) (lf 8560280150977884684358) (lf 10537345171)) (node (lf 1515687) (lf 1026930677746794540) (lf 1515687) (lf 1515687)) (node (lf 121510733455517) (lf 999876089398525960) (lf 121510733455517) (lf 121510733455517)) (node (lf 136905641238713) (lf 8560280120191559106574) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14832345243) (lf 954870336271843392) (lf 14832345243) (lf 14832345243)) (node (lf 95509714830349899919622172) (lf 1117019164847833190) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 134706081112293) (lf 122052099407880) (lf 134706081112293) (lf 134706081112293)) (node (lf 70927023841345) (lf 990876586591518746) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 8412526037914533249156) (lf 9150296712871999160344) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023060679) (lf 76973800554508) (lf 127008023060679) (lf 127008023060679)) (node (lf 9150666052579048063144) (lf 738667308729532428) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3457321) (lf 11811815472) (lf 3457321) (lf 3457321)))) (node (node (node (lf 10134610055) (lf 3244397) (lf 8781713125362212110384) (lf 10134610055)) (node (lf 8781505959783715618958) (lf 1008900885805629480) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 52232641470535) (lf 1044931877552939056) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023669) (lf 8191093037137563779086) (lf 2023669) (lf 2023669))) (node (node (lf 954862087250788484) (lf 131954482855966) (lf 1071977664975962192) (lf 954862087250788484)) (node (lf 8120639541) (lf 1080989266572247086) (lf 8120639541) (lf 8120639541)) (node (lf 12913148743045081579550) (lf 1071934784021839880) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 16980598971) (lf 7231862351899992031258) (lf 16980598971) (lf 16980598971))) (node (node (lf 105014032031887) (lf 126457260564582) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114341567) (lf 1117024664285020260) (lf 17114341567) (lf 17114341567)) (node (lf 1892455) (lf 1062958370958917640) (lf 1892455) (lf 1892455)) (node (lf 141303956250849) (lf 11006345252) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 8486285992611741450374) (lf 1026943870544150552) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 876623) (lf 16577052686) (lf 876623) (lf 876623)) (node (lf 1941613) (lf 122055186694156) (lf 1941613) (lf 1941613)) (node (lf 3408183) (lf 108864805060676) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 155655) (lf 3260741) (lf 17180917840) (lf 155655)) (node (lf 128105521160357) (lf 6641602571436743295004) (lf 128105521160357) (lf 128105521160357)) (node (lf 7449731143) (lf 990890334647713818) (lf 7449731143) (lf 7449731143)) (node (lf 1135039063399415980) (lf 8191237151226128269324) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 9887652997285959254020) (lf 3219847) (lf 8117459212916736180292) (lf 9887652997285959254020)) (node (lf 132503030833321) (lf 1008922876038512680) (lf 132503030833321) (lf 132503030833321)) (node (lf 6241869907) (lf 1112518863621029958) (lf 6241869907) (lf 6241869907)) (node (lf 8389566549) (lf 8781442890692871716878) (lf 8389566549) (lf 8389566549))) (node (node (lf 3825410057) (lf 1035935128222482476) (lf 8781713150650979549278) (lf 3825410057)) (node (lf 67624059232283) (lf 1144037463137697850) (lf 67624059232283) (lf 67624059232283)) (node (lf 15101313244) (lf 90165322481672) (lf 15101313244) (lf 15101313244)) (node (lf 141304224719069) (lf 7231916395095520575514) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15235063971) (lf 16107962563) (lf 15235063971) (lf 15235063971)) (node (lf 1153027620231119024) (lf 107764152565768) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1908841) (lf 1153049056546455560) (lf 1908841) (lf 1908841)) (node (lf 3326217) (lf 1071946878650122276) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335435) (lf 3424599) (lf 891809487940714544) (lf 1335435)) (node (lf 59927477723173) (lf 7896071240443822080028) (lf 59927477723173) (lf 59927477723173)) (node (lf 2752593) (lf 1112518861339328548) (lf 2752593) (lf 2752593)) (node (lf 132507192058031) (lf 1152998479011381260) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11812323468) (lf 878296495538143256) (lf 8707863109667572662340) (lf 11812323468)) (node (lf 1482805) (lf 9297969755648862617644) (lf 1482805) (lf 1482805)) (node (lf 1810525) (lf 1112518865231642718) (lf 1810525) (lf 1810525)) (node (lf 991351) (lf 8117459183229922230286) (lf 991351) (lf 991351))) (node (node (lf 1286173) (lf 1035935128759353396) (lf 1286173) (lf 1286173)) (node (lf 68723570860061) (lf 1144046259633373248) (lf 68723570860061) (lf 68723570860061)) (node (lf 57731139018789) (lf 15972810760) (lf 57731139018789) (lf 57731139018789)) (node (lf 141304358985951) (lf 8191237158922709663770) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 125905692565667) (lf 138554572824700) (lf 125905692565667) (lf 125905692565667)) (node (lf 1459221259480481796) (lf 738667308125552652) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136904835915977) (lf 693631312455745548) (lf 136904835915977) (lf 136904835915977)) (node (lf 3277083) (lf 1071946878650286116) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1351813) (lf 3375461) (lf 999895880608383024) (lf 1351813)) (node (lf 11142328850567662002214) (lf 131956428996636) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14832804051) (lf 15570108467) (lf 14832804051) (lf 14832804051)) (node (lf 141303419363505) (lf 8117261024846317568014) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14295474323) (lf 963877533110681628) (lf 8560289158177139441734) (lf 14295474323)) (node (lf 1466535) (lf 1008922876306948140) (lf 1466535) (lf 1466535)) (node (lf 139103322218653) (lf 1152998479010824200) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153058410315284664) (lf 8560289127390813863950) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1302559) (lf 1035935129564659776) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 131956429471830) (lf 4362592303) (lf 4362592303)) (node (lf 134705812644005) (lf 891820483057057800) (lf 134705812644005) (lf 134705812644005)) (node (lf 1729453183866994752) (lf 1071941381092147226) (lf 1729453183866994752) (lf 1729453183866994752))) (node (node (lf 3154452519) (lf 1008901984243531800) (lf 3154452519) (lf 3154452519)) (node (lf 7896134315035445444742) (lf 999897532962947084) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9150666052578913616040) (lf 8117306059743079727116) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3440943) (lf 129754184122416) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13356032135) (lf 3285391) (lf 1062957271447273532) (lf 13356032135)) (node (lf 35737416622121) (lf 7084387486198430908456) (lf 35737416622121) (lf 35737416622121)) (node (lf 118211661586583) (lf 107756703416371) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007219) (lf 9445471634152094990350) (lf 2007219) (lf 2007219))) (node (node (lf 2080579607) (lf 878297596123529256) (lf 1062977062656868432) (lf 2080579607)) (node (lf 3825541145) (lf 9297996781644673400884) (lf 3825541145) (lf 3825541145)) (node (lf 140202833862871) (lf 792718200033984520) (lf 140202833862871) (lf 140202833862871)) (node (lf 16846250171) (lf 8191093043734633545754) (lf 16846250171) (lf 16846250171))) (node (node (lf 122608365592719) (lf 136352865214584) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819226783) (lf 1144052859924365436) (lf 12819226783) (lf 12819226783)) (node (lf 61029808365639) (lf 122052099571720) (lf 61029808365639) (lf 61029808365639)) (node (lf 9482770506747171700960) (lf 120957285662756) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 57727112241161) (lf 1144037460855996440) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695939) (lf 990890333842407438) (lf 1695939) (lf 1695939)) (node (lf 1639378441399517284) (lf 140746884644876) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3359035) (lf 127556503011396) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548883) (lf 3211591) (lf 130856648556636) (lf 548883)) (node (lf 1044931881915957412) (lf 9297933718055750565916) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 7449731087) (lf 16577232932) (lf 7449731087) (lf 7449731087)) (node (lf 69826438324327) (lf 891789697402585100) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 774704907278172292) (lf 3359103) (lf 8781541999571487998020) (lf 774704907278172292)) (node (lf 132504104607913) (lf 131956429094952) (lf 132504104607913) (lf 132504104607913)) (node (lf 6376087579) (lf 1153057307581481030) (lf 6376087579) (lf 6376087579)) (node (lf 7852433461) (lf 1044913185855340558) (lf 7852433461) (lf 7852433461))) (node (node (lf 32437673631771) (lf 1144021519279570988) (lf 32437673631771) (lf 32437673631771)) (node (lf 137451705688242) (lf 1026930679088971840) (lf 137451705688242) (lf 137451705688242)) (node (lf 6913040483) (lf 1062939679260966920) (lf 6913040483) (lf 6913040483)) (node (lf 1153060609606975724) (lf 8191147086930162090010) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 55528088969251) (lf 1035953271707844708) (lf 55528088969251) (lf 55528088969251)) (node (lf 140750441873584) (lf 5369126920) (lf 140750441873584) (lf 140750441873584)) (node (lf 66527500738601) (lf 5682236762817187397644) (lf 66527500738601) (lf 66527500738601)) (node (lf 3260685) (lf 8191237164420267802660) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597603) (lf 3178845) (lf 882802289357127728) (lf 1597603)) (node (lf 130304007577765) (lf 1080969474154692636) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698586323) (lf 2023484) (lf 14698586323) (lf 14698586323)) (node (lf 140203773452463) (lf 8781641047976964751372) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1204243) (lf 1035935126880305176) (lf 9445804930211334963268) (lf 1204243)) (node (lf 12416622757) (lf 9297996777246626889772) (lf 12416622757) (lf 12416622757)) (node (lf 1567303803656110108) (lf 738667307118723080) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 2040055) (lf 8781541969884674048014) (lf 2040055) (lf 2040055))) (node (node (lf 33537051025421) (lf 878307492936286266) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738221912093) (lf 16107962568) (lf 35738221912093) (lf 35738221912093)) (node (lf 107598678076773038304280612) (lf 96762392346632) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 140204578824415) (lf 9445615755937240875034) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 125906229469349) (lf 1144052856904466556) (lf 125906229469349) (lf 125906229469349)) (node (lf 1026930679425286276) (lf 12013633548) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789388457) (lf 8117261023746805940236) (lf 132506789388457) (lf 132506789388457)) (node (lf 3277089) (lf 8781641061171104284708) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1006706695) (lf 3359079) (lf 8191345257408394657840) (lf 1006706695)) (node (lf 131403519221927) (lf 9150611967044938924060) (lf 131403519221927) (lf 131403519221927)) (node (lf 16443482325) (lf 15838666860) (lf 16443482325) (lf 16443482325)) (node (lf 141303419314353) (lf 9445426598155821203470) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14295474329) (lf 1026927927893983260) (lf 8707908146763358076998) (lf 14295474329)) (node (lf 2023615) (lf 1135030262943416364) (lf 2023615) (lf 2023615)) (node (lf 1135030266232520860) (lf 792711602964119560) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8523849851) (lf 8781695092272004923406) (lf 8523849851) (lf 8523849851))) (node (node (lf 6375596059) (lf 1135014321366990912) (lf 6375596059) (lf 6375596059)) (node (lf 4228341791) (lf 131956832206950) (lf 4228341791) (lf 4228341791)) (node (lf 130307497435301) (lf 1044942872669356040) (lf 130307497435301) (lf 130307497435301)) (node (lf 141304359002337) (lf 8707854079378573721626) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 11745435815) (lf 1080969473886257176) (lf 11745435815) (lf 11745435815)) (node (lf 128106595147973) (lf 1071955127001006092) (lf 128106595147973) (lf 128106595147973)) (node (lf 8255299691) (lf 8781388846397831544844) (lf 8255299691) (lf 8255299691)) (node (lf 3260721) (lf 13288128572) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1188972293469052934) (lf 3391859) (lf 1044943972181000252) (lf 1188972293469052934)) (node (lf 1369129474381430824) (lf 900825489865179176) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1108003719927611542) (lf 129749620326451) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056419) (lf 9530114062) (lf 2056419) (lf 2056419))) (node (node (lf 10268893331) (lf 123158389915688) (lf 1153052355081388112) (lf 10268893331)) (node (lf 12416622761) (lf 9298023803242437673012) (lf 12416622761) (lf 12416622761)) (node (lf 140202699612375) (lf 84667764260872) (lf 140202699612375) (lf 140202699612375)) (node (lf 70926889607277) (lf 96767358402586) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 999903581552459918) (lf 1035944475614822484) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1581121) (lf 135799215603720) (lf 1581121) (lf 1581121)) (node (lf 131407277777123) (lf 140746078945288) (lf 131407277777123) (lf 131407277777123)) (node (lf 9482770504547611443392) (lf 130852890460196) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 57727112224777) (lf 6862900449926877265948) (lf 57727112224777) (lf 57727112224777)) (node (lf 1794243) (lf 1071955127135223822) (lf 1794243) (lf 1794243)) (node (lf 1639378441399468076) (lf 8560081960708442816524) (lf 1639378441399468076) (lf 1639378441399468076)) (node (lf 3522875) (lf 13288210502) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 130856782774366) (lf 1204357)) (node (lf 1417261) (lf 1008905283046899740) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 882803944261713956) (lf 16040845519) (lf 16040845519)) (node (lf 13503584176538450182222) (lf 8707754992490189996044) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 9961593105864873598986) (lf 3473791) (lf 1062957271447371844) (lf 9961593105864873598986)) (node (lf 434227) (lf 1080989266169593896) (lf 434227) (lf 434227)) (node (lf 16846135515) (lf 129750358917200) (lf 16846135515) (lf 16846135515)) (node (lf 16712114357) (lf 882783597659455502) (lf 16712114357) (lf 16712114357))) (node (node (lf 85232590957989897477251082) (lf 1026927929101942830) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738222026797) (lf 1008922877649125440) (lf 35738222026797) (lf 35738222026797)) (node (lf 15772475619) (lf 491528) (lf 15772475619) (lf 15772475619)) (node (lf 1153060609204256988) (lf 891797393312808986) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 55528894341157) (lf 1144039662764933220) (lf 55528894341157) (lf 55528894341157)) (node (lf 811075) (lf 135804450734088) (lf 811075) (lf 811075)) (node (lf 1621361843598295080) (lf 7231763265011608305676) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3211535) (lf 8117459195324550135844) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483101701) (lf 3293533) (lf 8707746005082144538672) (lf 2483101701)) (node (lf 129754184655012) (lf 954873082634993692) (lf 129754184655012) (lf 129754184655012)) (node (lf 8043744303020015894674) (lf 13289021510) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9372026984762365821102) (lf 8781650055176219508748) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1269907) (lf 878294296783290396) (lf 1062958370958999622) (lf 1269907)) (node (lf 1098979476296319140) (lf 9298023798844391161900) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123709890978005) (lf 882782497342062600) (lf 123709890978005) (lf 123709890978005)) (node (lf 2039929) (lf 1044913185855504398) (lf 2039929) (lf 2039929))) (node (node (lf 6241361933) (lf 1116999922454822970) (lf 6241361933) (lf 6241361933)) (node (lf 68723570810925) (lf 1035953272043389028) (lf 68723570810925) (lf 68723570810925)) (node (lf 128108474425509) (lf 1071953475719790600) (lf 128108474425509) (lf 128108474425509)) (node (lf 9445881518900173848766) (lf 8560181047596826542106) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 125906229436549) (lf 1080949682676662296) (lf 125906229436549) (lf 125906229436549)) (node (lf 56630687948871) (lf 882782500765073420) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803241) (lf 8781343810401557757964) (lf 136905372803241) (lf 136905372803241)) (node (lf 3227941) (lf 8781713118765142343716) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1543626759) (lf 3309929) (lf 8560289146082511536176) (lf 1543626759)) (node (lf 131403384938639) (lf 1144037461258649630) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839151175) (lf 891809487940640816) (lf 5839151175) (lf 5839151175)) (node (lf 1153054011731804336) (lf 7231862345302922264590) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 14295670941) (lf 1144021518205829148) (lf 9445804931310846591046) (lf 14295670941)) (node (lf 9076653869361316282518) (lf 123158725509166) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825364451415) (lf 990869989521211400) (lf 69825364451415) (lf 69825364451415)) (node (lf 8523833403) (lf 9445804900524521013262) (lf 8523833403) (lf 8523833403))) (node (node (lf 52228882915343) (lf 15034023947) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341855) (lf 1135043460572610680) (lf 8523341855) (lf 8523341855)) (node (lf 8707908163813707907236) (lf 108857020432392) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 141304224751841) (lf 8707908122574102265882) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 15503515811) (lf 1008922874964770840) (lf 15503515811) (lf 15503515811)) (node (lf 15570903238) (lf 806229005224329230) (lf 15570903238) (lf 15570903238)) (node (lf 16846266603) (lf 107761535320076) (lf 16846266603) (lf 16846266603)) (node (lf 3424565) (lf 15570108476) (lf 3424565) (lf 3424565)))) (node (node (node (lf 221195) (lf 3252619) (lf 129749620490300) (lf 221195)) (node (lf 106114751783081) (lf 954873083440300072) (lf 106114751783081) (lf 106114751783081)) (node (lf 5839167513) (lf 1112516664463523908) (lf 5839167513) (lf 5839167513)) (node (lf 1859763) (lf 129751902421006) (lf 1859763) (lf 1859763))) (node (node (lf 10671546515) (lf 1116999921246863400) (lf 8707908158857985982556) (lf 10671546515)) (node (lf 12953526425) (lf 1144037462735044660) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918371161194702) (lf 1062934181702746120) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 68726792364093) (lf 10335420442) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 4362330137) (lf 123159665205334) (lf 4362330137) (lf 4362330137)) (node (lf 70922862567473) (lf 1466376) (lf 70922862567473) (lf 70922862567473)) (node (lf 128108608413863) (lf 1071977664975962120) (lf 128108608413863) (lf 128108608413863)) (node (lf 3318163) (lf 792723699739787300) (lf 3318163) (lf 3318163))) (node (node (lf 89462576903014139050622984) (lf 9150296715071022415900) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1925259) (lf 1112479278249050138) (lf 1925259) (lf 1925259)) (node (lf 130307900350637) (lf 990868890009960460) (lf 130307900350637) (lf 130307900350637)) (node (lf 3350935) (lf 129755660517446) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 286725) (lf 3178821) (lf 15570108496) (lf 286725)) (node (lf 128104984289447) (lf 8486258964412544385052) (lf 128104984289447) (lf 128104984289447)) (node (lf 7449747535) (lf 891811142845382682) (lf 7449747535) (lf 7449747535)) (node (lf 139104127590573) (lf 7305793435686459179020) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1206980094170578948) (lf 3473785) (lf 1062977062656868412) (lf 1206980094170578948)) (node (lf 16174686383) (lf 131954818482216) (lf 16174686383) (lf 16174686383)) (node (lf 189124053729304) (lf 1112511167039520838) (lf 189124053729304) (lf 189124053729304)) (node (lf 8121131109) (lf 8117360104038119899150) (lf 8121131109) (lf 8121131109))) (node (node (lf 1253401) (lf 878307491996762156) (lf 8707908159957497610334) (lf 1253401)) (node (lf 9150449853405299277976) (lf 123158725607482) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9371950412022486253726) (lf 90163980304392) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224768237) (lf 130852219371546) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 158333969612824) (lf 126458871177318) (lf 158333969612824) (lf 158333969612824)) (node (lf 141300197744817) (lf 7986446344) (lf 141300197744817) (lf 141300197744817)) (node (lf 9076843046387410583718) (lf 1153043558988234760) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211529) (lf 882795691481989156) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335431) (lf 3260753) (lf 140753327095916) (lf 1335431)) (node (lf 59927477755949) (lf 9297996768450533867548) (lf 59927477755949) (lf 59927477755949)) (node (lf 22549241934) (lf 999897534573559844) (lf 22549241934) (lf 22549241934)) (node (lf 140203907735787) (lf 1044912086343876620) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7600842271574514024582) (lf 107215269134347) (lf 8707854102468317904964) (lf 7600842271574514024582)) (node (lf 1532083) (lf 7084360466799689891884) (lf 1532083) (lf 1532083)) (node (lf 14698569883) (lf 999920075568562268) (lf 14698569883) (lf 14698569883)) (node (lf 16443547829) (lf 8781532962685419290638) (lf 16443547829) (lf 16443547829))) (node (node (lf 8043492070650799079562) (lf 109964250480692) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 68723570860085) (lf 1144037463540351040) (lf 68723570860085) (lf 68723570860085)) (node (lf 59930162520133) (lf 14898937864) (lf 59930162520133) (lf 59930162520133)) (node (lf 115457138711701987074490430) (lf 7305793443383040573466) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 88255274414894044227608580) (lf 136355549569144) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1613893) (lf 806222408020246540) (lf 1613893) (lf 1613893)) (node (lf 136905372803303) (lf 8781289767206029213708) (lf 136905372803303) (lf 136905372803303)) (node (lf 3277079) (lf 990882084149657636) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1155205) (lf 3277151) (lf 8707755012281399296048) (lf 1155205)) (node (lf 61026184060943) (lf 1008922875233206300) (lf 61026184060943) (lf 61026184060943)) (node (lf 6241820741) (lf 2023504) (lf 6241820741) (lf 6241820741)) (node (lf 132507192107185) (lf 693632411967373326) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12147957907) (lf 109961632899100) (lf 8707854103567829532742) (lf 12147957907)) (node (lf 1515671) (lf 1035937877001551916) (lf 1515671) (lf 1515671)) (node (lf 139103053766813) (lf 1044912086343319560) (lf 139103053766813) (lf 139103053766813)) (node (lf 141303956185273) (lf 8707854072781503954958) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 121506572230797) (lf 963877535526600768) (lf 121506572230797) (lf 121506572230797)) (node (lf 95509714830349899516968988) (lf 136355549610104) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 130307766132933) (lf 127550328635400) (lf 130307766132933) (lf 130307766132933)) (node (lf 70927023808577) (lf 999883785980477466) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 8412526040113556504708) (lf 900812294651707416) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127007083520135) (lf 990868890009886732) (lf 127007083520135) (lf 127007083520135)) (node (lf 8855486620552901755048) (lf 7231862344203410636812) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3522857) (lf 120958090969136) (lf 3522857) (lf 3522857)))) (node (node (node (lf 11208351879) (lf 3260781) (lf 891820483057057852) (lf 11208351879)) (node (lf 1450033) (lf 1080958479843557416) (lf 1450033) (lf 1450033)) (node (lf 103367511432038389123694614) (lf 1044931878560006192) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056437) (lf 8560027918612425900046) (lf 2056437) (lf 2056437))) (node (node (lf 954862087519223940) (lf 1116999920575774750) (lf 1153042459476590672) (lf 954862087519223940)) (node (lf 4362543145) (lf 7084387492795500675124) (lf 4362543145) (lf 4362543145)) (node (lf 12913288357382577569822) (lf 1152999578522468360) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 17114816747) (lf 7305649328194964455450) (lf 17114816747) (lf 17114816747))) (node (node (lf 122606218076303) (lf 16107765899) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819325103) (lf 1117024664419237990) (lf 12819325103) (lf 12819325103)) (node (lf 57731273482311) (lf 1071965570347876360) (lf 57731273482311) (lf 57731273482311)) (node (lf 141303956250817) (lf 107763145932836) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 1384489) (lf 131956428963864) (lf 1384489) (lf 1384489)) (node (lf 647179) (lf 882803942785318926) (lf 647179) (lf 647179)) (node (lf 68726792478821) (lf 127552744914956) (lf 68726792478821) (lf 68726792478821)) (node (lf 3424567) (lf 13153992772) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 286727) (lf 3293509) (lf 122060555403356) (lf 286727)) (node (lf 128105521225897) (lf 6862963500321660567580) (lf 128105521225897) (lf 128105521225897)) (node (lf 5302181903) (lf 1062947928685772826) (lf 5302181903) (lf 5302181903)) (node (lf 1135037413930598572) (lf 8560172032700990390284) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10537246853) (lf 3391869) (lf 8191246189211708604484) (lf 10537246853)) (node (lf 12953460909) (lf 1080980470076440616) (lf 12953460909) (lf 12953460909)) (node (lf 8255152219) (lf 1071965574978715718) (lf 8255152219) (lf 8255152219)) (node (lf 8389566517) (lf 882783596854083598) (lf 8389566517) (lf 8389566517))) (node (node (lf 204809) (lf 131954482970668) (lf 8781713156148537688168) (lf 204809)) (node (lf 11585104751533025091634) (lf 954873085050912832) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 140752589668572) (lf 990882084149297160) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304224653533) (lf 7305703371390492999706) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15235080355) (lf 136354475827320) (lf 15235080355) (lf 15235080355)) (node (lf 140750441922744) (lf 107760126033928) (lf 140750441922744) (lf 140750441922744)) (node (lf 66527500755045) (lf 1071986461069115400) (lf 66527500755045) (lf 66527500755045)) (node (lf 3178765) (lf 7305793448880598712356) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3211609) (lf 1062946276330930224) (lf 1597579)) (node (lf 59926403915789) (lf 1008911880116764700) (lf 59926403915789) (lf 59926403915789)) (node (lf 5839167571) (lf 12013928496) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735759) (lf 8191345237617185357836) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 11812323468) (lf 878307490654584856) (lf 8781650085962545086532) (lf 11812323468)) (node (lf 93091568025198314593337380) (lf 7084387488397454164012) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 51133398294557) (lf 1112518865902731368) (lf 51133398294557) (lf 51133398294557)) (node (lf 1040503) (lf 8191246159524894654478) (lf 1040503) (lf 1040503))) (node (node (lf 1946378253) (lf 131954483036212) (lf 1946378253) (lf 1946378253)) (node (lf 35738221977645) (lf 123159531028564) (lf 35738221977645) (lf 35738221977645)) (node (lf 64328745918533) (lf 17180917768) (lf 64328745918533) (lf 64328745918533)) (node (lf 141304358887647) (lf 8560172040397571784730) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 125906229436579) (lf 139654084452478) (lf 125906229436579) (lf 125906229436579)) (node (lf 11953940565910645915652) (lf 806234502648332300) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 128108608430249) (lf 7231817308207136849932) (lf 128108608430249) (lf 128108608430249)) (node (lf 3178785) (lf 1153011673150914596) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1613957) (lf 3391845) (lf 1044931877553176624) (lf 1613957)) (node (lf 91277957943850287122137102) (lf 1117015863360159772) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14295916741) (lf 15570231400) (lf 14295916741) (lf 14295916741)) (node (lf 141303419347177) (lf 8559982882616152113166) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14295670931) (lf 123155771523083) (lf 8707863110767084290118) (lf 14295670931)) (node (lf 1466519) (lf 1035951071141085228) (lf 1466519) (lf 1466519)) (node (lf 139103053717661) (lf 693632409685573640) (lf 139103053717661) (lf 139103053717661)) (node (lf 1121531563521933496) (lf 8707863079980758712334) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 2080595991) (lf 131954280783936) (lf 2080595991) (lf 2080595991)) (node (lf 4362592287) (lf 1117015867252473942) (lf 4362592287) (lf 4362592287)) (node (lf 128108474179749) (lf 107757508788232) (lf 128108474179749) (lf 128108474179749)) (node (lf 1729453183732744256) (lf 1153006175592775706) (lf 1729453183732744256) (lf 1729453183732744256))) (node (node (lf 6912548903) (lf 1008905282778464280) (lf 6912548903) (lf 6912548903)) (node (lf 8486430125394151096454) (lf 1044912086343639052) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 8191093036038052151308) (lf 1925227) (lf 1925227)) (node (lf 3457327) (lf 130853695766576) (lf 3457327) (lf 3457327)))) (node (node (node (lf 891803995751956615) (lf 3309935) (lf 1071964470836232252) (lf 891803995751956615)) (node (lf 35737416605737) (lf 900822191330246696) (lf 35737416605737) (lf 35737416605737)) (node (lf 122609976533143) (lf 107760126033980) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056439) (lf 9529950222) (lf 2056439) (lf 2056439))) (node (node (lf 5838675991) (lf 878300894658461736) (lf 1071984262045827152) (lf 5838675991)) (node (lf 8120639529) (lf 900825490670485556) (lf 8120639529) (lf 8120639529)) (node (lf 123710025162911) (lf 84666422083592) (lf 123710025162911) (lf 123710025162911)) (node (lf 16846119099) (lf 8707601877799440515098) (lf 16846119099) (lf 16846119099))) (node (node (lf 855771350710796430) (lf 138551888470140) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17114325167) (lf 98415686025224) (lf 17114325167) (lf 17114325167)) (node (lf 61029808136231) (lf 127550328799240) (lf 61029808136231) (lf 61029808136231)) (node (lf 9482770506747171700928) (lf 122056797306916) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 26940786647049) (lf 1135039057694261272) (lf 26940786647049) (lf 26940786647049)) (node (lf 1794255) (lf 999897533097164814) (lf 1794255) (lf 1794255)) (node (lf 1639370194860933164) (lf 7231916387398939181068) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3391803) (lf 129755526299716) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 140752253354076) (lf 77978150488493595035746308)) (node (lf 1044936279962468516) (lf 1008901984511967260) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14966972615) (lf 1112485875990003748) (lf 14966972615) (lf 14966972615)) (node (lf 61030076833839) (lf 8117459182130410602508) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1171471) (lf 3383707) (lf 9445624786226239815748) (lf 1171471)) (node (lf 16174686377) (lf 1117015864165466152) (lf 16174686377) (lf 16174686377)) (node (lf 8255135771) (lf 135804450734160) (lf 8255135771) (lf 8255135771)) (node (lf 16980582645) (lf 1062927584633257998) (lf 16980582645) (lf 16980582645))) (node (node (lf 50029859676187) (lf 878307492130979886) (lf 50029859676187) (lf 50029859676187)) (node (lf 1126004372998078618) (lf 1035937878343729216) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15504023779) (lf 1071946878649925640) (lf 15504023779) (lf 15504023779)) (node (lf 1153060609606975708) (lf 8707655920994969059354) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 29140078370853) (lf 131956697751652) (lf 29140078370853) (lf 29140078370853)) (node (lf 1597507) (lf 12013142024) (lf 1597507) (lf 1597507)) (node (lf 1621361843598311524) (lf 6051171644292049518604) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3293453) (lf 8707745998485074772004) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7158066364012550996100) (lf 3195229) (lf 8117450194722365145136) (lf 7158066364012550996100)) (node (lf 130304007577741) (lf 9150449837458353291292) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698602707) (lf 13153894451) (lf 14698602707) (lf 14698602707)) (node (lf 9372026984762366017742) (lf 9445723834631716569100) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1812127763) (lf 131954482806808) (lf 990900775847329862) (lf 1812127763)) (node (lf 134702591025317) (lf 900825490133614636) (lf 134702591025317) (lf 134702591025317)) (node (lf 1567320846287716380) (lf 9395339272) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2089207) (lf 9445624756539425865742) (lf 2089207) (lf 2089207))) (node (node (lf 51129237069837) (lf 109964250529850) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723839311917) (lf 136354475868280) (lf 68723839311917) (lf 68723839311917)) (node (lf 107598678058756990325784612) (lf 990888681219162120) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 9445881521099734106334) (lf 891797393983979546) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 125905424130181) (lf 5829873772398985314328) (lf 125905424130181) (lf 125905424130181)) (node (lf 8412670170696942895236) (lf 16577036300) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835899593) (lf 8191048000041778364428) (lf 136904835899593) (lf 136904835899593)) (node (lf 3293473) (lf 8707863092075386617892) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1543577607) (lf 3408231) (lf 8560280138883256778800) (lf 1543577607)) (node (lf 105015240155279) (lf 9150620974244193681436) (lf 105015240155279) (lf 105015240155279)) (node (lf 16443416773) (lf 15973376110) (lf 16443416773) (lf 16443416773)) (node (lf 1153054011731837160) (lf 90169483231246) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12147957893) (lf 131954482839580) (lf 8781695123058330501190) (lf 12147957893)) (node (lf 1368215) (lf 1144037462198173740) (lf 1368215) (lf 1368215)) (node (lf 1135028616763703452) (lf 78069352218632) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8389615723) (lf 9445777878926756741134) (lf 8389615723) (lf 8389615723))) (node (node (lf 2080563215) (lf 1144021520621748288) (lf 2080563215) (lf 2080563215)) (node (lf 8523341883) (lf 136355549806712) (lf 8523341883) (lf 8523341883)) (node (lf 134705543946405) (lf 1062957271447273480) (lf 134705543946405) (lf 134705543946405)) (node (lf 141304359002305) (lf 8781641055673546145818) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 11342766215) (lf 123158725328920) (lf 11342766215) (lf 11342766215)) (node (lf 127556839325892) (lf 1112519959240359948) (lf 127556839325892) (lf 127556839325892)) (node (lf 13355992209000642732130) (lf 9445471633052583362572) (lf 13355992209000642732130) (lf 13355992209000642732130)) (node (lf 3309873) (lf 655420) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1188972293469052932) (lf 3424627) (lf 1062958370958917692) (lf 1188972293469052932)) (node (lf 1369129474381414440) (lf 1008911880922071080) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1108007568553853078) (lf 1112497972765573188) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056403) (lf 120955809267726) (lf 2056403) (lf 2056403))) (node (node (lf 10671562903) (lf 1026927928699289640) (lf 8560289170271767347292) (lf 10671562903)) (node (lf 12416622745) (lf 123158725558324) (lf 12416622745) (lf 12416622745)) (node (lf 122610245099679) (lf 990876586591076360) (lf 122610245099679) (lf 122610245099679)) (node (lf 70926889492573) (lf 10335256602) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 999903581552427150) (lf 131955624009812) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4362592317) (lf 98416625664008) (lf 4362592317) (lf 4362592317)) (node (lf 128108608643271) (lf 999920069864292360) (lf 128108608643271) (lf 128108608643271)) (node (lf 9482761497348356702400) (lf 140748495257636) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 31339370061833) (lf 7084261378811794538524) (lf 31339370061833) (lf 31339370061833)) (node (lf 1925315) (lf 1112519959374577678) (lf 1925315) (lf 1925315)) (node (lf 139104396091627) (lf 8781442889593360089100) (lf 139104396091627) (lf 139104396091627)) (node (lf 3195197) (lf 120959567364166) (lf 3195197) (lf 3195197))))) (node (node (node (node (lf 1335429) (lf 3195211) (lf 140752387571806) (lf 1335429)) (node (lf 33538393350181) (lf 1080962877084827676) (lf 33538393350181) (lf 33538393350181)) (node (lf 14966972559) (lf 1112496871106445348) (lf 14966972559) (lf 14966972559)) (node (lf 13503516619794991923246) (lf 8781541968785162420236) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10671480967) (lf 3539327) (lf 1071964470836330564) (lf 10671480967)) (node (lf 483379) (lf 1080990365681238056) (lf 483379) (lf 483379)) (node (lf 14832853147) (lf 135805524607056) (lf 14832853147) (lf 14832853147)) (node (lf 16980549861) (lf 8117450176030667472910) (lf 16980549861) (lf 16980549861))) (node (node (lf 85232590957988797898440714) (lf 131954482987054) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 35738222026781) (lf 1008923977160769600) (lf 35738222026781) (lf 35738222026781)) (node (lf 15504007331) (lf 13153894408) (lf 15504007331) (lf 15504007331)) (node (lf 2089087) (lf 990876586591354906) (lf 2089087) (lf 2089087))) (node (node (lf 88253503491431971867082756) (lf 131956831969382) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1614019) (lf 122057803939848) (lf 1614019) (lf 1614019)) (node (lf 132506789404901) (lf 639588118269378572) (lf 132506789404901) (lf 132506789404901)) (node (lf 3244303) (lf 8191246171619522560036) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630585349) (lf 3342685) (lf 8781532981377116962864) (lf 4630585349)) (node (lf 1062946280693858444) (lf 123158725361692) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1744981) (lf 16577511494) (lf 1744981) (lf 1744981)) (node (lf 9372026984762097385646) (lf 8707908114877520871436) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1728659) (lf 878300893853155356) (lf 1071965570347958342) (lf 1728659)) (node (lf 93696104730989123072213014) (lf 954873083708735532) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103322218715) (lf 891789696731021320) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658034793) (lf 1062927584633421838) (lf 8658034793) (lf 8658034793))) (node (node (lf 6241624093) (lf 1135014320964337722) (lf 6241624093) (lf 6241624093)) (node (lf 68723570810909) (lf 131956697792612) (lf 68723570810909) (lf 68723570810909)) (node (lf 130307497681093) (lf 107756703416328) (lf 130307497681093) (lf 130307497681093)) (node (lf 9408965512754617893054) (lf 8707755000186771390490) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6641602578041397330052) (lf 7822131139562495524888) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027736550504854511682) (lf 891811141905858572) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 132506789159081) (lf 9445426597056309575692) (lf 132506789159081) (lf 132506789159081)) (node (lf 3309861) (lf 11811651632) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617368583) (lf 3441003) (lf 8781650074967428808752) (lf 2617368583)) (node (lf 131404458745999) (lf 1144046257351671838) (lf 131404458745999) (lf 131404458745999)) (node (lf 6376054855) (lf 891809491229130800) (lf 6376054855) (lf 6376054855)) (node (lf 1153054011597586608) (lf 7305649321597894688782) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 810733705035399300) (lf 878296495940796446) (lf 999920069864292432) (lf 810733705035399300)) (node (lf 1515577) (lf 1035937877135769646) (lf 1515577) (lf 1515577)) (node (lf 52232909938719) (lf 999877188910170120) (lf 52232909938719) (lf 52232909938719)) (node (lf 17114833147) (lf 90170288537626) (lf 17114833147) (lf 17114833147))) (node (node (lf 52228882882575) (lf 15034024003) (lf 52228882882575) (lf 52228882882575)) (node (lf 12953575611) (lf 1144050659827368056) (lf 12953575611) (lf 12953575611)) (node (lf 9003056068993060733092) (lf 990900775847247880) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 141304224751809) (lf 8781695098869074690074) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 11745419399) (lf 9298113859841822457880) (lf 11745419399) (lf 11745419399)) (node (lf 15570903236) (lf 738668407637180430) (lf 15570903236) (lf 15570903236)) (node (lf 16040943843) (lf 108861046964236) (lf 16040943843) (lf 16040943843)) (node (lf 3473717) (lf 15838576700) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1155211) (lf 3375481) (lf 999920069864292412) (lf 1155211)) (node (lf 11879702697) (lf 963880282695057448) (lf 11879702697) (lf 11879702697)) (node (lf 8120885273) (lf 108863664291910) (lf 8120885273) (lf 8120885273)) (node (lf 1728691) (lf 130851414065166) (lf 1728691) (lf 1728691))) (node (node (lf 14429642899) (lf 1135014319756378152) (lf 8781695135152958406748) (lf 14429642899)) (node (lf 16711688377) (lf 900825491073138746) (lf 16711688377) (lf 16711688377)) (node (lf 8265145767599913156766) (lf 1071941381091704840) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 114852675792889672658419804) (lf 120956614574106) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 4362313753) (lf 1035945575126450262) (lf 4362313753) (lf 4362313753)) (node (lf 8657575997) (lf 2023432) (lf 8657575997) (lf 8657575997)) (node (lf 131407143526599) (lf 1153042459476590600) (lf 131407143526599) (lf 131407143526599)) (node (lf 3326211) (lf 8117360116132747804708) (lf 3326211) (lf 3326211))) (node (node (lf 89464347826477860678582308) (lf 7084306414808068325404) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1053962173398139018) (lf 12013748250) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 139104127639725) (lf 999876089398919180) (lf 139104127639725) (lf 139104127639725)) (node (lf 3408193) (lf 130855172161606) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p37717 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x101c92a923b2002100424c922b06f602041f292590e5a1cbc39990d9191e17c4431888d0fa209cc13b824503ce07bc0fc80a71f46435c00c80270052019c03283ff05ba0ad40e2853d0bc5497613380b2a4b735846b38d6924af12643979256a4b3126492bc5090a0549567ea82271ff9494e09f84b6a4a30e7c025854f0769493e041871d817a1c7291dc3e5247649362f8924b90c62234916523b88123acc83b837d080248ec0408405219e1d041338391248a25248638499246d48ee83b874104ce0f9c922923b218d492609d808aa48b1024759808120ee10148679245025a04e479f9247817a1294093524587c612dc921c83b10da209c216523b872248ec70e813b011649063cc923f8ffa20ac216523b86fa48ec266923d81262af291dc4091d6602042008d65021e10b4414882b10921ff43eb87b904e606241228131014e3cfc012871ca4730f948679073044e17c291bc5031642189e313865aa46b00ec0445233885a48c613b922fa42a20a2916c823085948ae35d86b70a0d48a635d86b709f919f6166867d0b09489e3628680a44b00ec03947ad90da1eb2911c2610c8147764308869111621243d4879723b9488637e8231028217c4898808aa43f17c441ed20b1079487615582a9006d486e89885f0a43315e41ea83cea42f1bcc2f8521590921f5a909c82b107e10941f184b4a42300ac00e8094a41f013c22983b2a41b073c88a520b909221a2904c051076d141618081108a0314141f785008c5f0fc41fc84fe8c4f18bc31383fea40f03fc23951a38d6e0dac8d1473b8d6e1cea189c6e50e290af615382bd062601340d580bd006d47de15391f6a40b01c43cdc79b11161e12901c8091045480602191ff811247f621291fb8f321ff441551f985f2037a8fbc36906251b3635a86cca2e31ad48b851f590fa1e22368c6b505fe16ec36851b98d6a1b4244ad1b9112947ce4468862a28b1ad48a251f180fe02ba8f7c3052289478e2de91e2a3db0d943ad839286230a7c08a8310a3d70a7c18851e9858e0b0c0b751e7912e22528f2c07f010202ba8f1c6b506061b2a8f0c49502ba046a8efd1cd0111477604380050235476e3ce8809911a20228ecd1350f1d475e1cc91cf8086473c04351718b8245c28eac10323a710cc23a51d1873202248e7c3ab239b1e643fe8810a397205c43e879ea39321044458820a38f22143ee47ed912e1fb22d5c5ab2385471635180e6a38707642c351c18a721a028d0c6b5060646828dfc6b50b721b2a8dec6b5234144f61b7863a852b0bec1b2829507191f860ff82bf227a1f023c0c7810fc10ac614e82b0a3771adc36f8736847f0a4411f51b9912e21fa3e2c8710f8946de89f82b09107221444151b58d3e1c5a8d9c5b30cbd46c636f871482eb1f6c440417182e20b4c0ba51af8522197a8d6c791235722343d851a98d461c5a8cfc6a3233d200e3c0880290b321c442c51a78d6a1a648d282c50d9521ce35a869d05f21b2a3c1c78310e6198a8d2c5170b0d1f6e44887daa3471bac39d47e38f061f8c15f4855912e21528d0c6970d95467e36f8716a2470a9c891519d854e1adc3758680a3370a9415e51998db60c3e14f830ea32f06640ff519590aa225c3e051938dbe1ce28c8c18b03c91c7624f81268e331c743338718a31f27fc534832514d9463615386e50631462e35d80fb086611ca54bc6b50d322a5a8c4c69f0e362dae33a855a96d30a9c1894a8d8d421c6a2b1c6b51519157635c81dd0a3e16121cac55d0cd2158a1c8c39505860e4210bc30102220b5c10b4b2996522da43a28b6aa30f02f409351858d4a156242ec30104310e1e1c4838705b91df63be885ca307458c8b2918190ca45fe43e880aa2fb0b441c6517b85fe1b42417c809111a20ba8bcc04b076945de12782bf22eb1f3444287e6879f0e841e751738d6a45c618186d08b131624169873c913b199c33b84588e4f1abc1ad8727049e22743e7c8710f9d45be180916d81f604422c4c6b708e619dc39b421b83b2162210ac215058a086a54bc3030d9d27764ee89e895230c143684a8d860a1b3a4f0ca97152211ec54649dd93c211ec4ee516b83c2145c2c251698d321b228b3c10309f60dc423986770e7545961cc8529007e0eb23bdc0890f261dec40583aca2c714a42f7516185e60e3a8afc79522bb21b441d515b873214c41d65159873214c402283aca2af17648ab8035003e06442c385550c6e0ee430486e90d4210d4340515783ba076c31d5155807a07d403951538bb20ffa8a8c80f0f7f21243df514f89421a028a6c4a507fd44be020912f011301e4044514b808a45260f7914780b601ca8a2c6970d99026e03d809aa287224443a48139116204a8a0c7bb111a1e1a89fc2bf0fb244f644b87e2a277018404d512986e21b7c89451398f1e44de445879aa26b222c3d451338f5622343ce513190d221243cb512f83461e4c3dec87d0f7944b629585eea2570d2c14f831d061d44a635b84f30eaa1cea068c0c501a200da893c41d0c7d449635c81d905b9448e1b586eb062d448621080a6836f06a40db8036a23f0bf4088511d8d6e18d488dc1e10b152d9e5b38591154144660ec858484870a2c0498242841f03ec2394207841e081c16e4b518d621acc5a84adb86960d3456d511780d60f4a88ac5150ae1274617082e913a1) (ReplayFast.packedGroup 6 0x61a1a1c131025a089c1bd849900fe07dc201840107ca48ac1f086f90be2218c433888d10da1f4445087f90e9a1c7c283807f04ce011c5f58095054a0ab41398343048a0c24053837300ce0194926823c87c31c747a743bd83ee0c2c92e886904ce0e441bd849900fe1034201840107c211d42778149118a28d451683ff077a1894519447586f61264133839100fe48ac0a488c5146a0ffc31386290bc2141c053806508ea19ac219871509ad2fae03f804704e60914053802500ca48ec073486983ee0c2c20584030a124012405c1311b650f8687a865b0df228d42668b2a861707dc18583e10f73100c2078e7487c3102c201900507c20f9e201900887c3126492e82670722100c20083e507c2089c1bd83e70be2218c432888d10fa1f4440587b902ce21a4096813109a610fc2298f2919e633d2434c37b00fe099c200872d0cb6052451c88c509a60ffc35085e10e291ee6133927b00fe029c01492368e5b4a4455d43e78de6499205bc1cd081a103c1f383e3068a0d1c14f82e306a6046c05b8250861707dc206840f0816100c20087b91932327c8748c9d1d7e43c492b814d02ce05ac7a5872d061638a2396c13106f60f9c1f182250e5a1e5c3c787911092222c44687d70f521ec41398277023604740c081cd06a602dc1768251857e45d412847b983ee1034207840b0806100494788690f722fac75d8ec109321cbc92b84fd02060c2a3dcd28d07ca089c2f8886710da1fe4431888d0fa21ec4430888b0f521034201840109321ee47d6872f24ae13f40b586bb06153eb61bd840107ce0f8c13b8d7303de3eb40249259029a059c7a6813102360d1c0c080b5055a041c0a480dea4b349643a9875716414a460498a3490d307dc11383e5251e17c443488490f2e100c3968de0a51f497437981f70f724a36205840320094a2e436878aa513010c294877aa50f043c03b528582aa4a0e0878182a50312d493fd25f104549f6431888d104549ee122827283ef07dc7ea478986f6043c13b87d310fa1e2403bc077000201d293cc44723ad49de88f82fd24eb0b4c1c5527384ee49c63c4887d0fa548fe1cf923f09a149be228844b24d1498e1cf9262a4d703dc88f52678f2a0c340c45263809e0ee291fc451089649b28c3c7730eda0bfc1c5482d910a20b2863c1d504c5359640487b0862b0a9c18a41f783ee3fd2649c7a911161eba3dcc49924c907de0fb84050f72324c86186fd219d324e0fb84090f72498c649814d02ce3ff437e923f1e71324e0fb87b924ba01fc64990c71aca0dec09f925a99271bf46af837b24ce3ce4252925b025a461a3dcd25d080a324c1bd926b029a1ee40c3810f1ac148fe09892610f7348fc3dc526b880a01fc9358f3b028e1c72935c4051ac2499e1bd813124b7043c216818923ab20ac86ec7fd0f71324e203840903ee1bcc200849919263acc5f48eb50df24752649c40724ba07dc379925b02ce05ac933849900fe099c20090dd24d60e446498c951e860dec098814909ae231422a844d24db49a41ff526b8932142439784d109fa474e35d91d2a4d317842ef8680a4b707dc379925d24b6499e37c8ffca4b7100492d840721bb126486e850924cb052426a52639d661bf4756526186f6061292dd2572001475675b850924ae1cbc26891d509f949560e2924d856a0b72924d0d1217e104485c50d1880e10148685245820e038291cc72f0c79477634b871aa1af1b9418a507b874a1a0283bc10f03111fde44687f6a0e70bf41c541f783ee3fd27a0c1670e39322e43687f88f331ff43cc41f783ee322a679c03f0755322e2048e728e5b0f9c92441f7a4aa07dc396907699130f9c1f1812f23b91cb61f2924c8e530e0c0c2430b8e5e12640a4850909a648ec27e41f7880a07dc6b081f7080a48e4433886d107641cc861837b080e4954431888d0fa209cc12282770f62321486880810e5a0534133840103f24334185812d02623cec0b280bd093e04a418a86670dda198418983ff07222552330c6490e5618f2185c10f030107de396814d24aa0f940b38cf31e8207dc098924d1e7d07de1bd83e503ee0c2c79f430d90da1ed20fbc37b07ca07dc185d07b0be107de1bd8405080e0f9c1f190db191632240c287b10f6e223442487ab0fee1f5c452811d02360d1c13982770e9a0c2c18680b7039a07dc0f7872921ae1982679d2550e5a05340b38cf302620f9492d837b20f53d067a0925507ca491492d525f911a20da922c86710da20ec8398ff69e831cb40b38409080e49540a68f4107ca491492dc5f11ff9491639784010932142427e86bb02d605344318867111a21b43d887d10ff20dec1398277039a07dc0f7924503020d141a38109053e0d4c3eec661110a1f3412846618fce1f7415f86610565491609684d32477113423a4f41880e0f9486c8f410be20dec098907b90c622343d881848e5b10242039255080a10041f2923b0e5a3ad47598eaf1d6e3a4492b85f11d5a219c436883b20e70f8c929472d880e495491d840508020f94040872d20e641ec83b90790be2495c433907110da20ec202907307c612dc0968133248e3c7286bc8851135323e35d84748e5b101c92a923b080a10041f283e30e5a359492d85f1191e357a396c4050e5a492c91c472d8e5a49541f2924d248a431a647c13f0e67219c8ae84b68e5b)) (q (ReplayFast.packedGroup 6 0x1a022d0c6990b42145c2ad52afa26a1244957811a91371e9444d52af802a1e9a956c56907854a9e02a8070a51302f409352798076021a90cc04f08a60ee2906c45f111d48261ea928aa3df10648f0c5790c75475e02a8098a39f10641e6453d8a7a15d4291515780aa026a88ac41b00d2029a86bc0bd01c14346375836b06293eb6123913a914b057443b88a3801a026244bc579079d224603487fc911f01841e0488d87de455a399c66f0e65222e03c91ce910b100c213487d80f249e243dc399251121e603c91d68ef70e643bd47b988421ee238ec13f0e3919862f0866090ef01f48f048718d6248322c4c6b70b1121b635891148ae71ac42b945718d6215c21d5c39907550ebe1cc83ae87530e641d443ad87320eb2233c6b308cd1b0635686c08e4b1abc39247238d5e1c8a090c07d0241046603e8118823f01f408f411d80fa04721dfc39b077d0f0e1cd83c2823701f408d409d80f60272157c29d055d0ace14e82b2813301ec04c43c187360f02043c079010d022e03c808a811b01e4046485f854e435a428cfad100b100c86847fd883248623fac8050fe91f1e40287c68fcf22143f347a5910a1e923bfc7fd0efd1e8e3fe87a287d722341f54017911a005a3ddc88d0f75213e4388850877b22441de40b9912202e2424c891111d2106448884e8fdf22443f747c9912e1f22419c84911491fee42487fa81e721b4079483190da228a40fc86d1065207643e8830902f21f440b47a791161e9a3f4c88b1081198e43d86628fcf21dc33147e590f2198a2ebc85f0bad0fae40f83ea8f4f20741f542bf8fd20afa3d2c7e7057d1de63f282be81e71e9c07940b98f4a02e200bc779002d1dfe3bf8016a277103c03d913a8ecf1ad48f746d18ece1b428e1c6b9238516ae35c85aaa40f10e490351938d6e464a8dfc303237d469e1cf9208a34b16848d3475b8d72469214ac75b0529459e35b916695231ad454851698d6a45a28bdc6b522f545ae35c916a84371ae410d412581060492094c083025104ae041812a87a70e841e943cb87420f2a890c0812241029e04080a6a22f0e8488b47378d6e1cda4e8c2eb13a10c6615383188e7f1adc39f47398d6e1ce2093c083024d10f61d1843c812b01fc04a46cf8d6a1b3a365c6b50d951b2635a86c887670e7c1d9473d8d6e1cf22c3c6b90b0d446e35c911a8b171ae42c545838d72160a88cc6b92231161635c858487a30e841e843cd87420f32291c3a50a450ee61cf83b8876f0e7c1db43b5873e0ed20c8c2a90321083e35d820e88e31aec23844798d7611e2239c6bb08e511de35d84768cfb0e7c95346738ce619f254bc5b9152d2d463568b50a2f30e7c8bc484790da211a955c8090f0d4aa610581c2a54f0144228855707714a9620c83fea35712748d552a387de134a950c253232121be424886ea53f14ec2a58680a53b0e7c1ee83b4a5371c84310520f873e483a94cc421252f096c31d5295848a187a949c04d03851dee021822f0a621dea907c3dd241d4a462b285c6a51f1bcc29285f4a32b46540ff528da30217ba92cc04324b14a2e1cf920ea4cb20ac038878d8ffa1e3292cd1fd010d495e34f8714a4930f8c923c6fd096d48f602d87a8a2870afc33191430fc9072610682dc8383072400f81c0a4771a7c38d5237886a12aa8eec16305b946ae24d8680a2eb010c3bd4fada492102c20690ea907b20f42f9480b8276202a3f5c2bf100a1faa7d5c77323ba1dd23d5c88d0f553d3e03b87b5a5161ed27a0c03101c93c7e17d838a9d97062441bd1ab106d33ce1ec85c6993f2fac6d681331bf92fae097813d1e3d26f60fc807691431e1c3c8c88d0f2106ce0d9821490eb0e0c7f1486987460ffa431c39f00a20ed241dc083248d1fe641d886d10191f76374873a8faf1bf42f847b98e62097c31e462786c6189c0bb47b78f2222343c387a9821e01c23c4c13b026204fc6da41f787ca0f8c37e81f68e6719d42f085870c811cb63e882768e3b0f8c37d84b6862f0a9c18b4627858e0e2a312c6f90dfa3b2a23ac68124d20e941ff440186f609ca1f3c4330d010f86087818683ef1ccc2f8407583ee100c03a8fd6877b21d4331407583ee102c201900503ee01d41f340b7a47a28e203ad25d00ea07dc05b87b88687011c0a180bd01cd02de1a1840302ce02dc1b9c131027e3d1205bc34302ce0534113840307ca0dcc2f8886110c6219c445888d10da1ea43d887d10ff20dec1a38345081a103c201827304ee06041de8b99016e33d21dec2e306a6073414e810903de1f721b9c6fd20050d0e03f840f08060dcc1a18e7486e704b4098813f248e3d121a1c22708060f941f1837308061034805834306f6089c13386f90dfa439c6b5810f0f1207e487086490e5a49dc4de4343844e100c1f283e306860dce2f8886710da20ec25b90028687100c023840106f6089c03f83e50dfa35ac08787890312079c0f787b10f6e3e9c446884910c61f5c2f782730a4a091405380930617009c0e14075861621a428881f724ba01fc207840306f60d0c75f8075025a04c47a08f4a80eb100c6b8805b021e06243da886d0f1601d403881f903de00e401f90ed1f5642741cf84530a9e0ee21a1c1f7081e100c73a822703ee4974434826707220dec20183e5077a04c41a1814d02ce3d3c37c85f119ea218c087888d0f62) (q (ReplayFast.packedGroup 6 0x3f6421288230f22376ca3ac03b28e704f4043545fa8be4862a38d1f52479517e2018ddb28be51be01d91fea8db100ca35d23d28d302e42125467812a0ee42678610a8cb4b5c3c25463892212d2a30c6b50b894d0e308860b0dc24d0aa2fc54f0a8e3d94a2ec22f1fbd516e2a392f6a8b301442a783b8a8af17742ed845108961a02a2ad2d71041514e0a8945188125136a2684248f471e8c415544f8f4e2082a26c821226e475aa25c151013151264108422a88f00f49b2888501731e344154017802e02e43bc542da85a0f0aa22cf231d2e509484254438e1e13429c8c555272151062aa929ca87f217c095543d902e2092a1dd1fb010d50e693f84baa86f107c27f54358bde49f44425433a65649a2898c5ef22620222a18c88523f60222a17c49107d550b62c8914687a30e8428d8517006e0f441e78417240d4fbe1d093eea85712940bb54298376038a95dc03f2575509e2ec863ca74b134c26b85090dc21c5434f86a3274a039a8edc03f081e475c8ed83aca84b059c41d542387de029494452c780964b1a9f9c6a727e5508605d82dc8f7f0eb440788110f7e1e340d1941f801e01caa0ec00d0f51506e1ea9250a8330f748bc5417862a1bb41ff54158de6183aa09c10701c945068a081a2a82300f49d6540f808a50228a8d1510345503601b80cb038d502e01f9409888e501e9e887f9075550163c68072a743115c22780dd268a4e82a01c5170d01500625184a127b14ffe0ed8190a7fb12449e853fb80c2103c04c5245807e0eac9228070a7f317a425b5245887e49129fbc15b1097104c030845f09ca212c9fac7a326f14b1e05e8343258e02529f9c1bb23354f4e08793d2a7e31cbc31b53ef883249b29f6c12926d6049a9f5c2e50d814fa616b8262a7cf135426986a10dc21a029f2c6eb06d61ce29f1c36902514f864248700a7bf207c40c53dd8f6a060a9edc4a9094e4f6629f85510d014f5e97a93790f4620fa9eac15123ad4f4e02a9382a7a3111c25a53cf83ba147c0c853cd89121e9a9e5c10308ed20be1d5882f09054f2634f855aa78f10443d353c5a68e02329e1c36706294d3e09e934ea783097412f82dca77f11349a253bd814e05ae0b593bb82da0b729dcc439191d4ede0a68506a76b05149d9c0bd02514ec601d93afa75248f29d6d23d00b64b16205845f25894d7e073816326bd4eae1ff81290dda0c529d4c7870f2249e2235c46b08794e9624c804d006202fc0e282bb01964d1426993a509ad4e9e05f846908794e9628486e10e294e8e2a79218a74307042df860a834b02d400980e7055a06929cfc10703054e760d78036a73702d4922539982aa125408d539780ca019c16e539580a212a425392b107714ab620692aca3bb05948ee536f817a4dbc94453938252059442f5391846a07029c7d34507fd4dbe094816526dd4e360e7919510e1324e24881510236324c0c1538b889e4ac23d6c49102a21eb408d534f87364d3a9c4c02703894e1e934914ca70b1cbc28948a1914248f29a9c3a126a54e0e0ad93792703060c9bfc30d0f414df63c2913726f1435e0a290d6a6f701b416e53798826056c04c5377874a4c729bac061081e05440979139813244e404353738e22115426b53718bb24536041914ca6df217c26b536d89ae04a49b5c36910bd4da69958680a6cf155497c536583ea451a9b1c04f08a64d8607080e701ee4d7e17b8110a54f043c953535d808614a49add347010d4d6629292d4912f106444b53578a8e45e29aac239009202529a9c5d925494d461108088a65b1a74996534f888e222a9a6c0df0d5203829a5c5650b314d2602182210a5a02249a3d1cd07594d162ee93438bb61a029a0c0df01c21aa48cd533f878609142b2863aa67b1bcc259533b88be0f0299cd1ab0d0217741ff53378a8e486299ac52507594cce1cf83fea66319ec239532f83ce01ca8f0c5d90832190c8f0531988264c62996c2f90d994cae05f843ca65300c40e153278aaa218a8e5c3c3239644ea074c19f055a038e074801d01c54c9691a88a1244944be007912e8bf714fc2a883b12356135c2fd83fea647129c34053219142022298fc857108214d298ec60910d31c4438491ab10d21a0298dc36710bd4be62ec823525f14c660ae80988fcf155490c45d78fce175a53fc45f14fd4c5e3858680a62b1c3c30453138f3a1e4404553118de61822987c78f01194c36028855507714c2e2b283c2a6130dac375873ea38315148e053078a2e1612982c7510e2d4c0e1f8860aa603216415f52ff886611ca97ec1e701ba070297dc5d925f3191c30552f78bb2190c305411f8922047a97ac48b09694bce3cc8086a5e314b41d652ef83320eb2976c81307854bae32885490c154ba6272884710314b9e2a8860f0d420ee2972c6a10e2d4b8e4098784a5c319442a3860aa5bf183c26783b8a5bb00fc8bf92baa5b7011c07352d981fa040401b52d7a26e02623d6c7ad0f42026296ac6f30be54b4e37b85f4a5a315e41e5514d883a4532967c6a50ab54b36292843f07714b2e37b85f0a5934aac1d652c781c21a9c0dd82f723354b163c28813078114f60c6853ca5870ec407252c1877a215a95fc25706294af620d8069048a029a95dc44707554ae60c58036a56f124408e489f889e1a023fac7f5113d4ad62f892b387d212da958c5430aae) (ReplayFast.packedGroup 6 0xdfc25f906d01f20d7417e8a28897f54e4386869f0e221a8c26684bf0d42486407a906d06fe19b433280f90a220f641ef82fd0742105c2d7835d143627fc51888c303360ffc7cb804d27490d7609d81311c220d0c79840f58d2e1c3434f87110d4654e426684bf0d061bcc3509219020e199c07a80f90a220f641ef82fd09b60e8420b85af15fe28b45a080fb078a13bc08885c525120b7c18b8a2b085a20a4412882b106647d486e874d030e0624357835d146631d46a48f232a3604540a78059236e2b9a519c4bf099a1a8c38886a10cda199409d8131066a36ec508807f008e0a441ff93a5047928ae83e8c9d19323d2c8c78131145628c451d89f7144628cc221835d029e1b740e78a378a2a450a516cb0f20fa35c401f8b110f6647d43d480551d7e50947a58131146e28ac23d8a2c9623061c0c4814d02624a247a54b0f882e1bcc2168829105620cc86e874d030e1c7c9db4aff87060dfc8178fd71a9200fc2168823104a1e448fa87a900aa3a5ca2280a91c062bbe09794ce8b9b02e403b45c380d2106c1e6430188324b4207ac66b0d2e1c3434f87110d4654e426686a1020e199c07a80f905fa0c047c58a290b8604ec0988b1515de173471f83431eb92bbe577832506762bfc55b831705220d0c05945c3820e352458d8b15161e11ec8438b110b9a172410b83c90b86225c32d4f8b87060dfc6a4902f2a8e170e01f8291085a070441188251f1620248fa83ad00ee066c0cc8aa8860354e4180837f1fad0c0638686970d421c4426684bf01f20bf43358a2916362c3c23d8b11041e13bc944907d02623d2a17ec2fd071d085e07d8c8e81f30b4c161811081eb1a5c386869f0d421a8c2668669060214148b782d701ee03e407a80e7008e013410b821104fe0a5c2e191170b1644840555117879a105c28845af8b5e14148b79116aa8f1734a739086aa8b10248fe554380aa1024a34d46900e14e2600c9388aa830f0ca1e8426aa7f0534890553d851e0e42a9dc031038954e63868711204d223e207888eaa6f05748eb553583ce01daa99c22b01191c4e26486a10e2554c627983710e79399ea988e5d1cce14a47345531aa6214b42988ed2aa633a942958ea281b30a641c840c981b2032401b49dd88e62772a97d2b1154b01441dc4335866a0cec1948ae694232a945538a0d06362842553caa5063e0c945534ab584622ad2a96c235296554ae02a946500e554a61188fdcaa4f15e431d826100d22abe23983d2954b283c5528331155d2af66f48ab584563dca556d527157a2ab418d8ab4aa4f549c5578327154d549e19083331549549611382231ec92c5658d8b150b2a29d2964c03f2592546aa91c1f513c154861fa83fb2a3f03e407a8036aa3b53e41d6551b807e01c2a8cc0430111545e204809aa40b102402a920501354b6e15282ab25b5307601f803d18395456298852b1c1d229689a913708262292a89c5290759544632294b2aa1f14e48d5535b80864d6aa86c061296d542e07f8036aa130fe41f786492a0f15d431d55058afe0f4aa81c6b90d6e1902a80cdd10a6238fa381c6d523261c0c4248898a9ff2cc44eb847f166d53f6204809c950714ac541442b880a10aaa7dc409084d53e69018426a9ef07e40f88d14a9eb0fe43228608a7d71a249f551d180864742a79c3f907de53c635c86b70c6d53be01e94ed80aa01caa75c135011544ce03583ce969f013406f4b4b87ea0fec167806f243921de899887693bb27745a4cb49169e11f45a54b49890211fc5a454e98b461d6aa10c04d01c603841529420a9cf2a1c59f8595168d53962e884070f4d4b5e02a92d70f1d13a60a6845b09d1513ea278428a9c7124425b54e1891610141f554df892204cc9e854dd80c20f0aa6dc04328e553668ae84baa437486c04654d78ff212e2a6ac05b0781534e22394d1884a480c1d554cf8086021aa66c1bf038616c443954cb8e7a1cdc16186670d9953260f0858483b700dc90e81db05b91b8637086e307fd531e1ad8722a98b163c43654c38032009c0e35131808214ac8985175873245d2a60c35f062d52fe34684b10e05464e36a87228ea71d4c1b7863123252d06333866b09da11cc169873a967b18ac39e4a89967a2a24542858f15052cf65a085950b262cf25a0cb450b222d02a5ec4052977108c8e484e2a30745948c1917f29730f944128426a96f1024a5ac4270f46026aa59c5d90c1952c636f873aa2b7122c25b48158f261e448bf915b102a0eb2a57c499083a0ffaa20c051288152b6020822f011152ae32384210c7552a62038426a24f1cbc89354a780b6529695694a3a87a2212a50c2330129527e09e949da8761092a4dc5cf0de618329c6c7a710c217c2317c3f10c5e13f41b88738902b016c3c3881500e201cc1e182ed27194dde2ec937707fd52663e287dea7c74f8c94454978a2a0434420c1ff108214d2a4ad36d024d524e24c9436a9230fe4305484190821f0aa47c3f909a5517ea2f8d1ca91b113c9a2545fa8be0f62a45c04702920252a44c7a30849521e2ee85db290b115c44f54678ca2012c11b854728cd517e1ee945f1faa3f5c7df946d007a51fc7b25483894a52060a19288a8ff012c2a7820b077208cc0e080dd012951f60a6947b862a04aaa3cd4690f51517ea2f83d8a8ef47f4a3a545f9fae0f747ea840328be)))) (q (q (ReplayFast.packedGroup 6 0x8401a81beab971a9c8cd55c98cce19d42af55c78a221352ae2c6bb02060b72a30c6b928c155261799548a95715e4a5555c38a5a56aa94dc4112535570609d935aab7f010cad68884a55f0eb48a8d203085518661f286189b7701148a84671846236ea1e8c67107a11eb609987ac992704cc6494c9980fa4aba566c40b1599206e207881a954f104c64c4335866a2a9a898c22f22614b1e963835cab7b00fc3d4522180f248820bac2e502e9552e8b4954aa41b103c90654eb846253aa5a5c2cd169552ae12d94aaab77011497855b9807a4bc2975c23525d556de29095a4aabb0b94aae472586a21c92a6ec40f29b932762c88c9caa0b1064a8248718b2221c2946d28d075956d63ae8766ab67012c1d9453d8bbe14f2903c6bb240d46fe34c91beab631aec1e955af893e16baad6d203075956ae1d695a9a40652a2ad3c48b09c9569637685e2ab471fa42734619891618648e4c42b2392139a151c6a70ab1047e151829f023d44f689e8636a233145c2d29118ab43010c8d3c40929a51dfe2a791a6854310241cc807b05460a8402a803f084e1dfc415559f80960252acec145249d566e24e93d8aa37016ca8d55998806291aacbc52d26b556562a481c2ab270c143665445885247eca225591882e0ffaac7d4e5289156360638036a5bb4b743c9524da5724932ac5c45b0909562602a9378ab0f014c3d45585827a21f283dc3a320f54df602a937d0f514db60a480bd093e4db4a405583807e534aa0ac4b70b9e5052ac0c2390c1d55fe1f18424aafb050ca12557b8b1a0f72936c69b0d9112f61cf844b097a49b2abcc40328dd55de31d83f106e21784abac4f30e754a76027929caae7016c99d5571896a1014515d15d145555be8fe9278aadb07d401e907ca2a345441d65405817a04aa9e3c41301311fd6a0288108dbb10cc238463f89164f1a31cc5d10bdd0d5e1ab86dd061e1fd439143f18c7e0fc431c4175aaba05d49f5556b817a049295cc3a100da4ae299dc40b2675327e3c48c9eaad31a1c2ca956785de1b02ab2c07f010202aaab1c1cd03fd558634782b0aabf16f48b9555d8d120abaaadc2f32ab31a8c8cd545d9eca51746ed5557899a1c62aaac6970d91471e8e382b0a8cb020ca3255538db647aaaa8c36f0e791c963a286d50e49553e1b38316aa9b0d9c31e554b805a006caa3d32d22e6071296bc40925ae49e2a96c6472a591a7634e9546aa930d8c1c7554785f21b3aa9cc2f90d3a466aa9bc40f15fd530639d86368f9b1e943e6824ca8cb0d9c5b4421787420e8c10b5445827a022aa21d48321594d460209350a85b15f48c853f581124ede3c893a5904652a29bdc069006d4d9610f8ad2a67f104ca9b52f7a1ba41da979c3f70c814ba60b280bd27554b8e1bd813f20ed4b461bd8188a58302e4216506d80b641b444252a5832200da311c0691052188c43783e90c39476620386fb084646de93f84b6a2df0fdc01b41fd857e1f140fe405d80ba055c04c515fa8ca01c28a3c4c901cd0c2e00c830aa22f009c2ae83cea10f00f49b250858a2e160a83ec40900aa109c836c0b900e540be1a691769f17016c8a392e325593d0609f92609d2f457c045459b8aa6150434045978d7a21cc2cd859703ce14940e04623883620a4410886f0fd2139c271814d08b6029c1e982450aca188a701c407080a42ba6ddc6fd0ba2486a64ec1cf0ae714542b94c9982b654aa63ac42100d215fc1e74b41807e208c41088251012204c8fa942d07592c7608795429637154c2a091aa962b1764a5787dd07fd2c46a7c9512961f152411c92f695ff018489b8813267e026a569c37b04ed206e906806127ea206a566c05b08be4ba41e04abd892204cc08d4ab3827e122c9234a4f807e0eaa524c5150a52174c960886c8bef0fe42fb84d6948f016c1e14a3b8de617b2519c1ef00e508a61148088946300ec09e93ae945b040c2394a258a92184250ec4b713f74bcc41f45cd821e173421649e9a3b2021a4e5c4990a12510a431c3d510c52726035937a897f2894517831b14390d7602583b881eb0d74388869f097e1a5c34f86a10e221a8ca9c80f506ba1c344fd837f0d0627244e5953d1646120458e49cb8d2e1a7c35087110d4654e407a835d0e1a27ec34189c9139605244e78abc93cb00c400f80e4939f01347a081c693972b4c2408acc939327944f489cf13920dfc4e949c985ca0e44a9e82830526099c4e589cd1392065c0e68595145927ee4fd810702924864708812d097e0dfc0c487b10f22021c01d8d5693f7041c25f812d06fe06243d8830d0f22209ca67842d029238a225fc12d243205248368e03299e1e44411842d1fad0d7607a95390d461c44350869f0e1a038c08384d30932127c90c835d14624214791815513f604bc70184bf030e0c34413842b1fad12fe6a484bf1fad28c6351866713f628c41bf8af12a7a5304555832915d128c63338331064a0cec5188b0101f20c5a518d53d29822aca509ca292a7a284a4fdc6a10d2e19ac5278a47041e11ec524435da0da42b4798835d06fe055451789fb06c60bf2516c1ff29320aca515c8270849230e098813b1b751e6e1b18173058e0e3a07ac6a30d42133407a80e28b5f0e8495244bf870605ec81780a91d2e015420491d70f36546a07ac4cd2a721a8c38886a10d3e1c3490c80f520da) (ReplayFast.packedGroup 6 0x1fdcb3b953f2cfe10b44118829104a20ac92f91f3101248548fa90dd2d065a1495d83e11fb15a160249684ad0f089c5695685880e0e64b42958f2ce23bdc7ea8143017a016c9225685807e48f47fb5683904647cc92f90152ce23f82b3fd67f08595a060c68522acff54fcb3b87f7007e0e644118821104a20ac8f9880923ea4374527843f2c0e59fc2e8948b043a17c4379966f0912539400587a887c30dec200824507c159fe024806901020e8490e924d1e0e3f84b3ec131021e4b42b03c03f2cfe1744a45936d043a17c4b0386f32cde126491e967cacff598c7ff553facee1fdc216967f007e208c40492bb10524854a9f8fd8acff10b4b24d663007e208c4148821101248543f48a4f22ca10fcb24953f08423f6c7ea8fdd26da101403485791dee0f4c22d84e4ac9320ac86e8829242a208c8f980812c9254fe1bd953f0801592624c967f0de63f54a4596490b5d59fe24c84d709a204b4284810f10ea0622b3ecff92c723beab24c21d2c9159e610e948aacef1fdcb3b9678acf7116cb2cc10f2cb159e6b3c842cac5758ac7a056799046202495d9012acef1fdc21688231056202486e8a4f087e3f7c1bd936d021e0624b35c1311e095976201805b148e01ccb17c1eb0ae157ee0988188aa7f091441590dd104a47d408787a9030e4ece029953e87c344540a683e08fef2dfc3fb4d6780fa59723fbc7f71a5652e46814d2f8af20f4a3fbcd2b0fee10b469784071a5934be69788231ace000cafd91f307320fac2448d2529c21244b1782271a8a4ecc677562f8be21bf468e56278ba217c26b3d66b1a5f20ac86e8829242a34bc20384051ace352c6c28401048a44540a681672c4e33fa697c8211026208c8f983992c5e00040018d1d044e57ec2f883eb0de61be42448d2f029213542848d272676579c6908ceb2ceb0e8420d92e8ac5f208c40491f310420e641d5843f1a3a089cafd8d2d0be205249b686f309ae33ac244807d29c957ee2e88d2c8fef10b46958823105220ac92f921521ba1fdc20184051a42349cafd8d251a3a04fc92455fbac4a0e840408499295e34742f08401062a0914afd91152c5e33aa3fbc82323e6497c3fb8d251a3a59c611386fd256b04fc95a566d9a4e509467547f7acda2df40028829242a208c4048421074e0e64040948b1a3a08741bd840115a609140f396710b9e1fdc21f8455089a0ea42948d290a7a46ac34085af07fe19841ec96738722250a3fbd48b043a347441187ab23e61fdc9b685f519d61bcc098966f273212646935671a916087468e8b7d104647cc21083990bde17c48b187f70df234a422a844d1a5e198429e86808de31cd4378566d90524854411880907320eac1d6843f1a3a089c1bd840115a609140f387f72cd7534c69247f78a4a347441187f700924db40a48ceb00fa04c4b3585e7068e0ab4b3681c4acd720ac86e882323e617c41f586f3091259aab37c14909ad59b601880e6acd7135c0c2814d2242024c18553b382ce520298fc143276515c628a931f0ae1221eab48859110d59a62778510accf0ef442b8870accb00fca38d4712951598e01f946ca8e351c44125413816a504ab30c71b0edd4eee9e091210af64eeab2fd15d27f9597624894e4acb7116407253e985a64fa2314c1c5006a0ffc31986290b895966223882e82eb0ccc0ba56338a6258cab2bc4471f8d5956022853104464a32b29c2a505520712b28c403080a4112b27c5d11f9d593615582a501c9592e0028abcac93173c2f85647808a534ab22c8852407480cadd5643a2b259068bf8825110958fe22f84e4ac7b1744af34401844e1002976c403110a2c44410800125d958ee40992acac730554b135637808a14b4b1ad5d5075952e68ac80450a62088c8bf94b9251958ce2e8928cac63040c0b9562f829a589ab16c50d16694a5620385d1252a4452b15c273257b053495e5629806206fab13c13124c158960b6962384be4452926c081028a567405e80e702c6059492655f7883657da3ebc2270fad58869038036ac371244b0d561f831220dc25d538d8ba24e32b0ed6130be9586e09984b4a32347740519190ab1f01f4248958eac33539441041c9840a072264cc42919322082b0bc1472c2b127c26b457b8af64642272c155092a1392b09d61304ed487e55986fd243d584e8f987d08ef31fbc3bc5611817a050c07055e780fa579ab07c4a5280958369f383feaad7050cab5560b870609dab04c13b0309581e91e8fd4a9571764a5552e9893e4ba29dac49f27694e761bf8184837b06f49ce5329803a4ca2b02c209056a0702b01c053265e0c2a5f5c0850f122faab00c22b1ed557fea02814aabfb124409b84b6abf7059c8908025025557e61fc860cabef1ae435d806907a557d630885f70c1d41fe096813b17d6509483f51cd811a47341d555f38922122c67c55f1880e101487d4d67880e100c6b355ef8d720f4aaf6c40d29a957ae2018b4180b62d029c9c653083e096c2ec9238a51302f49c99288abd31014af3c4950f4d54d64e781c1020e54d2af2c2970381578e3288a24abc3016c95655df8922122c7a3557faafe12daaeec2ab054e04a25a7c0fd01ee2d3aaedc41f02ce09e4053532389524c8aaecc1672b39575e1d595d5a40610b2ae9c3f90c1d5746411842aa5d30204ace814525d1573e1ef83ceab9b)) (q (ReplayFast.packedGroup 6 0x5b0e99681c4ad83208c8f99626ad7f1ad435b8774ad7b10248ff45cb8caa10642bc85cb22665ac410356bb845e340a2e5c6550b955ae6991812aad6f4fd4696477390be43443b94671828219c2b5ac44720055ace02a94b68b9710642bc88970b9644cc03686c705ba5ac612c873107e15a36021968c902b102c40a5369a3564da2b57c06907991ca609781550e515ab637b84b6a39b010c26884d5087e04b48e656ab8d5e1ac430e56a99a4e59946755615828a5852b53d5f719055a96ad495baad4747ec93c40e9801e03a2b50c08501655a7eace8f36ad3b0534b04569b880a48028b1c5d122c55a663e281fead2f4014b328efc985b02ec616435f86be217ab4ac1f91f155a4e8ee911493d304bc4f496928bab0e940c680368927175424987a6ad2704bc9cc56918d3e1582b28c4072ca15a3e2039200ad1b100c40a568585e60b72b3dc405221959de22394d72575599620895e6acaf18c431a85c4aca3174430f564f887e293a3fbc7f70855512615a80e29acf359c2039448ac7b10aca1e933aaa37089c37e85f4a42f15a42cc51c78dfa04e425b454d904a10aa109c1d5042501d603a854d016546068e387f08a9b15347e24dbb875a46042f9454d8a9a348c8048dbb200a3f5c1bd810f1d96400a6ddd0051fae0dec023803f0292485c3c3878b0f56202418683ab087e4db46dd8efca9f310840349606a42f043c8028fd706f600fc90b8efd2b3a4db40a6843f030e35941d5541f8dfa587a90bc131242d4eee0a6959ca73710cc10780de9b7705540988dbb27313b2e559813f1d95485e0aa8071030200343d887ab273136ee9cd81808a9b1534abe8efc8a9b348c804854d1b763daa2a6cd230a9a485c406830d2cfa3f5a922c5a307a5485e95d9002946b284c3c5454d9a463f5c1bd81310a9a2034509c30d20ed1536a45821d02921264804841f1a4600fc1d39165075610fc26985090722284c8038a3507b2196c034854d2c0d40c62e8840d07d536ee01f91590a62088c0f788111b761e34a0f502d82661244a054fcf8ed60e4278ac45f12b53c2e22f847112b53bd61b2873c8c5301349264075816601d43148ef5080e3f3a77ac0752c7a3bd42138823101245647b14ef580ea58f431493bb0092346c1cc8081084e208c41088251dea497c40491f5149e10fc81885d11e1602f40a18343248a4b6c15a800b00b6539424494810252059418a866f23ba025495c821d2086411490f902c9e17174490b8d671e2a2acc7855217a0aa579c7895031a0b6417c55990309deb58f403a86291a364eec0248399104620848f98809149e10fca7c85d11dea051c24f8095242e135a77ac5d123e65a2424494e500fa3bd2a7cc8231012293c21f88210732417c9b68f192c9e579a9ddd3bb2ca2346a9ddcd1b084a126420f8081104647cc4048a4f087e4eec1d0968ca777208c4048a4f087e47ccb3190490ba25a228cac03f162118a603a963d2cca18a48ca8069007e10841d3951b27761014b03845b021e20bc21f8447008e4f9c82a53bb807e0e9cb03845b29f24abc21585311046208440487e9149e139421f8ee126da4eeaa7cd4f91f01546e03a963d2cca18a48ca8069007e10841d3951b2ca2101482a967b2c0d594601f9690aa370124b3280752c7a18a48ca8069007e10841d3960708b6043c417843f27cf05248b65195aca2184c9f38425007e2c44411880922b246547bd53e7aca2184c0c984252ca200fc5888fc3232b00fc4118809075a20948fa88211026016c523951b00e61b1643881cf021a4652314d6652c7a01d431486c500d200fc21083a72c0e116cb3f810f2cae20ba9ddd159149e111c7bf46c5885a208cb42880922b23dea314d66500ea5a3cb3b454d81020e84a5785df00d2012490e95f708d212649f7846f2c4a10840e4854d27760adc36281c10c52445404984ef27cd5a3e0348421074e581cb47842d1046202495d8fc6ad1f11a4237845b00d2012404083a1243a57dc24c93ef007e043c417843f2d1e1a7cb375691a9a63f1ab47c04902920aec07380e3006214140e25677acca01d4b318fc2accb01d468d54d9a9b22032a7cd4f922b159763768318ac93055424a84e6a92f15bca4b563d80ea3f32b03c3cd07a615e41ef553f8b020f4aa5cc4472bad30b605e81728fef208c40492ba80eb1fdca5c95f7185a01d421695f72a7e208c92f91f32ce230d2a9fd663190501d63fb94b92bee30b403a84271046209441591f3101247d486e8a4f087e54fc3099606aa7f57dc03a84272cc659246484c2d807e3234a9f8c2d03de41b2a9fc03f03265994442882310422094af58809102647d452783ad0d225972a5cc7f72a7e58f4b3b842d1046202495d94b91ed9198e3f584310cc55a1641291f52d0700fc91e5677885a20948fa96771046202495d8fb2ac7b10b43fb9683297254fc1cc8081104620848f98809149e459421f968500d2106cb478f71008e05249b6916d07a615e47b78f751dbe1014b1e516da40e039c07082f722d95a3e1d084992d1b0ffc2e79688ad170dec20092bd030d5a26a45966f242f087490b56858fee20948fa9683297254fc01f923d1ed15a0ea9f87f7085a00fc41188250f7620248fa8a4f087e3dcc0f7807700e6041c007948b02920874074567f847a522a0cfd41f033d59de0f79286aa7f) (q (ReplayFast.packedGroup 6 0x1e4c348881323ea5784523922500e215bc2b6810d2e7221029decfd7007e016c206839b04ce064c9de85e51bc204ec44594cf26b61e3c3c98691102647d4af08a47244a525c03853bd9bc2060480448a19142372a5e8d1fb04162f420edc41f009a58140e1830b2652062c0ed93bcae730e9cb9c55d1a9c25742b60c6fd2d82108aba5c167014d50de2528167286d5cf6329973cae931e0c4268536ae8f1bcc25d5745881a5d0e01d946aae83149451d573f8dc21a02acdc49b2b3515362a69572ae7b1c3c308573b84fe029ab9cc0a911433f9c6918fd71bc2011409d88a1299d5cde2528167024d5cd60b3960e9f1700f47c557339bb61bf46f156ad892204ccb564f8b83ea3e2ab97c03d2e5d5cc637e84baae5f48f4117932091370de444d572d8a5618e2a99c1352a655cae09780870f225742a99c0412a655ca643085eea66315740c8933107a55c9e28c85e30cce156a5a2c6bf1689153640b854cae4b101c8ff800129495c8e7b3822f1bb95c862958b3eae3f19dc38a57019fa608ac7b35633880e08742928423108b49f431c41db8102095c0ed484388be055427284950262210c42287ab102e5c0408d55a9ab5245625dbc0452c652eae5d58ba905b92ed65db8bb505b95c7620384051c795c6e0988e00955f03dc9a046738cfe19cc55744c7898e183ab8cc45f077d57d602187911012021c1d683ab025a57d28e6c4990a124732811d02311095c5e09e907ea39b1c3c8e6571589de11cab89cffd045e3da2b88c44d017e0382b87c13d025e33da5a3cb471686164c543570d817a020c24f959d10f64ed49b98369089a217c9d593450c1a135432984f10a21570e021822b2b86352ab85c6a508b219ec2af4f23825e04ec7915709a85604a2b83c41522bd5c16104820305b9228e0a888a31579420e09d813d2105352609d8d48ae07060480955f58a4a10fcafa5601ac023f5ab80c00d26755bfe0ed81df05b95bf668e822b1a055bee0a0887cadf3143c56156f78df6456ab7ad3b52b3a0da418a885f0bba1822b79c40323f95bc6a9c80e2addf0fe426b56eb880e3b42948c52525215b9e0c08d2aad671bec25d569f8826457ab4bc12f09bd4a1e0cc9286ad1b14949575685a9224fb4308566d90221e343d456538e0e1a02a94c42b1cc9524e3289302a85b00c400f80e0a6d70d9431e4aff881e107457f535daa7203928b3c25522cd49560a68124a3f70a9415481bea3a345fc41294faa2cf096416e5023a3f6536a627c13b027a350a626d1450d9a1a6c26b4c45809a594c013806524a921eeace93b526d658523dbc2a52d09137e3db80868303137c0c096b710f51dee0f381c089bf060426f90068303137c0c080431a5214a4a89917f104a53ec957935d025a04bcb368cd28303137c622902322ce21ec133968f00860224b468795061a1e4c8fa877b04ce3fec6278c4d1fba44540a68180a2eb01a410185812541459e26f8c45008621ecb5e8e7aa047137c622887b2d1e0914b598e7b04b6408a622c4df2a523106aea9164902b04bc78144dfa2ce348c8b396e52dd645d426f82670b1a010c0448c41188a445480288151fe9137eb7296eb22ce31048ba8c45222a0e6403c804301121e3c2e8861310a21e9c3ca830d0f2647d48e8966500f218fc4098fd7285a57b426f96eca85b5a7c85b51d1808648f485c4c4580860e6412d900b04b602243c780790ba24014622863f2b3a400a8bad6e522ce5bac620804301121e4c8fa841f285a5b94b7596ef22ce010c8ba852501121e4c8fa8c411886311c7eb813b04ae094c10587970ff6474491e8ff52d6a09e40e09605055a0b74b73846f201a1424a494c45a0161744b4b4c41829a16341338fd7008602243ca830d0f2647d43bd8c41188a0602b77c77b22ce3daa40ac0431029060609d810f2b7a4a1c0c0805700b20b9c1bb87e0addb04ec94156eba2ce5ade1188fd6ac0f04bc77e524f90261e3a8c8d1ad010d459e92791672322100c6905191adc648028b3d24f2dca010c1d3841b2bee01a43bd96b704b6192c2bc91212c0e0fc4081837109f6459c0b984730cfe081cb719175011214943c885c510461b1c21591911a215ade02196e32d6d493e927804324820222a16d587014d15ee033857aa49f08c492796631fa9493eb76820b04620874b7283a7083657dc034924f285a4454b75864b0af20a6cb0383f122ce040c6198386add7099c2c680970776493c88a814d2dd608c47f0524f84b65bbc92080a324f251d4096812f202a493c78356ef8776082c10e80970b1a099c02194a92dd6208c4148791101221bc93c83ad05060a1c0bd85250bd65b3c5958b2103821d7499656ed84621dec7b256eb8ef6010ca54882310522094415880910de47d486e83ad0f5201640879287030e0b9c0ff87c110aa1f242b99651069a092ab74d59d1dbd5b9e37c837f068d5b9604280aaadc708c468e56618cca19bc35b9660adc3050409a8f44a51b1744294928cadbf12ac1ff55ebabd62212b6ed65110de20a4a5456db845e3dd26ddc5311b755b662bc8301226618dc89e84730cee1ceab6bc9c908de0f4a8afc05522bd5b5635b83f0ada7122c25956d180f25866b0c94a8ad9f0a6c2e282450aca5942b66c031003e039ab65d59d1e995b261f484b2ad8f111c68756c589163512338c6712005) (ReplayFast.packedGroup 6 0x43c3d4844300ee016402b800b022e013490e8d12822f2eb46d481170fc1344e0f384070ba25aac1338dab03b62eb46e281310fc1076e20d95f70742344c88a824504ae09e4b28960503b61594b6b4d13829a060c0988dda8927165c56f8cb70b2e2b7c0fe94a9104220948fa8d490a1a124c7068e0b0916002c3d4800300125392005c00b00225392249c82b21ba209440e91f5105221bc41188091042163420385d104ce00fc52795a9075a10fc29285270a5e124c68990d729a636d286bc3a1010201a4026921d0416106cafb80bd257235bc88a888b14b60a0c12b827916422cd4b67960502fa16b416e89e701f60f4a6b7c0bd009a05348ee82b501ce0394096939e9a9352a46ee8825103a47d4414886f10462024410858d00d257dc1d084070ba2099c040803f149e56a41d6843f0a4e14bc249804d243a49346d58d13873220842e8807d2bd23792249c3991b9e2eb408795bd088601dc0058059092533ceaec8bafa9522e5e411879124f204ec0978f1a95bf2b7ca5488230f222e5c09d81811a7d2e5ea67808b046234fa56fc181080e109c411879124f204ec7e9459783fa165c7fa46718a4a4b5426845978ce2330420d95f70ba202047eb85970302353c5d78d6f15be48846b54adf972e0e84229921909324e9c292933315be1464433870d106235d41bf86f90d7e1d3a5d7c1811a9e0f54435928b19ea35ac37e95fd107e1e64a754597846204ec2e88d6d0b2e013c5d78d6b08a64864292840d19ea0054b944baf846204ec03c85d1156620d441f863f0f3200240464b8fa7ba01da5c2c069083657dc10182091709005689a9665002a4e625c5c13f2e6119c63388de0970b05acb9d4b45829a4a0a51dc279222921ae034841b07aa0f3c2bb857d2d5e11bc1d08081009e4874afb80bd02ce576c01b973b0322153c0ed4671807628ec43586709687043c24146719fae00ec3384b1780221ea2435c04f08a61034435470d89321424268870d2e7d21ae58b886b0f32581c0434b17a43214942e88adfad6e17ba51dc1811fcd275620d83a1010212940b3960f2b4a0ffa4e1c009010d222e14391148fcb15942c9958b07a51f1688a82870506270c0bd89d48ae752a4414882b21ba21bc0c192bd2ca1147628e8584892f0dc488a4117822e125c0c387e505ce5a62249c7a72d56124c3f288590f8a15cc0ff861d05de137424247e18312060c173834f0fc1165e0c08d4e881b02f4ace814526be435a1bbc525111507f605481fd06ee10341dd82671476165c65b8adf292e2c5ca54882310421e4440992ad0002313c0434b179af2362409e842510464a743c88555010e01046894adf877652a441188210f2247cc4098a851a4a04f40438001255a34a2542d28b2432149431c823128bd165e027840d0b2e32dc5638d2b0a8e19441dc8425087e113c22b88230f22497c542821d25c218443798adf189e021c02084bb1a1d2b7e328820b23f6123a563d4a910461e44b718a85989e022a430c489083e4cca2cbd2190a4a151c2a78597084a208c8f988611a5648642a796ba90c318e46954597999232d42e88423104647cc2f7822d1975086e37d837f0e9907f61bb81fd1a46347c65b90231a4907f61bb8a3b175e07f468f840d0c26086c03c886124b204ec6a395c31a0d086e65a96a5198d07f6026819307762ebc1ed8a3b06ee184c133859710c2087410d8ac7171e2e2c6aa8569110a2d0c410829705320a1c4098a85162e2b7c95681cd05ce0d3403181fc958f184c1dd804d043a086c1bb8181158e2d1403c840d1a8e2e145c4856912ca4964096812f2e1a33ba5a2c079081a04ec92c4ac780f210346a4925890c3103490097251aa9165e02683bb07b6184c65e8cc70ad2218410e821b16862b1c3298ccd295220a43be859716892b1e6638cbd25da3322430ccc70ad20eec3098861199208d410d8ac690c34a348b180012c7621825d7c61307760ddc51d8baf19e64edcb7e8cb6a76f0ddc51d840d276e543c9008d3eaa1f1034a38c13b28d747f404553b786ee32da9d8c5252a3937462a2950e99e71944026820b046a4bac5e8c5490bb6070c0c5858b19e52ebe5d78d2a9767060468f4baf975e34fc0c08cba975f2ebc1188cb6975f32dc09d93b7011528ee1bb8d228437086c842855d0385222e2e8943486ef02a420693b12e860dda2b7c5d129525b44411848923e628ec26b456d845e4fd21bbc88b276210341dd83770ada4a742aa8baf294e37422b6c04f0776099c2a3865124320ee41da843f089e115c2b6945f081a15bc5d7c03d28d515be6e68bb1175e109409f93451046182492f97468adb19442c6823504164bac5e8848fa8c24d121bbd3b1081a0ddc2128821102657846f3448d8ba204fc37e96c1096e17b425d822d091a123c348974886ef4ec4a38837688bb02f40a54377881a109441088132b3215b42b786b12bda20ac86e882323e6497c5d98de91bc6376c2e89733027e12dc2f684bb20ee118c22e848f0d220ddaa38c88b276248642a79471007a3702445c88b27625d146ee5739825e3caaa4bc3bb241d4ec66f08fd702764ec28a1c0bf01cd0dde1bc837722854ef61f784d6a44b4a2c90c854f07b9222e0549663111522863a78831104d222e01f83a700b610341cd82671fae4ef445081810276222ca67935b0f1e))))) (q (q (q (ReplayFast.packedGroup 6 0x208c3c891f308862a146af813d13865382221c0bb073b06046a640bb880e51dc05d81db9fee00ec20385d108a6486429284270ada208c3c891f324f217b409786f32c2a045e9128ee6817706047f24015817632dc05d801503b6165c08b83a7009e110c249839d0c41123600587a8873b52a4412881d23ea01a420d8573073a043c4ee439d880e1744a54882910de5aac41191f324be38c45e78e01091a0e74ac745738c3a37f408787890ae51886034804f092652a4412881d23ea106c6dc810f00ee1f942b987891b59124ea548825103a20a4437882323e601a420d83a10ba2184c04080bd02ce00dc88a855d048a0f4cb2897331bce116c08784850b1e17b2221c3a1010201a42cb81db002a02ec08b804f243a106cafb84070ba2179430984532432576424c93a70a4a4ccc2138519104620a4415870d23e621bc86e865722d217b431c86f3043a134426b812d09261f141e9846f2cd24454b9d824504a6095c14186210bc60b74333855b056a0c1c083818908861d147f147c5a2d64464983829b058a0b441c744939b5a1be46df411780d2106c2f28613022e27541ef94a9079e159441188090926187470591651c61045e034841b080e57641ef83cf0aca109c41188090926045c0878d130ae5045e8b28116892736bc8b28db8817700542cb80bb09262b1c3f08493880e174422992190932149421388230f2247cc31c85ed04621bcc26b812d24f2347205dcbb3080e17943099477030202ec4ea8f2b076f109c09796a281770604679401583b6165c20385d1076e124c05d8423198a208c410925f002a330c2b7cab319750056662804f08a6103465d8cb30262005205dc1db0b2e0edc249856f0a1a1f142b780bb087e52a441291f51046497c4108b111c5e2e2c6ff4b11962236d45598dac90d701a420d83a1010221aa05dc7c50ade52a4414886f009e02ea4eec7e500ed02ee034841b0742184c040814b22da0f4c2b2855d2ca200dc12280bf017644540b980f901c61a744ee47c58ade184ca54882b21ba013c034841b0742020405e80370aba0f4c3e294a9104a47d441191f324be101c58b8dcf1c5e37fc11696c0962f2c5c5d68e011773043c5d7c1f500ed2eb6559822d2e5a38c258bcdcd156637123e2c3a100d2013c04080bd006e487420d95f70bca17543e2844f08ae1a0423984a902060ffcadb812a8f8b0e84034804f010202f495c921d2bee4e546b79115111604ac12b885f2e662d622b7d4a9104a47d441191f31042013c2299219081a149431c856f0f8a2c446e7822d1bfd2c4620385d115bf12545d695e68f8b36b41168da88adf1744a54882323e6486429285ed0de618e4229882b21ba20841d0808100d2013c90e95f70cfa150c8d584d7025a36ac00a8dff021e110a249d5f70ba2124c65e8b6f198a331c1cc85290856208c41088092cca4564a8983a9196632d4001843f0c5253846614493880e184ca548823105220243be806908360f7c4a783cf009a15942498dc71c1e54540fa85988927179401f8b112a020eb21dbc5d1076e124ca54882310421e443e2850d0ade5c3c04380092d5115be30987c52952208c3c88821009e01e4034841b0742020405e80370aba0f4c2b7808700125394692848b1a4d257eb628d428f8b52a441191f31042013c2e8845324321034292863904623514677812f0029124e30983b7009e01a420d83a1080e0204a3b84930a1a52a4411879124f204bc2b783d30aba00dc05e8efe8adf04b4027916d089e462c239810311161f140bc8a5a892700ec2038453243214942138823104a1e448fa9279025a2c5c2b743b78c260edca5488230f2252b4249804d129f01a420d83a101020f7c435d6af222e5882257c20f07a5124e0c08d08876f101ca3b81811fd201a420d8407076e11341ef84272d5e0f3c41484730aca21bc0819294876f06042e88baf030257dc0a2849f2bba18a41db842b10461e44a568f66876f42ac8988f9483b701a420d859703b60f5494583cf0aca124c1db886b095e330c659861d8266101c2e8895f2b1e15cc0a6817d222a222c141894e895f01a420d83cf0aca5abc22d84070ba252a44148825105621bc40e90dd2ca218741229115029a13bc257895f021e12140c38b350e8e195471b495f82663262257d4a910564374412881d104236d4087818312be120c4ae84af29c90ede2cb81db00d2106c1ea83cf0aca5abc945804f295220a44379651048a4454081850d08e6113c1db859f1669124e1ea928b09262b1c3f0c4db080e51dca5488230f2241fc93c449387aa4a2c563806908360f541e785652d5e013ca54882310521e4443792792ca204b4122916d222a113c51641db8b2e07f456f8493196e101c2f286130fc252a4410882523ea27540ed8e0b1b5e1244ac78bad801600243d441dba95220a4437882b21ba20948fa8823101200fc8ac83ad0a4a043c95d80771b9a2f246da81e703b527560b3960f13aa445433a92be8fc3163420395d9022e2ef45dc8daf021e10944118825105647cc8fa90dd00ee1f845d68d13826237e25d6c183031215cc0a9814f05ce32740e793008fc357646d785d10c7217b46fc844382620cdc0c44117abb201a41d084070ba2099c040803f2b52109c411882910422094415880910de47d486e8a4f075a5aac29285270a5e) (ReplayFast.packedGroup 6 0x77428f858697ab05449fd4bd3a56617ca3b4c2ff0d321da436641758e9205d25e7c5a70d9246e433482c50b09288e2d8916894371ac428a96669423284411282211f0d2846815822b1ef10cd650883351446286418e8a1a94470cbc1918a22979b08ac7df4bc98bb6148a5dfd155255656ea5dec39f295d2eee2aa805103852ed63879510976704dc0434bad80aa05443d6800522bd2eae201947697530124a504ba780aa4f1a5cfc69b0d992e6ea51959897230104117913107ca47fa5c6c06908360f3a5b7c7ab0235023e16682c116de023c2a4821896fb10248ab4b77883a48e2154c235041615240e0408f85520a9411c9355011e071a5b9c1f920f92dbe15482a5009208e40df42ab81020aa415583a126f52c5e2ec94ae8887151c1ea83b485970b2c92e8442962348bc2164ac788062a168fe93509473151c30449d587c6501a165c2cb01260244206c2c1059e0a94155840c8e7f0a9c15581252bba027c1fa921c8597110c13380b113aa011c609873f13aa110c03f82a905560b2c01b805300d22df460e81ef00e647d4412888518790b2e16082cd0886099c4ea821116fa0b2c609821f18650b2e47581ef04ce0b2c160838b183227761bd890693ab1cfc2218267059a0b0415482a5009202c44ea81c7037e08642a489dc93ab099c11c89d493bb110c13380b113ab01d461c49c383f241b239fcc3308861cfc13382cb05820e2c02582cf054a0aac62982271386024c20649c38cf219b415382a5155a124c38d473f8b2e110c13382cb05820e2c619837b1826087c13382cd058208445be81ef054e0a945308093231d165e02582391509124e229856c888730bc2cb849308851c3603f839f00964872221cbe32dca110a310c03b2d79110e563913708861cfc20486211736015438691d68c431cfc4ee844313aa050c39f89dd181e2ddc4e18c0500960b0416794fb1046497c60081110c422e2a4eac9d516ee28e44e18c049473303460786790cda0a9c152959f051e1c6c60086fd027e289c510831b1471110e22189dd8e7e277420494890812475c5b7473f88121cfc5888bc913d327a45634b1182a210240239453173604cc24889e90f5e20d40c184b5020e188256fd137158f2084a7d47c582a2513239fc73f08870b0416782a50556052422144938b2e0b3416582c1059e1f142498bb5158e2f8a566d54501152b1e097815125ae2df24f4d137226a228a249c7c50b2e124a4eec14d054e0aac5d38ba902b604ac2528bcc93ab0b2c16782a705560494a1595dc89270a9c24993b517fd124e4ee89d517c62dbc5cd840929f604f441188210f2244dc043808b000200e4020821d26f202640a6849313d22a1615482a50aaa071a4f4c2a717f6583c61349dd93aa27a44ee8bc914bf00ec58e49dd88120a9ca28947713b927a65f38bdd17da2e9c1cf9477080e10145fa937117dd27765d4814d02b6583c5e649d5859a0b2c16082cf176a2f8cad08c488f8b30bc2cb82a7055608dc3e28be328a62ffca28814324a91c369bc814d0e19270e01f8bdd29f6550c0238823020e2024b27964c8f8b2dcc204948b173653ec4118821008e1eac89b80951146050c5bb4493854e0aac0a6815102b630142498c7a8e1b0a9c1558c0d0926329a310c43f2c99165e04082a90556165c310870d073e1f1403487e1809e00da3e2c2a70f8a2e7c5b78b912e6a100c5bb812f009e0b041678111084a5934411843f08a6497ca318b9a8f8b013c16682cb05820b3c15382a505561f142018789179a5cd45d581112c9a037c21f8453025a2f24212849125011f161cf8081009e487402982a7177e321401d97352d2e301a3c4c4032e851c363108597185e30e43868b7d2cc630f2386c2a70e1a4ed404082cb059e1cfc0c0878904b644540b9849926a6314a3c4cc570742020415482ab00d200dc026968f182608ac619473f859a0b2c16082cf17691c3616682cb05820b3c153870d17922f345b78bbb2e6a40b45d5470d854e1c345c68c7b18f25cd409e9475180a1e54248915d096a10fc16082cf054a04440a580e28e1b0a9c3868b9f17365cd409e94db16ee597c3ca470dab0a0a9c6539735181a19ce0978657a48249e2310c0a9185d165e61785970152188416582cf09b605cc5ff8b7d092a055426f8bc90cae2b345df465789b619e4165867f059e106c034888b222a096c13c82830e7e2f5400a8bd30cae2f6438784730ce618443b785b70b85195e3908a5e89bf00ec4f4812f001a137a310c0a916fa101416682cb05820b3ca3b8bb48b2f2df461785971892101416682cb05820b3ca3b80a91769187612d84210bb2191c31d4597854e4ed22b9c827085515b60a492da892712940954443808e103608880de83b74d0c3888610817701a420d83a101025abc1e792070afa4a9203cc545267100560fe8597002a01e46ef85d10176076c2068d5f24423502206c40704ce109c93e8a8483b702ec203947703b50e760978f3881770e74203947703024234aec83b71e4d01e600a859703fa01e465f8e190856208c92f80bb1c0e103470b8ab31bf51036215882523ea208441191f3080e174422992190a4a17b4379961515be36c205dccbf0856208c404925f104217441cc95a9149e59946e4843f1b6201346fd8ab3081a385a03cc5d104ce01e405d8d610856)) (q (ReplayFast.packedGroup 6 0x101c6d343938a4a0e4aae1c4cb08b156be2648458ab4b08dc9814aa783ea2a9aad0c20b03815646a9b878eab1b44dc9ea558b8a4a001aa9fc0690836573aa93c41b00d2170c2d483d2a6031644980551594ee2a643a2874916bd29b63a1895684031a1410087430f8e2224ab34a698c0a1d0c4aa42a7854e0a94534832714d9544e1658c42a3bf13ec1b881030e7619dc23c47fd8ffa00641ea83010bc20ecc1da8433253d286601f80550812109ca5b954320fa20840e682ed226e286404c87c119270d6407687e2875f154464943938086477c1d7428586c20a141c9430f86a60c3aa87c3b30abd45be6f18fc704423db21cec39d1c2d382eb9c8e0a965f2cbc51f4cb99f8e088c7b643fd87fa45ba52ac3fb07ea00da529d7231fdd282e65c8df503ea370a1aac3f70c1d0c461aa8310918f231c4648036940f281c5058a54940f294c502858f140d294e2c9859514a54bce1f692f2aa0319dc38d420185de073410054ef8a1a28faa75c23d01295386a708131027636aaa70cddb29b704bc77b48c391863f7aa50d4a1294704fc7ef4b2f965e12c459c54a19fbe04c47aa548980ea02c2a34cfd3027e3fa21b1c36302e5518e03684192a7d51360998e46a873202c7eb4b67851e522a40ac8152e3636e25b2c2311fdd2a7654e8f210266420254ec13f02623d4a52bc4d70a251ede35b83650f6d282e52b859114151fbeb84812483af2a745b38b6481af035cac641d383ae074a132c1d5014609923e5c7ef0f9550aea6483d29097056c245884aa82f17841ff54038086500aa06d1a700024a82a03c83f21ba060aa01c13d13a94fae917952ea7c7115ca9753e1847a567a9eed3d924314f2e20e93c4a78f105c9e2c499073e01fc0a4921908a63064269966f0a121b8492b53b982ba51429dbc15b2d3d4eae89e94b0a68f00fc9a39234a74f1b248b486970c11499ea3a813d24cd4e7e204815115bf2b7c04c539583620bd20e9c1d3006d4e3e373873693ab111c4ea94d2a58f126438789cb09aa10fc96341a18c9e06829bdc04302824f128a9c0810842454a440d43908491f460a884270f464fea0d3c68927d64f84440419f807a1f443e987bb23ea067a0d0c1a1268a1c2c2a286108343182c30685450a72594a003c1a7000e0682946d35f1efe4a34687535fa6be415c0f78d78a6bf07c40fa8d369087102c421533d88ae0d725b5c66716d5146e28d81909b772bec18d8b2497a713bc9e54b638cf619d425549f1a4be47cc5e949e3808a36ea290c035032219ec33a85212dbd19a633d866908b1277e4f889df08f6278a54fc0f709e605ca54ecb63153a163c54f4b638b2a164c5b143c9a40e00dc1e4810508ed4c060cd8f70a5df2da418a80bd09524592649c39f28024e3a3dac1331926054400281830f6a4a9a976c4a529024c7c0b49416a5af113c22b934293d310244f452d5a7f61e8c44252c7825a21e295fc041045e47fa95ec5d9083a4cca95cc43f2e8d4ace0999284a55b010cb9545fb87de17ea8cbc0932de133ce01d93ac908b2114a544b6d80b633ca576c25f22411406a768787101256e227fc4ff0a02128c39c4a218b2a066c0ba4a19839a09a48cb42f585ea556219dc63522d50ca61948323067a0cec5134329865228641a08aec86530cac1948a2095cf0cf41958ae696530c7419b832f15d90db61b68b2916da2cb2952c2c505ae0442950d3790f4610aa5c7c10f171d452601e9148a5034a0494ac1ef251b07e47b852819a8e07c4683436d8e3e0db262bc74718ad1cfe041873ea4df08845e6525984064a822bdc2050af5495604195aea49b050c9634dfd8a8237f291cc0bd27c548be25093a6a43b08d4af140ff81fe4ee264dc2cb1935472e20c9526949314bc524516581064eaa2fdc39f0bf5188e2088622a2c70134a0641a5800a06928abc6e707fd45068d694cea26704b49e951318466522a7d6c40329123eb288cc0bd028612940a68126a22f0534a404c3380c21cbc20e863d0c6e09142b291ca8f4f10246194011882601ec89b87a700224de286bca2b0969431e214907f887e4a02816c0432861228e41188a310413ce69018426946700f45194f278aaa2c3c94e4e198472522a703c1f90b9901e629c80788ff30eb43fc84b69bff012c2214dfd831a36fe2bf8bc89b6b10cc9a24db1815201d26d7c1ef29dd36b60f785cc9adf0f542e54d61807e47d48bf92ef29d9352601e8b1c9a8b00f48a094ec9a271ff400c844299e7100ca344cbf8472182a65ed13d04c1329e31b913d0fb932660278442959745a49369262958344cc97f4abf957e2b2c23d8ac0990b4cb406f4c7b8e3e138a3a5c6bf0e9531e6248815d10951ce6318836f0e710a0614090c686db2ca45b68c7884cb0db41324b6d8e8e2db263cc74316552db63a48b6c98af1d0c5924c53aa0214a42968dd284270a041094c4988a64db2319c63303c2147261ec13f25e930e605e936298671094a1e920c984f14941ae4c1d86fe062260cc35d2b3e181c26b4c0f86ba182421f933c981b00fc58e4c07894a020c1d0959091471eac89b88a2980b515c9994c01889e10f25ffc5d10fad2fee25084a307f2107439786452a22182c31b870b28052fd695d803f00aa59b25f7c07f2b662fb69378bbc97cf10a4411925f23e659c25f1d40126652f7601f83ac97b3) (q (ReplayFast.packedGroup 6 0x1c47e8837b0f2a0c3401483ed2d3a029a038c39f214208047168043194632941d090c107ee0fd4010802f07da00cc0fe8d7521ea016c1d583ad030201c412d843f0a4a43cc083829101ca18249bb919f284d0806100900c86f3024c49a88c5282e0c949ca8924867f0fd401988c5067e5a8c4aa42739fc60dec7e84201873e00841008fd104e6599c054888704023f4405483a10c4a3adc673803f2c820de2312c3a10c4a35a401f91d106f1189620482011fa209cc11b80212cce59041bc803f2916050c6bf8d01114622121bcc2011fa209cc11b83a10bca0fdc1d2839f075a0eac292869125f6182c32882970532160c1ed8fe31212250c479896506f206640e785150b222102139c2011fa20e7c054827317521894443c143110d18967f182011fa209cc5d4823301520e8446f88ad0c4a050ca7d840911463d0cb318d008c4b04b476d8eb70c4a22140a188231caa497ca7148df84023f448988272915b0e8401a8021220a432c6bf8403007e4654880820b2c824cd40e148879ab63aa4a298f3484e73f8c7bb83a104e60e7c1ec890884e708047e882910126235c1008fd1052209e4147827321a225441f683f70c7a02a41cf83a102fe05ec44390971ab63e6c7548403007a457a443c8ad110e436c96a8eda915b3e9496a8e6c910f56a481442739fc608047e880a907ea00cc8138273012604a444388ad118a04c478448ad863e0c8418d88db117e55648f482f7117605f4455488780660fd409483a1126a2304098817b1e864b5472a4273804202544438905126a0cdc139893e910f008404a890301a622b48d988df110e488e911831d0642244a911c907065625528d9d1b302fa241c195955712a9240e481890706462492481c31d0636240a46fc8df063a2382456c8af063a22b28d9c17d1291409ea9e829900420254139893b1fc646cc4898f77a04e08b47bb51b38656243a443c7192ab2051c8f4427382921c62100d76d2ede099c100865f0cb6184c1398fe290e31ae416a82d90d6e488a139c26706f60e444a191b30b7e16a42dd894b11e225344a9888710e108061338fe307220dec1008273118a04fc80b427384024004201976f084e2084409882324be099c1c88fe306f6250c1fb8093120e09cc4aa860f067a14942d989252a3a21cc069800112a622bc23f83c084e704b43798143202e538c7844201a002100cbb7842710524854411880904ce0e447f1814906f6250c1fa839f00420e8404a88c5043a1814569827312aa135ca0b833f087e43444928a4f2e664cb41eb895712a61634100576f84ce3f8c1c8837b12a140061d090009927324c3e081feade75bcca67576d873e3fcabb5c22b1fc55da61d0839f07ad5d9e4ad821711615d9634f8558aec711f445c5417918a24d419689548373107c04084a3282d06ae0d581b9006d4f7e9ef8482944f0c6c1998a26aec33dc4117822d1c015d7e041849f26a55c7e335971ea4c3102c030815b01324dfc93056f7827e5bdabaec03f255d5d6ea4d8822aeb311cc6038c8eaeaf5c943ad8636aeab1ae435a8b46aea7102c523475f8ebe57a2ba8c4a10b355d3e251859aae9b40fc1238ea6ae933f8c1128fd0ae8b50041da430187aa0c02965d1f324be1bdcb6492caae871b7c34b87510e295cfe26792e4a97f1d0c36a94be8ec71d8c17982849247248c3a48920aac703dc1b884f302e6468c9da850ea9331a3c0cb82af2932558ab8ac1032e2948ee303923aae73133c546556384d2558aab0c76b2a794e5e4e483d2a27f4e5c05348d5a27e558245ec8bd117e066c46a5733808a5342b98c32d1fc55cb635c81e105b95ca62d983d6ae4b18dc0f0863cae471554305571b97b2161c1d28036ae1f1764321863688eb113422a8474848f091c7f84a0d864e2832b86c5d11ffd5c262ec842129e241ec8d59152ade30fec8a956dfa9b25bbab68c49d0dc2135ab67cb5716b21d2459051fda2d249b41dc4229a3fa08a21c9c43f0725583622591ab2c190f2e35d86b90795566eacd95d2ad8b10fc24356c1844247fa5b0c823043a57d25afcb5f16c21d2459356bd8c8e52cab40c57f2d015aee8d5844b24d24ccab5bc2c7058605da1fdc49b07f60fbc03c5401a8024af2b57c333125d5aa601f951cad474fb48c64a6d847254e48688a6d12a55a7e1f485ec8967122c37b84b28f7f00fc3df5699808e050cb4bd667016159c616882c3043159b629296348ff3183430586f30a4a1fe2516c4f7145959a60e8861b10d92b7e2048adea937497c1f5949b096d599e11b8094a8ab10248d3842500025152b2fc48b289d594e01e946caca312940935571891655c2b27c2231f7d59361ef8c74ac7710dc27a84aaac4311a41e954d987f24dcc9df52c78a124b1a6b0c0551ac21e7ca8b4ac9959206cc543406d80da16041e744c58842131291fc6fd2576111ca6c44c589961314267923e8a0307d42805615846e522a990c0412642421a25ec45109794b5e2aa92d726195236350948c875f013c1dc922f075d1b8e37193ecac0f0f7c2e155fd853a0d3c89f95e2abdb1d44a5855e985fe1b2aaf3c3650fb9578e3478333055d57869499538aa171a6cac94105820a542aaeed38f23761832ae7d3550aaa4c34a2b84cf2b0150f621f8c26877f117c1f483e50ae6211c2718615085650f41df4da78812) (ReplayFast.packedGroup 6 0x9a43c08355073e0de47e9890306fe24d21bcc071073e0de2181c30322890de67e9837f06f10d561cf823b1422214c1aa890712220bd43a3891521a224144818fd2840b09a410682050a921e0409b8071074a0e7c01a802100520fb41d088b5016608e4587808f038e162ca4591a9016219bc36f80a702d6143c4c3891b1276264a45ec37f070640aa45ac54907ee18242df85bd05110d561fb860d0b6a0d52429c3f70b7a16e43054781826e0e423b1c47b12891b2e3a4898e8a6722e43a488ae871b14cc429878105610a5623d894684d322f4109c1370b1a0a5436588b5125a18143008213074a0e7c01a8021074226844cc89110b06470c31688fd038624840cc82691ef1084e365892d0c021814a8982950b1a04dc1fb83a5006a008401783ed07420e342ca82130d6e1b7c43491a9038e1d8c47cc62b0b051d8e10a88f884271804302807112fe1d1c4ba899511f2084c979865c84270bec01a80210ec6071c1094995874a0e842c382c522f925fe1d283a1134a470c4804975874a0e844a691c311e10e363008071074a0e844ca85830b0e18ac16282d1133a0e343a3894a925b0e842c683a5052a1b2c45a892d12ea160c3158071073e0f5c46f4975873e0e844d08595132a5ca44b2492d916a1b2c14a858d026e01c449689a10d9a268c47c874305f647b44d2492d874a0e842c183a50742470c31588fd11fe1d0c48048b58b1a0e941d088b50b0e0b148dc490d91fe1d1448048b58b1a21cc3658295073e00d4010892d116a181430091a10d2e070c48688f90ebe065c6c9894c916b163414a8071134622d44d2874522f6253245ac2950b1a0e8c1d08987152249b445a897508fa25fc736c4ed08e11b2e2c68295074a0e844cf8587058a1b2c7364295852a16341fb93a71db53cae2c888fa9db70a54736c9a70d7e01c272ac6b70dbe41ea6ebc9530b1e252a14ac2950b1a375cbb48ba49c430b84af14dd7aabe0a542c6839f0742375c2c883d712c5375e2c6839f07420f5c4794d93865e3e1a14ac603052a16346ba839f0742364c1ed8d909b2701c435f88fc9b23164c4b642958c0201c48df8d910b1a5da414a4d918b1a01c4bb488de9423284468ccdf91bde087c6e3429592da25bc3a482951285237e4b6896f0e8625c22b4c923122d04de68c813711be15a23fdc7fb11fd15a645e839f07423f942b48ff09a330e8409b83a511be160c68c4d75874a0e7c01a8021299a1a642af4d19873e0e841eb8964974b258c2c7896c9277186c7f846cb87ee46f436586990c11237e09b864715991b3636689a2917b0e7c7f647fb91e21d2447e46cd93421d244a6434787b60a264a1896d0e9225ba09bc65100e204dc16482d50d6a1adc4d789a70e8e0e3c4a84137826e19441fb92eb00e20e7c1a382371bf20a2414789ad13ba2544a9c96ae85130e7c09b8347046e37e41fb92eb1b8e544c32883a5005e0fb4434860700e2265c14489510d9a269c3a389af0dbe43448d488bd125d1b36a9c8697125e41ec37288bc85130a24aad88fb033624ba1a3d5130ca20fdc97583a30c1618348e086e5068e243c49d831d06462544aad892e868f099c1d0945f12d104de09b8201873e3f4a09bc39f07ee4bac09b8f9107ee4bac1cf83a11f1e100c100946f1a1108061cf9700826f01c41f69513074a0fdc01786cd10d208ac020865125d6243c1bf80890f2a0c343cb87fb0de602143038137068e0d14b0482ad0612053410046cd8ca20fdc975860d0c12151446f8071004200cc5d285b72a721b34182935d01be132c4b04ba5851e27764d689a70e92254246fc513131922f618d893a915b26bc3a389a6910f26bc3a289ac8c4b16dc4b4420187ea0e7caff88c51ece0a2445e413787ea0e7c019812d04024fb483481371e3508061fa839f006604b40a0813527da3caa038c39f1fe618940388d75200101c6443820100e219440594071aa26221c1fb80710c161524292860d11be0e9401783ed13ba2e9468c88692ed622b24eec8df00860fdc038860b0a4a0eb4408878d247a4002443c201110e333472090012bd638b2443c9dd110d35d687996631b2127764ee8acdaed225a24eed7690c4a40044ee91112dca191c0fe911293bb0e843129001074a2774323858312ca15a487a95eb1b25277687995eb1b2122b67f1937b1afd18961cf8ff3115a060431248ad8c4a01c4100839f006a008470988ad0a4a14a42988e412552375a456c39f0402384c666803f075a20443c6839f0402384c80096831999221eba48fd100e23f8c1c889dc80e308740388201110e0e844568eb708123884a388fe2915b01c44438201043a3f8c1cf88ad1c263aa409d8acc915b22b446f4ca38d46071246fc2011bd922b609d96f2910f01c444382011fc604ec059821d01161e3c40983f7073e0fb41d08291115a425c6ad81fd2b3242d42b29296915b022c3c9917f00860eb40c0852501161e44411879522ba0fdc1d088ad204655fc98890da915b0b2c46f9663174a22b246fc3f7074a00bc1f683a1192a436c98e90ca915b0fdc1d2802f07da364498e8d7e910f0804038839f0742384c71096631999189610080b280e3080471696e5043a0804716839f2142010c7f1813b011a1e4c8fa917f00e23f441bd8797242a49ec10e82011c5a0e7c8508043027602343c991f522fe)))) (q (q (ReplayFast.packedGroup 6 0x19e445588cb00e208041bc84cb0d56084c4ee83a507461d243a38933136a467449f831b073e3e1c0cd819d11fe214c4894679847e22ac46584cd099e19e2429c28d117919e64b9898f090211ec459821712f917061be903a8607264c3a3898e847f08fc2e088ab1196133418188f48b8308fc34b88ab119613341218201005e170433c87148b831a5c35a839f20f61b94494819b1f0e0c6c49c423f847e25bc21889ac847f090c10085c110a600bc1cf8fef048617ac4558431047e2422429c39f125e0ccc0cd8f868b8323e4aaf843111e5090e46588ab005e090c1d2839f099a5a444c24243840201c4121899b0e92265c4cc853792c610c61cf83a10b760f5a121c071073e00bc1ca821307190806109802f00e20e941cf8201048615841ca869f10a5090e46588ab0426252c121890112a9090e017839f1fde080446588ab042601c437c85eb120e10c44a989490996251412188f11f0e066c49280d3090222ba121c201115600bc1214431842600bc1cf85371fde01c437c82010862557c4784431873e10c47c3453784262542218c19b2a722492100c21311fa252c0c988a7119622ac0178071073e0e5c1d0890312aa1a2c46d8fef0df21bd42f585e720ce31b463789070402254c4a484cb128a17040d888f10b2a41ac218894d0b52250a218c5150a6e21347eb8783080610c4a2745c19296064c1d2803500420e8449281c52aba16ac3ef894d109e163c28a85368403240c46d88fd11960fd401a80210402134434d932d23c60712100c21311fa232c45580210066132c2e088730401170601a80210b825b0a46dc21311fa01c44ee8905265a236a482c0350042551a481c8cb1156084c48048fd919622ac10988fd120313344a448fd842600bc038885312aa0e7c7f786f9074a41ac2ac86990d7e254a2e0c5c11285236e03880350042214c4a185c10389232e46d88ca91f323ec475d17112d123761d183a11cd9236e038802f073e3fbc37b8fe8919700bc38c88ca91af02a4752434780e226c43a389b5073e084c4ee8913119a234c491826b1f820e7c1d0820b068d234e1b7863105012336489819300e226c43a389b50d6e0bac356821313ba544c4c8802f074a0e7c01a8021074623fc0e181bf04de1a9c2ac907b233a16342cf86d3127e1b3414f834b2446073c0ff87c10fda1f8c8f5830f0ad2053c318953111d1232e2898990832f0e941cf8197033224cc4cd88c18d4e158232dc02f0c620a1c32d423f812608fa45fc9dd07060dfc1488fbe91771a6c22c48ab9156144c46948ab8426231403883f5073e00a41f68033116a22ac46c874711a6237446b86b70ea644a436f9513014e049c45d907b22461a8c46088bf06363c6c0a88e8e9157234c10988c5116a56d445584c911960fd41d183a1189a0b1c647847d119922d603883f5004200cc46d84d70e922364a858c8485e711f44c042138722036410983a5073e0e84a9e88f9123e0a4c47d88eb05e60e3c1688365116a26bc2c5893b133d23ae487839f11d624bc0cb8f6691f30a0c1c848ef806a008434f8ca291db495c2e247138e26039a475c20b2b9922d61fb83ed0f030d849b5476789e61442349c6a101cd16e627991a284d30e941d088f88427036456641379bba2d947e9402f8f021d9c349802f03ce0e7c09b890704d2084c7e9821f1ecd084e01a80212b2904de10981370165091e1d283a10c5a446a109c69312a21a4c0178071048e084c49242478c06252c3028239073e066c1238f8684271a4c30289550c06252c3458239005e084c038839f074254e453685b9126a0a7c36d8949116a0dc4279835523be2cf43098643128e253450d909108ca42aa45ac93507ea0e7c01988e10256024ca0b88c5115b045478d4767873e1d9a429c9430d9616dc4ee438d8d960e32349c39f0d261d9e09b8fc08d9716cc2d882888d270e0c038462593221d144c9438d8c4a27721bcc6cb13210816010803301c9080654880e4805f081410086970d6a0fdc1d2839f00420e8c01783ed006645149968767058221a4b2d420190a608141008269042617941fb83a5073e0e8c1d088ad06f21d4c88e836f0c161714a58931b272a0e344c684ed130211ec17a8976871b26644d0893d12621454170831b0d260e321bcc07104d2214c4568379116a23f42df896c916b1d1c48085bf12e10de61fb860b06f2269a456c853040a01c430088ad040a09a4429813700e20e7c1d186b70dbe47041c18c5890a71e0413488f112a216fc4a142f58d4256ba102c78104d201c417a82048cdf26cc3a289b0840b1e0413480710ff623ec2dd88f284031e04134813700e20e7c01483ed040223c4476866f121a23ec47a86432a620812337c20111f601c409b82690f020804478866f073e00d4302860111d657847e9832f11dd19be47688f1073e00a41f687fb11fa1d1c47a890111f644a43218205814e08122dcc95312ae29a44a843798e921d1c4da8605135d0da603886cb0e921d14a9889b286ab01c44aa89530e86255ca98894884031e04134807104020bd617a833f93ba16fc14442f587ee16f42dc8608848f25540499417067e29b449242059ce2091c7e0420180e204dc1348781074a0e7c01483ed07420814868885f06d2029c100837f12a2245c4ab86430b565d3430d894c840b081417a8071026e) (q (ReplayFast.packedGroup 6 0xe844b285ab11e5055e038874911b2055c0ce893c83630a4404980ae833b43441464157833a01c41ba87490db60c840d8853302ae0b84069893082af01c41bc8375051a08044ee81570396244413d8212839701c4146837513ba234c3fd826f050e3efa0abc243053e239c1a7837513ba0e941d08569047e2444135830f0fe21fcc3e78157039607442c586cc82af1e940ab824a8487239c1a7828d06ea2774309862b0c621b342b481d1047e2444135830f0f96093211fc2910427024c05941b1853e0dd4038874906f20a34100819d11ce0d3c4ee82e901da06c43d282130c5618c436681d10ad1084e0e5807113ba0e941d0858b0d9a07440e785690ff60dbc140420180e227741d283a10d621acc36689830c56162c27682d10e7906c60388749033a239c190834f0fe246620cec071051a0de41ba89dd06e20da42798b3d0c621b342b481d106e213cc03887490b7224f4190829f06d218c456d83a123be2cf45a88983033a558c03887492ec625e20cec0d501ba22e44e8893101de23520bdc0710e9206740bd817f117105ee0968071033a0de414682a30e92065c0bd88e6833b04b40108033033a542c99680e6833b04b401080331909065e1b88a9e82530dc4aba40e188fa256a017c0e1005e065c09680210066039ca8580de81c34cb4017c19700e20804070802f036208fc1bc893d063e00cc09683f502520e7c1d0819d20ce2f4c279898308be3f6a0d8c23f005e01c43a480e10626084c1cf83a113ba09a436681b10b1e266cb948288836300bc0cb8201127e0c7c189839f20d500be0708033032e04b41fa820102520c4c109802f00e20e941cf83a112a624d4356829f047e27744aa94171fde09a434286f50d9a252419f88e106aa0dc48ef84f30c2618c44a3873b0ad2199c0e885591296375c28a886d212242ac42b846507790386109807101c2254c4ab874312aa090c0d8821301c2090c4a9807112ae1d0c4aa8303032e04b40108033228d090e038821301c2254c4ab874304862552070c071032e0804189839f01c21d1c4a0831f0d7e41aa070c071051a084c1818197025a00bc010803301c21c62100c197025a084c0178071004200cc1a383030992080414644c980e2084c1a38303032e04b401780210066254c4ab874312aa080637282010e250c0e1818948868f084c03883a5074646741a384c906f22522264c197025a00bc010803304021a4a1a3c197025a0a8c8914313832e04b41098071047e0c4c4a989550e86255c4a482a32246065c0968213047e0c4c4aa807112a61d0c4ab802f073e3fbc37c894905460cfc3b388e0867f24d41cf88ac8627065c0968071047e0de414682a32246065c0968071047e0de414682a3042627741cf819d2a62192c45e419d873e0c4c3a4893d033a239a189c39f127e067447442a387ea00cc09485b9024d0a3633787490e8e26d211fc23f048700bc1008197006604b41fa8129073e3be41cf81311fa508fe0cb812d042601c4010803301ce1a840d884c912920c0c35b86df2a2641ea0d8c197025a008401980e70d420e7c1d18458833b0c7c45640e18992039c03881970426254c0ce84c9005e08040968021006606c407042018d460c4a0d8c2f70d4604b41fa839f006604a449e831f23363c6c45e8ba9025e37e20cec12d004200cc18186b70dbe544c83d86a12389065e1098071073e22ac4658201032e06740d8823f0486133418186b70dbe544c83d88ef041622f2121c0350042277419f86cb038908fe0d8819d032e064c1008213005e01c41d2839f047e1564333869f13ba3fbc1218931136219bc37c86f51c421ce43ec89230fda0c3c868893c848700bc1cf8071033a084c11f83a50ab21a7c4ee8201032e1d248d78346847f06c40ce81970402232c455821300e20e941cf803500420e840e281c7238608fc3a4828d13ba1b34121899a851b0e941d091c3073e13344c2898d130e090e146858f0b8241aa11fc19d119622ac11f84cd131d08fe0cb8021036200d40e2819d038e084c017807113ba0a3432f41b1833a080446588ab042600bc038839f048627747f781b10ff6167c11f87490df219bc13486cd054626642c8906a85470e941cf82a2847f01c40ce8213005e22ac4658201048606c44ee8197073e08fc466459f836201c4100819d005e22ac4658243042627740cb839f006a00842cf86a70cb506c6017839f00e2067445588cb0402090c7f78197036a06c41a38749133217ac488459f8b1a00bc1cf8071033a084c45588cb0402090c4ee8fef032e064c1d283a30ff60b9c33c81bb0b3e233436687490dea073c3378911233a09bc49e81ff0f821fb4895467993ba0e7c01a80210cb7070c11fc291117906760cb802f006a008411f819d2d860e361d2839f0d3216c42ac419d919622ac0ce84cd1319067611f8197042600bc03883a5073e00d4010932d038a1a640ce423faabe23aa0cec38d0ab1065e0ce9539033a080446588ab042600bc038839f047e1d243a3824313ba22fc4da89130cb6248c1358fc1052e23fc0cb8f668487090c038423f833a080446588ab005e01c411f8243899a1a8c8d88302847f01c4017839f1fde26c437c8fd2833b0804109802f00e20e7c121823f0cf227747f7819d136224c42f586f912223e1c0cd88530ff5067611f82430a4a) (ReplayFast.packedGroup 6 0x84479817512da544c03880eb12de00a44a1874712e2395435082f482eb1d94aaf40e181d61d0434283a5073e0e8c44c8849036225643528459230a12b42f286fe80670d4436a80eb0e820e8c1d0872500661c8a01ac3510daa0bac07587410d7a0e8c1d08963174a0bc443f885523ce59a43928723123200ce26d861308e2090c4ad84e111c500a63b0829707210086070896d0042099c014803312de1d8403896730e8e09b44b88753123100ce070896d12c60e8c1d080eb0e821dac3ac9569128625c443f826d10aa479c48c8725048e136c4b284711e2a3272014c2ff12de03ac34287410ed61d644a1897104da09bc36a835112322424123860312ca0b842c989272ace0ccc0d3817510fe59548f385d10e450086070896d05de00d4010802900660b8c17f896f01d61dac3ac894312e20c0c46382f5073e0e8c35295c286070d4436a80eb0e821a141d2839f06720e1440087ff1106212436094bf0e0216344ac85e523090bfea8987610d3e01c472a89710e8e03644a142e381c225b44b182ff06060b8c4b7430385de00d40108029006603ac3a0876b0eb255a44a18971111228841a88803124e0e1406e8339118d0bfe070896d05eb25640d8c47b09025d9a070c3a307421d940d880eb12de56d48a288b1058e323c07042f38dbe1a5c98242f18d0e163c36042e985920b541c542e3873e0e8c17a42e183760e941cf88c0857f01d484e42af858e0b5c10c42a587ea0e8c1f683a108e2323c081850285472e944b242958c36531a146c3f90c5d05ee167817a85130cc451342858b2e573a140c33715cd09ee205963e84cb010c1d6424d8a9e218a125c0472c21090e13f8264847f019c92c421784ba15ea109c6970ebd081621b8a2c80db106403640eb8de603aa100d4f31119072e2078c3283371064b6c41998936571a0cbc5d1149105f60338c4482f70b1cb6b41798d6a5982078c39b206103be09f939c81d7055c4b480d902fa03bc4a4851101de254c4a480eb124a0b9414e817b12ae13b4279894711c203c449a86db064e05e423f88ae81e303c407789530d5a01c44ee817b12ae0e941d186eb233a4f9439c86130c5615a4366835903a20afc42c94c508f6252c352894482f303bc0bd895712a62524276894709e605e406a876282f303bc470895301d62494172868f03322312075c17b01de255c99689531292066c4628201128e03ac27988e102f222bc06d876281d703bc1d183a502f6255c0e5919d126a0a7c99689530d0a01c44a4819b282e1adc152907b0da60a8c35689dd005e0814470835506e2065c0b886130c6218ac0b988af012e15a436680eb05e20d4c0e887eb0a1e45dc44984ad04ce1c142f28074840b03bc9968949033623141fa8179115e036c26b850e84030e8c0bd80ef12ae4cb44a4819b118a0e8427691df041e23840bc88ae839703bc996894903360fd43548a56833703bc0bd895701ba25144a988dd052906668c0831082f705ec038871f073e0e841ec88de82f705f40cc898d02f625dc99681cb12661a548bd87690b1a066c4b741cb833226340bd89770d1a05f48bd87690b1a25a40cdd1710b5a01c44d686af0daa24bc4cb88fb133e0a74171819b0a2a072c10b8981085e1e0c3ec884d055e1be429a41cb887e08120ccc2010a6e05f43688198836325840bd8958833305f417f917b0b1a169c2de896511e64cb4493819b05c6073c4b081990f8e07fc1338fce8333216cb348285123105f607789510862250a077c07101de1c7c3a2828d110e10c44b740ef80e203bc1ba828902af0e7c1d083d881df03bc0ab896f0b6e5da20abc0ef02ae26b20bdc0210066542c5cf81cb23f1055e07781570b7625ba0abc0ef136a055c4d1887312de45c4499899b006a008447f81c52601055e2d38268825316ec93640ef80e205ec0ab812901de18944c687390cce478c0cc40ef825205ec0ab824302fa06c4218824712e2237439c86670da61bacac991e311e625644b188b112b624dc4b282e7039e1a3407786b3085e0a7c1a58a36836305f403883a50742221c4bb899711ba447434689691302267c8b886b3085e3cac28a88fb265a24bc14e819b1c421f643ef8783109e1bd429a417d80e21a64ac98201110e25dc45b88dd05e504a60bd815700e205f40d88243042604a4443843112e104a61fb83ed074223742dc953102521b4c125823f234a080431d424b87da5da421885ad2aed08fe309896911e625644b1895b126e18ac346842f053e286c4b24213a2e225c4094866723c625a20d8c1b100e105f60bd815700e205f40d8c625131a557c0ccc1b103322614100c201042506c64c685bb12c1066629288f5006a00844398269038a24a4980898682fb05ec0ab817d2abe05ec0ab817d036208741098337086208fc2c685a70332247447b82e729324cb449541998d1617ac0cc4243873e0e8c34d81cb116a11620ccc8f31232259413582e7039a066428a8840847f05ec0be81b1043a055c109843110e6258c19b897111e62464493826905ce52642c88964842746fc2d88d7482fb055c0388887123e239446e89810d6603c410989970d32564c0be88b6842725a48b888fb265a0b9c0e6892f033657f20d8c17b02ae10c4464817b02ae10c401483ed014e06c448442018c060e320e5c39f0746132c45d419d874a))) (q (ReplayFast.packedGroup 6 0x3db47e38403084a20948fa91491a491c162ba8bc88e03100c3808f71008a534c80847018166100c38087052c8e598c6824705874e0f6438088851046497c20187050c9e1384b238713027e5b1cb0d8a41028633a2270c82523ea0e9c02d803f265e1382389d6631a0d1c16289839116261c0e1bd88748e031bfc38096631a6d1c06442882523ea452c69246ffacc6343a37ac48909164af482e86d51b011bae6a386fb1b191b9681d86d51aa91b8620e94f1229e0ffa36dc6f311011b5644280b922911b4e7b3882523ea452468f46d1827e5132366c13f026633ba365c24b06860bdcaac46c1a4be04cc248869b096e1b5c2eb46a38de6456a34dc07d285d1a5605f8c00835718ac2554021804206aa0dcc02103711a4e01096d08d23008496c468f80425bfa082c02102091a2e01092ec83a700840e946878042547a06bc02101ad1a160109152879300841e4467980424bba337c02126e119a60108b1680f3008403c41bd804206f232dc02125d11956010933881930084064462f80422c52315c0210dc1189601094ae8bf700848b245eb8042458a2e0c021270d16f6010914c857b008415e41b7804206da1ffc02107fd034601080d0806f008401b44598e5e14321d4c447075108ee11d860a87f70084321915307f61162052c02125d20294ace45b98806591a2dad4d7075116c643b93188a97051c061949488a311442a5835c8b574a2c26983dc8b4f43441f843ed847215541f645a5914a20820e5c5d90395167e37d91b729f5072e32281ca8b2f00848a983a5093612749ec94188b1f4f6494e457b8dde0c62262c64f262912f6010867d084202041da83b30a86131425e960c874b00842ec91530c86108403f8b17074a0fec2ba8609262a4eacb8744d38c964864a45928b0b4609e4b6a84d28ae31ae4b6a45698bb21944210861d29e215d41d244d38c96519c0a492192516114c13c854b0a76168c1f884d32356135c36f87550e29134e269948f2546541c8d54559846e516a29bd3850a0d14d61ee95b28a67113c1c641b18c3a516c2b2821d036114565cd81d120da550c1768c928a071cbcbab44fd82d644fa1cbc397243913ce07a871489c300fc41188211012204c1d6959907b24a4226ec14d09125202266c049046e1944975820b161e2f42264c10708ff522c22981492852486222cc23b292110c61be827687ef4a2c2298149243217ec60c43f5aa3a5344348857087db0d7421f959f0c1e04b4ba343eb80424becb5e808104b6108430e915328021b843ad93d905ae0b1416884a705450f9e05c842a877b050492343a58042176421080812de24c721d1d48d0c210e8633584aa873f10b41be9230872f108432185d90552096c11a820b0c7a0a6c36f875723510e360e181c1031a1aa43404379804202f43f0436f90621f520ecc1d90b4a1d6a1b4d59f01ba0d721aac5db266619a21a8c08309524fba1a7c6a507cd0d2e0a4948b00fe127c06f4347aa0a06420bbd2ab22b104061bf8131145d037e01080bd008e4c7c093923902ee5adc07b8101269a0af406f43118622395c7b58403084a208440983471dbe55f47b795731a050d1e0108f6b0806109441087e91046497c1888e5707360eec023807f182a304c03e8491026609ec1f593d1096a3dbc2e78f67087e107c1d9835d07fe128c250833fa53e0f72189c10f1e9e41da188cf6b25aa206c0a68151061f3dbca418ede86070c0c96a8f6a860705340a896e885ff05340ad96511edd0bd6030840f0f5a00149ba42f18042051424f80bd27da48e4ace804722ca1354a1184f12d6e2abc0bb41e3a87652a20eec02103ba078c01b42ef80421f748ab873a85d7100caa042e3a9ce1d6c5a342a382e644fa134d31317a9091e8f9863883674a5482e81f903ea3e020d8d599249e48d20cec0412e55055e14581b28043055c01040e1844e3e1a019c22d2c9d00be1138fd2805331f42cd402192d2008401782e312d20e941d080e10b5600a42c682a3006618040d8403381c225a40f380290b1a0e941d085ab054625b41758971033a0084017874112de1b544b0876b0066250a070c2ef005216344b48021005e1d041d088f312da36442ca896512c6091c1349085123225c4309864506b606c44b786d501c2464a177c969004200bc171c76512c109b609d8231011500a601482ef05e200841cf83a3074211c413682e307460e84238895b12d20084017839f0caa1924428842710420bd422f903284db25a4010802f12c21d843b2875904d90bd6010839f12d200bc3278fef11521d041cb89610ec21d943ac876b12de25b44b889430d0a13741a8837b29ca1c0a178c02900420e7c1d183a121363c2c84542ef805212b4286896084db1dac010802f0e8209b2175c96900420bac017402992d20084017802905d71d644b0402989b625a4010802f0e8200a43b087650ed609b64b8896f12da250c342826c85c73c5484842e185061dba152d0d51da6441c3d390ec852b00fcaa1426d85d61b0444a872483ab075431d4243858e49d20d8c3a5073e5d920d3c267291105d667e8d7b13d2338a075ce2b03fa3852010c157004101c61658c20806b0dcc7eb402987ea0fb415284fc804325844b4802111e606740ba896d00521d043b587610eb2250c4b789710daa00d42da803381c20a5401989188053) (q (ReplayFast.packedGroup 6 0x5340f582a19f5a174420194a9105221bcb5595a9007e0a8428a48638bca1d8cad48e568b73590c2dc48598ba2100c214882323e603c42449688842300e410888591ee63524695485980722164108485b8292114c60c4859ac2a215e04b80b08f471e8c5ea45198bf22c4a108c2110a32594c69548559fbe312467e88431b06107c9e246e580fe4864945845307ba14ec372476383fa01d228cc21100fe39a47de81fd00ea3e5c21688211a2a204cab98fb7109e107c0a4921908a61464372c6930bc50b26372807484230b2410887632ca634a499b8d1e90a721549454763808a598c3b188850a4a208c40483ab087e1c3c0a496ef262a193c694483183de4d922fcc7031fa20dfc7df42118bf2522c4188237072208442888d1f10ae3f4469d8fbf10a634e242bc7031626215699b83dc90a70dfc2a3845f10a60d72108c2cb1a3e08444278cd2842308dc2fe941904220d72418c045074e08dc1ec8885104620241d5843f008e0524058883122da1444598845f1a4d20c624c966f0bfe213a2fcc05b2cc6522c11b85f907ba4a2c41845f9846e016c2fc9337007a016c9d6883d207117e699b88548423151c2fc821090ab08dc16581490162213c2ff96ef29b220f462d4831907a40ea164c2c91061214e36e8b1e909f01fc426c499083e0ffa418c2cb291608dc42682f110612136a458e570292126403f841f07fe2dec424c5ff2dbd0b267b89663266e3d9a108d45705920b64108946090831bccb0b483da58228ca418c885105643747b18f6f10073b7cb1c8f64832f08b437e813f13e100e601c81970ea51ffe5f38fdc8ff71bf4214882324be47cc95a47f394562aca3eac9e915be05343ea476b80c24b5495089e9029a4434a418f6089bb037cacf431182623f6a17fc061254243e44428821226e2f543b593fa832f065c26e831105fe340c6958d1f0806347411686fd027e53ec4408823087e309c4f847f18dfa012cad983b5087e149441e8b8a85ff5144a2996531dbe050c05e82fe8fc33b94a418f948fbf3bbca418fb68fab510c798431189ba0c443ea87df0fc11fb612d85708fd71bf492947e19a3602a466947df88062f9c68e47d589ba34ac188d65306211f3e21f8b8a8f97050c05e87c7a47217ea3d6d5b3087e586a3c1c41d29e648a23b5d1191ea91da694f86d386ba4cf444f43a386f657ea0cbc3a3110a208c4048197012e018495089e915be0534b3181eb22b205d4a418d82832f0e8c0cb84032c8e1b4a37fcce30dcb07f46c746d3910a20948fa88211026208c40482670da6184c68186c580b600fc5b6959900e61b141d646d3910a208c40486d303fa16e6b318d168a2b0184a548821296e44dc28a93fa832f0e8c44288231042209440991f50b72065c03092a113d22b7c0a6966303d73444a418ce8832f202403a8403073639646688e6917c22f7c02d803f16da293cacc8073075a041c21f844503d6065c125869b1c891b4e1cd8e6b19a239a46b3803f16da293c72281070dc90e8e37f888510462024b3191591af500e601c83a30da61d4e65b96531b811b4e20186d31ee20f74212882324be16e405486f52b6610fcb0d96530ea51bd6b298d548da708dc20186510da61bd402585472b3e0ee43b3c6110db704b421f86da8deb02a468f96530e911b4e3288403074e22141ec80a90da6591c37a46d3904a47d402d803f265e1b4a3b1c885008a56b23b0c12d046e100c1cd8ed51d2a5a64727807d09224764a4d86531dad1d7e75194532d323cba3acc9e90ea75a6467d47499cba27a4b4c8ee48e735a6466746f599a227a4b4c8ce88da7208c410880910260eb494883c2874700e41d18dcd2ca6330a1d1c2cb00fe08dc1d192fb0da63dc46548d79007a4eb4b3190f728024292369c2372d7a4bec34f8525059602a432385d900fe156429c87010da63e4c6a8941121451b4e37f80450e464abc37a888487470e8c87f81fd0da610b21d1c2370596194439c87491aa22e741d147498596594c32882371f2630941d1c04b0a8e4b841d183b88e7302a4391966325aa0544b4c8cf68e47598c66e4701883a18ac37046f5904620844049537075a10740228fb08da73b14410913717aa5a647a940398e0200e426e86d301651b9621f824a8da701fc20186d31ee20f7437286f52b66109421f8823104a497c8fa84b5027e3efc8a48d468da701fc2ec84030c861094411925f0da6012c2a38a39181e0ee43798489091610fc95e88810e2704fc7ed46d38da63de4b298d308da7100c369842489bb3db4b298d2480731c0438984dd0e2600e47b88df50daa331a01cc2cb0072594c65b4039996a37545d88dc31b8e016c442946d1f5a151cb1e88230072365c1dc8dcf24be020421f844f08ae107cb0d9345266612946d444dd89ba3dc4b298d2889bb137439196531a351c8e20184251046497c36986d50096151c1dc843f0e465a64abe8d1d187a349a391d61b19d5137620184251042204c411925f09ba3de4682804b0a8e55cc1dc8f81087e586c3918ee089bb100c212882b21ba208c92f86d30096151c1dc843f0e72341cb0d8ce9027e3d0426e84b48e73100c212882324be586c412881d23ea2084409810f2b3255cc03b84870aca079c35e85c50c9e1ce4b4c957d1edd1ce67718ef3027e5aca392cef11f721c8eabe96988e27) (ReplayFast.packedGroup 6 0x520c0ba44f38ed63b62269c1431e0d13361df8d790592404a1dfc4db00b60efcb3184cd05921d7a266c7d51d490efe1df83f5acc642921dfc2c92cc6429a164c4cd0161029e13d80a7059213fc13d80a70592016c442882110261aa499d8e3c8593100c44482c907ea52a441083bf0916002cb1e43f591120b241fa80a9080634f45f38d4a87eb22144108813080655cc1dfc0a91f922f9c7ed43a395663f4a16dc4d300e90b2644482c901520e8c27983f508060e6c2a7850d154a1b7416d8d8308be0efc4bd965e85b7143416d44f387460b2405484f32882443a279c50d05b6363a1d1c2c907460fd6a2090208747221441088130152143416d957320350b6e16583a2859322241fa87531a520b6c1648fee85b74d542a488851046497c279814305b51d4e201839b110a208c3b1888d11261d4c292975d1fd91d4e9aa8753112b050c7814893acc642aa3b1c7631fdd223620188851046497c1cd823926aa15240968753111a456c3798a252b02193c2e7850f2cbe0f644ae488dacc6050c79643f587ea224c4468d8a91270b24859488d88060e6c9aa8549110a208c0a1875319fd0fd62a6888c839f00fc201906d039e0fd2446d663215d2226692854d201d220e4118821111220921d1d3550472153c5529251267a113c06e81c10b7e182c30893430bba5cfc17496be814f220c1d1827b014e37ac20180151bb22f9c6ed48899012204c8fa86c4910709ec0538de28fd710cc1c644ff8d52332a1d1c3a304f6029c6f1841f01020b2c442882324be13fc354c1fd016516e69718fde89ff2f5c721930d087e113c22b961b268a36f42529332874709ec05383a304f6029c65b43a3acc63772185c1fd1a59029e05383a301522214411925f23e60c2c27f94190a4a1724abe85b88b931bf4b4f87ea8b73100c1cd90892b1e3c8227fd0ff20ae174494e90810a4a089ca1a430b815217946d8830b21490e8e20184ff0a9e2a9421f84251046497c1d18d252c362e2cabe8cee8747100c212882b21ba208c92f843f021e0e8cb0d8b8b2afa3bda1d1c0a92afa3f647e383a31dfd13fe05485e51b623fa4185c5e51b62100c1cd957d0616563c78d8be71e190c2e81f8be720dd029e2dc80a71fda0c2ca208d88861716e40538fed0152043c1ee93272b6643f421f830a814f16e4053841f0102100c68f854f24a22a9421f84ff1af61094411925f2c361a2c67e44ff887e107c165823926aa04b469288810de6560451295d30bba193c2df8513038248a414686a91b69029e08785c90a9e02a4552843f014e404c185c885104620ac92f90dd2c3655f4a508fdf25a23c5a053c54f154a10fc11c9355025a2214087841f08062084412882b102647d440e90dd29aa566403b84870306116c2b281e70d7a053418585c5014e193c28984fe8b93043c7f783d9047215244428821104a204c8fa959900ee15940f385c70b920704327932c8ea7497c9aa812d0d3612442e784b70de656022dcc5b92cc622146bc8823088e497cb0d957d19f516e620f80812cc6221416488230a92497c279868b05b513ce9aa812d07d2173cac086f3096e349216dc403073633ac34d8d2482df0b6c16a816f24550fee21085d90c8615a41fd44d384ce1b121fdd4f107f51146040866884f700e43a941ebacc632da01cc03903d6134c13d80971106206ca7d9653104244dc5ea834b19f109ee201842510421fa4444965309e6134c2dc920f08a2337c13d834b199d11462108403084a20843f496530596349c13d8c4916f21142444c4d309e63dc44448403084a20844098893059633445bd888c91270b2cab98e651852223621084509113100c7ca84251042204cab98d0887ef01fc1fb445188a2012c03f814908a648648b686930a764a7c8d5932a907b0b2c10885590161134e279841d107a134c9e285b889a7136c1658f711112134c42b4889a9f6208489b8bd527f605343f04863815239c241ec07f0c4a20f427988630b72100c444486380fe189420182cb10c622262128887904647cc43bc5cf0292522c22992192dde08749ac486380fe18942f085cf083a12642018c1f10ee109241ec07f0cd213cc1658863107a42c465783dd17dd20f6165807f0cd2222402d883d110e134c46b4889883a01fc33493c51aad221e20e807f0cd24f1481e4863883a01fc33493c51f2d13ce43184f300c24a8404b834b25aa0544b318cf891070184950809725aa05441a58eec89e7218c2799643060513ceb2082cb110601141d5843f00fe18942f08669093221fcb37850909e5220e03f806125422162431c8632c8617946d88e5690ff107424c922900fe18942f0814908ea523a43bc82323e611d4b44486390c6598c69448758bb24c52431d663008e0524431486d88524754b1c4863874a599c0548ce290b33dcc3348f6e8a2b08dc0548e68874b0b2ca4480b10423176432183a5084253c20f5c03903d608421bbc45310b107ae0f5851506ee16e4372d48b2c6648622dcd6531a3d0dde28a81eb1ece522c90c821d06ed14560f585150b72594c37247a38f4653ea372cd5929f6208489b8bd5189233fa2dccf9929f6208489b8bd518923bc228ac1eb0bca1454b298d2c8a2b100c7358f99084a20844098d172ae63ee4427841f02921b920f5c5b92b5252a4410913710c601849508bd527f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11c1dd8267110a0854a8682eb104620a441082450aca1eec90a8833226e086c04a821d06623d9c681929d03f2180c1ee8ac8866307c4ab68330843701840a192a117aa086a198c047012a347c68e821d253a09dc2928603000e0cc4504475f8eb24042269c085077600a2224c11f17b5086e2698f011dee176420e81cb0c823c2438f821a8753021420183bb00520ea422491951a4911261d48085077600a422495eb1af50ea604283bb005211242018425104620241d48085077600a42018425168234aa39cd44928410ea629483a88893112439c4503883a140a39cc085077600a4af58d24889302141dd80290ebe100c2128b410ed602a422487388ed702141dd80290806109441188092b762d043ac83a707b61dac0a1844919d51dae0239355012a341c682813f06f628fc520956114511d7e1dd807f010a100c04b806100525a6495094a50ebe02c411b876b0fa23d5a3b5c64729664bec292869f0ec635dc7a8815123b51d8e0e582ff0e2d1d8602396968ebf0184a5292a1074e01fc201842513d22d043548cef19f21b342ec841d03960ffc68084890b3d1d6604283bb0b1a00a2391ca39267a1bae20e82ff0e021c5c2ba93f08db7335403a8d308d8b10fc92646bda3e64b4c96692ca8b731bf4b6487d68a9b153c29e86d285ff107417f44e189460ffa1fac41f2e9503c603a8fc100ea3f4c052882b21ba347cb3e8ef8814f1934893402984f6029c01480f105b7025c05541cfa1a2583a078c27b014e00a46f38403084a09ec053802907ea03c40e788211026208c92f84e105b61594acc8cb685b7082c32582670a9e171c55287cf28bd073e41291f51042204c41188090c26064c20181cf196236743628be71b35073e41291f51042204c4118193196e1794404861305b63772078c3f504f6029c014840301e232c46d296630bb2190c6ce8a39261a1bcc21f8881027e366a078c825103a208440983f504f6029c014861303261384325820b072e3324acc81cf0aca38442a785c5154a1af407844e184f6029c01480b287eb09ec05380291bc503c608796c480531534030939f005234a4781945125420534a41901880530fd4a3f83f501e200a42a68ba9025a13840a18061273e3be491f8cea89c3192c68e8fd309c222122a6c3f50a9a02a4a3f8e7a8a9b02a40c9861304ce39c4669888311090fd6078802907ea153420187ff1f95153620184251046497c165854f06ba10fcb0d8b8b06ba4cf42278d1d186a3bdc2e0854d1fb5112620184251046497ca6f43f581e200a4201842507ea184c0c9840317ce20948fa88211026208c4048d1b0d8a3f021fac5e529123f4a078c0f1077f01849508403084e208489b900f17aa4fec88c8efe854b00fc83e40f181e24044a3f80b10a9e14f416582a518963f6436988430372403a152c42106ba113c99e807f18963bfc369926909520ffa078c02901e202a43918e9e81e33fa42f280750e4500a61df802901e2025c1fa82a525aa27a40a694831eb90fd61df802901e24d544f48894877f00a40788b0f00c2100c2128adf13d220840a69137102644eca6e82450aca3c14a40956b07de0fe4868864081e303c487e8061254243dc33787a31ea50bfe25185e107fd03c658782fe8053100c16580f100520fd41df8ed30bb24d542aa930d0db656021fac029059603c41fa8ed31d464d54442812d1046050c92f93fd1c9d0fd63098193161e3a9467181cf910a20948fa88211026208c404805b0d8a00fc5279599075a01cc224962e80530b2c0788403005202a40e783f520c23624442882b21ba16e21fac68526aa4c34244812d218d073e210854f08061094411925f0a7a2c3c7ef835d087e586c03f813f096a55c424483ff0bc201fc3698cad0d163042014c2cb01e20fd41ed80a908061094411925f05921764342823926aa122409684b70de656043069511025a100c212882324be1a1424484b71042204c30981930596036437585f91626566428781cf0372128401443f5961e02a4164c0751fdd0a8686e92e281e303c47638b0f1d8903c607882a11e4e43f2150cb0f0a7a153c7ef835d1956108403f933d089e1b4c93481b907fe43e425488431ea903c60788db1214d03c658783f51af1029e13d80a7059202ac15080f08ea71724266d43d171503c673d807b00c240449cf84cd2952208c41080f1226e12249fd814d29023c0a266c0610ea63d7c96a92a1029a20ec88442a1877e133403d8061273e1d64a548823104203c489b848927f6053415094811df10a86a548821226e4fec0a6807b104603c42448061273e0a84a408cea8eb31334030939f0d5301843548d591e665144950814d290642ba354c06125aa4a840a6966319fe520c6c244cd9cee39fc0588e7108060e6cac796630c2e333a164c27b014e02ac16484cd077e13fc8878ed313d23eb47ae90610c2f050c5d444ff8aaa5062279cd8f1db23d8402d8adf25420534a41910c899b0b241df944121f90efea3f80b085930efc26682c9054a4d543ac8893110a02c43d3876110450b2616484f308060e6c4428821226e204c73e807b00c227a456f92a1227653747ac814d0c2e4f34a4044cd877e13341648ec50f4e43da266d0f90f4e3b1a1dfc3bf099a1aa427f87598eb233823a9ced513d2050c7af46a9859213fe67192d5029a) (ReplayFast.packedGroup 6 0x69c0548ba904f6511c10d41a781e2018c03e81a705920eec9128fc085930eec042827b288e3d8a0d3c03900c6052404283bb29122ea4af5827a80fb069c16580f100c6522c0a4804700fe0b24198928b08a648641cd80a9170233b403e83771a7a108434983a9077f06ec8a192b087530eec042957b04f50e6e03192190a4a114ca45821d029202c41488885104620848f988770bea18e43798d2d277a54dc669433199e234c405487a319b10b2601c80632916052404283bb074e52245d4829104f6163429483db072a2cfa0d3c0391a5503c6031826701e205fe05280b081e3018ca45821d029202141dd81a7110a20a4412921523ea05fc91280630072221413380f1016105fe1dd826704f616340fc821500ee09dc0bf83dd1401069e0d384030592109c41191f304ce018c20180b11a3a347c675886d10ee0c0e4278d26859300e40d3826700c602c442a8d56834f00e40d3410d89e2135201cc0630292011cb339355059604341648039182e0fdc7bc403980c60b2c01c810d05920c0c1758149008e599ca4583bb1f163f04a0c885b07ee180ca798c6a860705240239667207631a41fb42eb8292011cb338b8107ee34c2164c06302924d5404283bb04f6381c031810d0596347c5bf83f6821b018c0a49355010a0eec13d95eb0072018c0a493550219086e1818e56821b34a4b228d028073018c0a49355077602142c6803880c7018c05480630eb20ea410d84d31cee218c054810d08060eec212882523ea208c8f9925f04ce0b245d4812d02860baca2f87ad1c8d0bae201842510461eac2248821102647cc92f839b0ea6338c5f88e51294e5354acc84910d36586c2b384b70dae1a3421785d685930bac3a982c885d7338c8438e68821b100c1dd8425104a47d427f80a902190b267b2908719ad043672b908719a5018e0318fc700c63f643ac810d0776018c3af82c909fe404c6928885044e07e4172c829242a2b4a164c75900c64a343af8fc71fb23db4692936500b649c48aa425196224d92086c3a91fd2018e10d83a90eb2100c1dd84d300c6094427f810d1f7e1094411925f23e61d4c7e6410d8eb2018c1d4821b09a609441dd84ff021a221441191f324be1d4c7038d1c821b3f7c442882b21ba04fc1bd81891e8203b441492151a56315462881f9294e04345cd42b18ea639ba128cfc104a2100c05882c904eb2f9c7e94251a6aa3f4c0968885105643741bd8189110a20ac86e8f4101da20844098829242a347c61d8c3703f2529cacc810d821a0942031c4d304360ea43ac827505d6100c1dd929d0a4a018c21286a91ec5018e201839b110a208c92f87ab00c60874acf812d02860ac436082e517ce3b8c24893f90d350b96442882b21ba20948fa88290efa4854a7b8c2b1fbe345403b92170b32043408482518ad60942158c223043e3f7a031c8851042204c414877d242a208c3dd80631c0e340a031c40303e22b4c2cc80070b3a09dc13886b10ad60a7434482e505620d343ec87e300c6118c1e042eb85d60cc47bc42eb87760f6c10a839505d634240fc8b9b150e2a042b2865f0eca2a22175c3bb03e21b54175427589a6086c1d48759077e01fc1dd929d0bfa04b40a182751ec6100c212882523ea208c92f83bb210e33b4b0d843f0a6909d620184251056437441291f51042204c414921510461eac165839b08ca13940fc94a713865354acc8077000a1acc2b5810d02121b041288f8d18363b8ca0093991fb509461bd8f4104ea0d6412846c1823e2fe2272ccd11a0e2dec67496390d3634442e7841f17c51196201842510421fa4414877d242a208c92f85250bca0b2c1cd81f10daa4d9490b8599170e352c5c48b8319de159ca0084912c363f6c25b868d09ca119436045fd88060eec212882523ea2084409929d0a7e0b2c02380950ec217f430187d11a36016c8aa94a72b32305c7c2856508421a1431d97570dd2080405093d9087629523e8c3bb253a011c04a8603043a100c212882523ea20a490a82150fa2340c0fc8077141205fc13b47d183e21b545048a870d9a0ec492643bf880610947e08f67105248540f893651fa5086e10d83be8f4f48549b2476b807a05440fa952a8e93011c03f83b90da610fc2ef84b50e4b12241ff44f3829a13cc34ac1431e0913ce782883b2035086e03084d3294a086c04b83a90eb201fc20183bb0e4a215c13382330596109495089e91046208492f91f31026223c22d8749253a567c0a184f30ea6517c7ed8c031e4a56cc17f938a89e701fc2798f5918220bfc95884a10d291d264f48ba902863be2392c21b00c20ea42018725084a4a8456f89e9104605343ef925f23e61f843a98f648e4b086c030809707521d6420183bb084a4a8456f89e92ca6208c0a68725253a14943a4814319de065c0ba47498e92065c68e474982ea20ec6c147259aa6520c67846a9904a47d48438d1a8663511c69842eb87b6355c1ca8a828437018404b83a90eb2100c1dd84d3294a086c9aa81430162109495089e910420baca2086a885d7176432393672a6e1074796421b80c252941658097008e01fc1dd821b2cce050c95089e90662594c3a48bfd0e4a0bac776433199e233e467f8b7905d7500494e421b84360184a5282cb00fe0eec1758f79182e3e1494e94010f4e3e02175c21b2ada346a10dc061294a)) (q (ReplayFast.packedGroup 6 0x1bec35f843106de1d3a1f5ccbd0c750e8620187dc862728d43d442c18126280a15fc1f9027e0dec18942a78c1209ee31583a10e2d027e04f82be8403191430196f8838b14b40fa87be8387020c9ed83fe813f027c2fe40c5a42a582a04fc0c5013e070c11b8566838700a41dd83eb038505f69408fbe813f159c342804702fa17642108029077608540e9809f253a071432294f12eae1cbc10081430d1108061dd84210bb25d5c34286e90a7e011c255867f017e080452a80670eb6028431d41c59fae176421083910bf229843018607080629ec15381c4813f00a40be856703a608547eb8685008e1764210808107760f6c2fa8093140200d405e84a9058219143dc86792ad6027c051827b0c750b061c882c10b4f4b9436542c194ea2a2c19c8a00838b1a142ec8421010253c4247975728021f720bec5d9084202041dd804d0ace08e434285a705820f6c0be94f10c1652cc2a985412eae18ac34082f3086a10dc55f417d8c8a03642fc8ab681af0634026808102fa17540e280d70196033c39c445d809a039422e87388d131cfc9ed448f86ba1824350848e8beb085453181d383a6348a272c66f0e76059457680250249031606282bf043a00a41dd83eb038600a427241c3805202a47048e271982016c0e18bbf1b95070e01480a91c12330401f805b1c460eec1ed825b0842191ca13861d17b202040268fd7027e17d40e181c70c22079c37986df235201cc9c987871c4a497c8ad45f5809a2f640ec875b037e07740658a40818b00a40628e750bea17f601490088beb087401485a71fae3f142ebc21f1ed5169e02785d925ce108404085552e46164e3078645091f18ac38b40c5818a0afe0148e74818b00a415f821d00520eec2ec8567008e02540a18d231fae0f6c02d8fe7018a08540e9848f0a4a183c305918d0c8a0364537831d14e9074e94a904f03ea3df2062c21d008e02542ec84210102164cac0860b0c561914b9f91a9139e070406281d310b9164e292848f1f8a07e48034591a52a282a160c2c1059a08648fd45678052378229ac68503725d421f5d513015238a430e86b907d513960548e28891f00fc3fa83ac88070b443ad913c84db08c47ec41b18d2654ba014c403110a208c0d88791005209b468e42298cfa544c2aa94410ace08d41058651091e4b820d8c4e51a5606c411a8229261a1554a8985910416194429a92e08b2308a41dd929c89a7134c68d456b8bb22ed4263c421194e1a12114c22908071e2401442299a3e00a4114830b812e5b92114c02908060c2cb7380430452131a185c0290ad6164418596e48b2300a40d892f90a4a56fa2b5cd1b005240b4269c2251a3908a611486da898f01d467143a982763f7a0f5c3ef048a0ea201cc455277d00a6014856b0072377401c81ea8663114c8d594332665073e04080510661029e3a085108053073c0538061077600a4a5284d2839f00e46f180a700c200e420189e9084a2b7c9508821029a44dc409913b111e5374122845b0aca37946d581cf09a9029e01c80a71b310e6e2549484814f0eec01480390736529c6f583bb0052100c21288211026291c2c683dd16821394053850d166a19342c840a7836201342b2823f04b610841dd80290b1a0b2c05385a7098e144c2c892990f06177ca4283b28b230a5c54085910b262ccc5118b368b63176432286368b4f1cd439945a58c8a21d22cec491238d15ae0d883bb2449159e225930c8a6b5184a43450789323012278c01d2a7513862ee84e08783193c512427b83ba5c6a0d8c1b104f60f02269c0391bd506c60d8944709a5139601c80b289ab107428383f90c81134e1cd827b8f1209ea1d4c5650b4e04aa13dcd030f1213c20d8c3bb04f606c4b3184d31ee20ea40d896e50302544c68a81fd2046345c2b48d0e89a706c4b3181b10086100ca6983a92dca0604a8981fd240208ac6948d25007234ac1fd8d4a83631e240d88d0288c709b468341b18752010426a81b11fda118c10e822f09ca134c80844e58806527ca8983bb19523b1487e81fd07d643fa0d8c4d5008206c42698a5f1a49134eaa29472836313541d484e509e214d45d584d3202606c40fe90148a6b2eac73b44f180825bf4a1844e589aa0104201842510461e44a398fe889ab1354a4b86f489ab118c26a8a5f2df91356231822f043a0b2c01c84d509ca516c3c48d2a89cb13943c48d5689ab0ea4231822b045e135499b87890dfd13961fd8e7089ab39c40fe906e89a708bcabc44cf82763efa265c22b240112f638f942688cb534c71a423b8bb208ea1d4c039075237641d48465097a0ea61d48ac707521e2468144c78072377225ec041179a50c2232c7891a09118e020943088931c2c304442f88b631ea1e0c0391b810ea61dd827a873700e465b4331884212f419883dc81c34b148a44033806603821bbc48b236e10aa198c67d0a7a153cb5d83b8859301d47e042858a5a4aba10dc1f92d0d069e0259355261a155411c82850996133c96f86b50d6e0ba430885d90ee24e8c32e410d8bb2131c342407d8b4a10aa031c0610b6100e6031814900fa00e4078cba905e100e6031807d2b3a053462480f1080600e42128821226e204c9fd8e812afa34c4ab990388073018c03e959d0292127c91c93b5007201fc6d8834b0d16217c086407d80c6052404283bb00fa) (q (ReplayFast.packedGroup 6 0x4be4a9685250a82154c38497092b823a72134c5d925d5027e7c88d4f2822426a031c567013e022c031808300c2544c32380290bb20c2c1348547147219bc177825b0842187434285710c5615d425386810d42498a177cebb19e6336a134c09f00523f5c09d830b00c60184189861d04d21594b0082ef0f1e204c17a86f510fa426a134c64704b6059c13442f580c200a486f8d6b1d72102c02d930b0c3909a620e84a5284e4344a02409f8ace018c24f86852dc9018e01480631b663ba4020809f1e8a1b6c3c991f5247a33d204fc0291fae018c6d98ee90456010403095130c8e1764405808d0f1e1e4c8fa809f1c9615a467a90871e91027e89b86a880c700a46f080610c8e1764031841d29e2027c0148fd706e6022ca89960104d239d412d861d2726509c2b285750e6a0bd42a3804f09a90bd601482ef0f1e1e54409915d2006348c806805b0e3a0f0a134c0292c0209a2031c09f005237840148fd706e6018404586470bb258040318e750102108430e856505ea151c51c804f26660ee4315923685eb00a4177878f10264014ba98d2280c700a403182f521bd027e014809f1bc217643128081083a018432380291fae04d4b008e752a6e1e3c04680411ed50bbea8c808d00823e4204fc0291fae202c1778de107760184a8980292c02027c73a82a308e10bbe0148fd710160184a8985691bc200a4b008e75013f00a4031809f1f510a8e323825b0842509c34280810bb20a8c2d2860905de130c1b883b900324482238cfe71ed6565c8034313adca367a031c063114a0014987406180c21b845878e19011508463428b1b021906ae09c8db280c300a42ec821101161bfc32186e100fe01846178c631efa34d401e81ab209a107417f85bd07fe00d424484a1281247043919034835700a40308d3528223df2030c2110dc201fc37f808b00521764030841d0b7a0ffc2448035035611c41898d0d28163e42238c41d00fe190c2ec854714724cf424786eb16ee0284386431380523f5c1bd940f1a9e016c01e8312835700a42ec85bd006a022c03f841d07fe1284244864329e20bfc02383bb1696470430486eb267a11c436b406184221b84023808b0c86176439c802904221b8403f808b0c86176435180610a8e28e473a926308421a1422781aa8e73050cb4c873f08421a14a7884a9094e470430486cb25ca1a843dc86810cf25424051956a8d47084437f80291fae022c32185d9006a401401485d71ed63f9c0148d2303de452c3df87870a4a497c35186088dc35a842b346d79cc2503c74e447180523bf40148bd50f3a497c9e88fe6881b526c3d8421180523f140148f6b0bb25a842b3807f0c4a00a480283bb00525a8436b85670bb201fc31286e11a4607bc342849b08e20524023840d042208541ee8a7e8dc300a466d8ebb01c3016c07046d7ad421b5c33780970052206c1a58e248daf1764b50856700fe1894030c029200a018401486d726321e7c40b95731a451b5e0148efc872718241c984d08d73552c4b544bd897a498a27fc7e903d512f6315948486df0bfc37041eb8842053405184bd09cd027e0209374811700a480180290116027c27f86d706de4d9c0f586b90e721b6c3c78813111e117c80247399dd231e47d446b9a6ce191c2ec8029083a1ae4ac886db80822ecc77e41eb89fe19bc045809f0dae0dbc9b3881b017a191c030840f0bb200a47d48041027a51cc89c878f029a44dc4099537227607aca6e46d789fe544c04f80290776510436b86470db61ccc80380290e723dac030802926f21e7c8fa90871a451ce620780291ada3d1c3b58fa88e674a7429f804f0bb21074a7897570e6a52141ee83b28db70eeca20809700521b6cb4c8e268db719bc01480972d3233046e585931c491b5e1dd84ff28824a740459513013e00a463185671a6a074c7be807f007a53b4a008785209a44dcac446d590363892354caff0395164e01e8aa689ff00a47f384ff013e025c16d807f046e1d84b4c92fb2d7a04b429286f30d3e1d8c01481cb0f3a497c404915b075a00fc6b641cb80c200a49bc8bd51e8d027e04580290776072ca89809f209e1aa475e409f8396544c2f2809f00520eec7eb84ff26ce164c354c2a32539164e0148e610b26336a151c6470842096c2ec94f10c3a0204a0081c308061d6c16b82c50545164e11593208a33176497385930c1513fe045836f80523f120e5c5e5013e00a436a408b8052400c014900701161b5c0148fd70bae1ae40f8836f103640340e5900489ab52141dc408b8a320eec27f86d70052159c7eb82250282022c3cb878f106644dc409913b27f6223ca6e8245029a116c2b2920d200a072c26a900d0e3e1bec3a545198052400c36d85190ace1ce401496b5027a21e228cc5190dae00a47eb85d90d52191439946a98052175c35c81f106de403228cc3bb07ae1aa432280d904ce144c28c473980523f9a399c0291fce00a40308f6b2b76201c89b953726f2107480246ff8052400a354c2390bb2182c2a994b300fe1b5c3b186a88deb102cb8c46db8052401a36bc5e50d82027a36ad34f1fcd1b06042925c8d7300a47b546a980523f5c801813f0d511ac6ae4868c8d534984802443b8956148421d80368d1b2d8c255866b0abd1a2605f80bd095519fe5b183fe8bfb020c05e80368beb1d54a58436f86fa) (ReplayFast.packedGroup 6 0x7ac0b0822105460b2c2228591042a37bc2808e130856031441445018c8a11461ef8a86854708840b081eb05465d7c2808db92772368a151c221080a05840f582cb088a164479c8df50546087c70042a38f7e14942d28e41085620a490a827706fa3802110c22102c207ac05682cb0c8e379c0fa8d990812015401e94ed0f0a44dc04d82450ec63792110c16103d602043348de482c307ac0b082cb07f65b920b0c22100c2058401e840508e247fa0b0c22103d611440b080ad0596018404086850cd2127424d8c870b1e423a0b0c451044200f40f582cb00c2191c23892350f2647d415181610e6607d43b294ed0a4a4a7474d473380c21ccc8484161807a3abc0b090cc8547020433482a3211d114611081eb00c211c491a879322fe56e486684512dc908860f5876b044202b2317c5d90c8653c41ff862f1ba21692110c1eb0ed60884202926f007a47fa110c1eb0ed649bc0f5876b05960fec0408669036608843b2852524323faa110c0810cd208849a48fc8844341749a882210f2e4d1c90a85250b4a442c13b837d1fb51dae16584452dc91d9689793248ec71d8433480230056126420c85d929e2509c31d87350afe1d7c38885510d4a0f7c26884ed239d1d86334802d004600ac20c85d929e2182438887091b7e1d7e24c868108d2473c21e844b07bd1c1620c85d90c8e53c48f0857904b25c3c0bd83d30e6a081c8b3846923821714382922689f33a846898ecc888b10642ec864729e25d7c040861d04b652ac22286850afe4454a13849b0caa4c741b8855108fb05cc081960683d707ac68181eb08fa3db2265c8230f222bba23ec1eb1b8211f40f580611ed111f605980ab07cf51d412d9115029a11f20f5c3e703d63492222c64708321d8a0f9d4ab2dc907ae16d81f309f210141f3804103d645bc8ff41eb89f207ac26583e7088a39dc32384190bb2020412d9115284e053438f8fe92666122432bc4052391132e8a895b883d707cc52f84f903e60f9c22284cb0cae07ac3af88911fd11d7e20280412d82415a0f5c6570102101420c85d90ec24ccc24481ea899711140f983e709f2132c8b7969a89971014b7294ab099513e60f98a5f09f1195e7628d131d3d13e622281f307ce02cc3af876503ea1dac73b864708321764040825b222a509c0b384f92666382c32b476b9d86096c88a814d2e2e2e3a3b2d5d52b711d7e32384190ebe1d846898ec521ee1d8e12d8685222a13e4a1347619d3e52ac852475f8832191c1d396e504b652ac88a942721ee1d6e27d96068eb35214917457389f60f4a23ec13d085f1e54186928287cf0f9c0f9cde30ae6122c20281f3088a11f40348419085620843f48de70af210bcb874573888a11f40f980b3010210642ec864704b652ac31e91151c7213e427d93332c0d10be21783d289c7116c27141f388fa111465b80b303ea00f404084190bb2191c12d81f3222a18f42b9858d07be170c22d84fb2cb238322b9c14d266613e47ed813f171d07ae323825b222a07ac423857288fb02b42228647196e11f43ac8d99007a469a280c03d0a0236623acc5d91b3a102402a956d1c1e47bc12294b488fb32dc222864708fa1d6468984190bb253c41658da31c720154a7d8821226e545c122863b0c7a15fc39a9485245e4f649314759aada366223ec48b080a11146898cb7007a10642ec864729e20b2c21588231042497c89b87e90eb2368c02a9543267e026c6dc8245038618f4304871f0de6138c23e96d28eb310ac41291f5007a07d4a768d9889ff1bec1bb4445888a01847fb444587860f9e020924128e507ce245840504b6191c3a580530856448427f882083d3102421280b91b5d06561f38dae82c307d4a76415f80aa1d2a00bc399007a015403d842b28a2208c412815f02c220248fa8a4f075a53b422281f303d2065400b474b87ce45521a3d463068d1ce639c874b1cca391472d874f880a21b23a5c0450a5a4bc40f892af101e1e9c7ed47399cb20a14744472393d253ec9018ee08e3b1ac4307862b0d511c06202949e8997132c8404285808a0a1237fc02d0a411bd616393408dc32c4456946db9ed23f5410f8fc28daf0e442fc8093145d1b56098807c88e33da42388dde8d7319142ec85af08321ac430487070d5310ec255843728c51a8e10283d28ad304e4248844721ad159e2048f3889ab1d6c1f8447184563f52205c0611fe90f0e0308dde872f04e403e4313880a102475742ef9046497cb6942698bb210745fd83fe839718ac8d4409f8a4a5bd2045c611292250fa031c49f0d0901860308063046e027c587808a813f01840318237013e022ea45808a813f018c03080a90052027c73080612a26018c05480290ab23a7402282372d7a01fc32392fb0d3e176429c87011d763f5c1348eb9027e122c3fc409f80c6018411b96bd00fe191c97d869f2a26176429c87010ab200a404f806300c202a4b4c806300c208dcb5e807f0c8e4bec34f95130bb214e4380852503961e744048bdd0052348a134c0632c2a0182031c0612a26191c01483bb0bb2018c11a82ef04d2367c040825b0842509c17a808b176a18bc20192f885eb15a41cb426980520184031936705de08d41dd85d904d2022c71383d7176a38b435f86b90c4a1b52134c06104d2018a177c06100c64d9ca89864700523f5c18582690116)))) (q (q (ReplayFast.packedGroup 6 0x1a7c352860d043a102c21d8fe907be2a2c2588a7c84cb057400d807f26a610642ec94f10596026c02293230a2e01fc9a984a50832176425383eb05ae11cca31415d8036026c0ae801b008a01fc9a984a908321764a7882cb094e026c8e0802304435934991409b80360b2c0228023003e10642ec94f100fe4d4c304809b04c907ae83e8ec48137176400d8609025a01fc9a982cb0545008e20c85d929e201fc9a9804b03860ee424786090d42008c0c781430475007e20c85d929e2006c03f9353094e12a42528113008a122416581eb0c1657e429291c10d3e1bcc99185170c760914b26809b003e102c6b08e93043e3a1a0f5c4190bb253c400d807f26a6129c02282cb04420fec218857f03d510ee94a81f52075102e3df81f5081510c620c83eb05ae5d64a31440b8f7e4a541e1928c87f7088400d84190bb253c403f9353008a0b2c3048265831e099499143c398ce3194745801720b9063e20c857f0a46063c1f54221803601fc9a982cb0bb2024c1108607054708ec132c6a10d9508ee20c94f109521c5c99187b90afe148c42f863b0062028c0924221803601fc9a984190bb253c41658609044259340f5d32302bb1a9c352834280fb00f43df92af0365011600d81eb059608ac096807f0832176432394f1046e4d4cafc862b0c161a7c38b82690152050c022815d1aa6336403e8cf082bb01fc9a982cb0832176432394f1046e57e4315860b0d3e1c5c13484ab086e518c21a822b025a1bcc0548489009656cc21d8053078e18ec31b82450e3e08ec20495170f3a1e8492f8847096e33dc6bb815d09cd08ee6678cdf02aa195a022c4ab086e149420c8489074e011434691e10af209141e98053075a201c89b9517281233720f5c01b059608ac09681ea845701fc20c85d90c8e53c411b93532bf218ac305869f0e2e09a405496672b3e484400c822b09561a3421b8d2e84571a7c20c94f12646145ca82913d10be1fbc081812483d700f4165801b00fe10642ec864729e208dc9a995f90c56182c34f871704d21bcc054848903d6026c2558437086a08ec8f08d130af2172c12282592e1e0f4c2db85f500a609941158e9e8477006c03f9353059610642ec864729e208dcafc862b0c161a7c38b826901521bcc0f5809b095610dca318435007a1224358804b2b6610ec02983c70a1a18ec31b824505e608ec132cb49240908ee73b822b896e20e48ae91f5104e455421584f881371764a7882cb0386129c99191c10a2e18ec122822b0812015404d879d0f3e497c8fa91552156456c852422b9d3e0ddc75041eb859601fc20c85d90c8e53c411b93532bf218ac305869f0e2e09a429283a703d61a3425591e10af2172c21b843504b25c3c2db83d30bea014c5a492c883d7176432382370c16149401e83ad100e44dc165807f083253c49a995f90d3e02a424493230a2e18ec122801f16fa39da00fc6f30b6a10fc365401b803e006c7b5401f8036102c00d8de103d6007c05642218832176432194f10a8a14e40f9d32326a5007e0f9801e83d7007ca5580b282c3544c22240c595321d1454d4089897a1822007c00f1465007e00f80b280c7104ca95401f803e006c6f0401f8036348c00d801f04563f5a00fc01b200e007c02080890f2647d40fa94ed1ce9007e00d825b222a053400f402383861124991401f808202243ca830d2dda3f5a00dc061003e006c68581eb1b9211c43108e5f0102018c3348ee709be3e7a00dc01f1b820b2c0f58161003e340c00f81eb0036008c05695f70d0a127424d802b05964f74508402ba48248d2011c1eb003e006c05682cb010201a4afb86850936008c32286690076106416585d900560874062840508565474a688823293a149421f95f5025a21a42bf85232a0a083ca1640c59f0208947ed402b807648d48ff8797080a48547c081b31fb610c47dd4023810219a4afb84190bb208ec292826510221e64a8c821d0c1a15ac2bf88688037106416585d90c8e53c411082a3043a2ed4b5e92fb0e221c24b8080230a7e4f6406291ab089600ac00d950f087a0f1489e94c0854710642ec864729e20b2c22292350f1e1e4489b88230546008ca7d975f1c8a137c73242a384420b2c22286472ebe39747728b7d267e09143b18f9484430b2c22286472ebe10642ec83a704420874b5e92fb0e2214942af826526b6145c403863b226e09145be8e45026a396a110c2cb088a191c91a86210f261e448bf882304ca14943b09528805b056c09d939c803f007c030802d1a41031620c85d926a64c742a891aa8047191c2ec866909321d843b1802b0046154429f9465018900b600f8cb703d60b2c016816187f607cc056402d805a5b92062c75f0e121bc2016c1eb003e0b2c04095f70d0a1114334849d093600b4062840505962a149ee8d30818b07ac1658445003e5d7c04086690d0a127424d802d080a03145428d3b0a5a4d6c09a8fbe818b0104b608cec805b57dc1658d391b024d249ee8d52803f05841e1816103d60b2c00f83fb015a15e420c82cb2e1e190c2ec913d0c5e008c1e9845b005a1c7c8f082452ebe1c146f28405018a0154a5a40c5880a365424a94ba803f02ac1518161018a07ac342849b093a0b2c22295f7010210642ec821d1a324f64acd8869098615fc1dc801f0a4503160f595f705961a1424e849b27ba) (ReplayFast.packedGroup 6 0x29dc5808a2f164a0cb40be404580fe4d4c11b92fb04421ac200fc4190bb2190c2bc8ca6802f007c00b80611a41005e00f80611fee006c16580170136176403f841d07fe128424482ff0cde00f4048801f00c2044c32194f10db6470430486eb0e163f540ca804503de41f2022c0451e1d06567418eb703de0e7a089c01b0596005c04d801f00c2067c00d8061003e024400b807f05fe0b2c04d81130bb210741ff84a117d2163a089c03d022606540cfc03d1f862dcc7fd41959d363a0c758852d03de087c3df41139d2241d45b98fbe8137176403f841d07fe0bfc323823729e2067a00bc091003e018404d81131fee190c00d80610bb2005c2a38a3906ba1bcc21f8ff902530bbc215401780c239cc7fc819518be317400b90328137018400f8091003608dc97d85250136430c7568593218a1564bae908c8137006c11b96bd0de6018400f8091013607a4189813f02523abca298f3a8513015495041e98036057e11b8220825328ac8ad41139ce63fec0af8ff8813741c47488fdb18e631c402a874b20ea005c833855903d23efa00bd3b9002d024600f80611a42006c00f80611faa02a47e181ef0db61b8200fc01f013501167e881390b3d007e022801b00fe4d4c048866f00d2071410a95f705fe007c20c82cb0512012ca00974506ba146468d86d3043a044c03f93530cde01a40e284190bb215fca8284f509d618dc2d8860502520e440498d2903e2281c15395151afd0a9e1cf81331a010a2600d8045003e024403f93530cde01a40e282152c4a57dc25082ff09120b2c2ec8d252a7e16042bf93cf0d02077c1c8851307be170c27b846f222a0b74316840b274e024c15c830701922cbc30394e71aaa2a74a0741df8c8a0a9a089c07f26a619bc03481c52bee12241658d431a8e1b34b1b8d3f28020d7483f842c8123011400d80910226022410a801f00fe4d4c20c857b1a3a077c10f8d2903e207ac322827b0a1629c45328a99065a0b020f5ca6714e6024c5048325063e0cb45358a792ab62a8a0efcd3719da33541cb8d38811301fc9a984190bb24784321808882270244022801b0596063c0ef81130045063e03f9353094e12a420c85d90c8615e4a788ca72382063c30441df8122007c02281eb03be087c00d83df1a4a0d0c285828915861bec59c860516690d0e20c83cb00da01fc9a982cb0bb219141f5857f26461c2ca7a970b0d4e0d0a144cd5b1b1a0a146c3418f8e16063c99141eb99ae34fc2b38d468123006c034801f008a01fc9a98419059607ac0e282150122012c15186670dd218ac286828904be4a340be83910d9210c45af86fb18ae2d72218cd8d03e23f42144c50d04d3097c132c39104c9097e2ec86450f72461a048c01b00fe4d4c03481c52bee106435883df00da170c5c68521086e08141e484ab222a199c048862d268507ae00d95f700d201fc9a984190596176411d815d009607aa11dc07f26a6129c25495f7083217648f086430af2470412f94910c125c3c18a809309ca01fc9a980930c8a1764303870b0475077e6988d3b050a34e20aec14302b9067e134840a818b031453b401f803e026e02280b0811315e40e281df07d5007e04d801b00fe106402582cb2bee0224a008519043a007cb128b69037201149a98069038a08542ec86d30afe541427a84eb0c6e16c4320860507222b2c12280930dae2a740fa95151fc63f44138819f055a0a248c74089803601fc9a9801f00d2026c02582a30dde106431586e9008a071410a850d011219141c88acb086206cc1324431953a07d453895152e622a62044c07f009610649a98069054618ac374866716c60714afb82cb0bb20224b9286370c1a14841e485c3076210c43b6839106da3f440f78a948863158c8cb42a388321aa204dc09b003601fc9a9801f00d2071415183fbaa7e18b488a84f72c0d0f0e10a809307f60e442fc89fe8547026c3228045003601fc9a9801f00d2071410a84190bb21ac428782a304f6183c10e809300fa14b454e8a0303674a5494681b302fa13fc7e8409b803601fc9a9801f00d2026c0e2c4190af25c3c1e986e92c75026e00d8047003e011403f93530596176404d81b9054e102c10e83c328d2071454e440b8c1646d4afc43c3842a0f0c1fdd29503ea3f2a1e1c09314110a9e00d807f26a610642ec872f0b6215fc1b7870b0c121a643b684eb2c0d026e034807f26a610642ec86b10d720a9a00fc045003e006c165809b0786044e03f9353083217640a1924d0442115c43886032646044c2bf802717910f0e00d809b009601fc9a984190596176403495f703d7070c28c80930227012c25384a9094a1b4c3449505041e1bd4bac409b803e190c322801b00fe4d4c252804501360fec08981eb043a08820f5c03d081614b40f5803d078607bc83e8ed7073e3a521fdc43b044208747f6956d1d523a041cf8e8e8443011c0a1809483d74d7c0f5409b808a007c32182150c8a006c03f9353094a026c151415dabee01a420c815d04410a8e2878391087609962fc8a76813700f4b36801b00fe4d4c00f86450952106404d82650b4e574a132c0690126057625384a9094a1a24023934d14aa4f3c257409b803601fc9a9801f2bee190c1658220803f006c1658045004610642ec94f100fe4d4c25384a9094a044c00f809b0a4a470410a815d04ca)) (q (ReplayFast.packedGroup 6 0x10642ec864729e2012411c802700d606fcb82827f0e62509a13dc01b00fe005c024823908321764ac092f90c1618ac32281cb25ca46a40e3818b10ba273a139cab715520c6c55842659f7e0994561426b8eee11643b74269819606f200ec01d2c5106ceb3882fb036507ce04181f2839718140e581c080db2c0c57983271655007e036801e84cb2c4c1358adc84bf4344aa68b6884a308ac7f1423b82ca2bb2115cb5f18ae2d743a28b2284331aecaf74195817a06520f4c1e91b762c2a0f4c1e906660c9c58041e995d20c8457841dfae4a098431e41d5865e0c7457541c58eee1cac98b41c39372290c2408a3c835706ac7eb41b3855e086489281d48037006c05941abadc206ac71141a18f2a0c34b04419f8536096c0554195a646049a0c7c329142a2834507417d96b62d5c3a38b2082bb191c12c94270e62467a08ac9b713f212044fe411387be0f32062c045155a0a0457a8323160901f603e80c515f60cbc59240c5867a0cdc578407d95562b541998ab880c72bdc561833d167101161ba8b291559006e00d80aa803f57144e491ce8037005c9b386470832096c88a942706e2006c23e80170c8e106412d9427222a4d9c3ad401b802e45d420c85d90c8e53c4a89825b222a477411a820905360e24a13837105fa058c3db81670e764d9c44e845c802f005c0308ff5003601fc2ec841926a6007c334849b0046011432185792e1e44f403e862e808b005c691801f0bb2106400d8023008a018c438808989260fda031c01b0096007cafb82ab07ed011600b801b003e008c2ec925500fe19a49a980890af63dac02281d3042a0f7c01e8efd14de045473a8063200901160e9821502920112044c0171886007c00d814900fe4d4c2ec92550af6005c7eb802303a6085402283df2bee106403f85d918ea29bc434832d151501161ef8a008047544c022401f803601fc9a9801f1a26122400b8089046e4becb5e80232a2614943798d6b1a9e08ac09684470b69022603f9353018a07140348088818b190c20c85d90af244f403f9353094a129c062807d859e0b348e54023802e006c03f9353003e344c24482372d7a544c379822b025a3f9cb3b9002803f005c69180171ed6008c00f80b08047008c00f807d00d2006c386804b2bee005c0e9821500fe4d4c20c803502260bfc0ca84a1034217e41c8809313fd044e00d806900fe4d4c20c82a30a1a1ba4315826880fb005c00f8c4303a6085403e81950bf20e441ef8a7480fb005c011801b006a011c00f8c4300fe01a408986b90785008e01196990035008e00d807f26a6005c00f81d3042a01a403e870d00461914289826480fb011c0ae81430e7d007e00b8f6b007a006ca8980a900fe106411b96bd0c564bec3239353002e176404d81e909561a3421b8435009656cc15183c70a1a18ec31b827f05e6007c802841302b62d248af401faa463af200bc061003e005c00d807d02fa005c00d883d00f905f67f29615074901f6030801f1ed2006c00b96150162018400d8017003e0b2c03e840502fa3ce47f28c3f0b2d05f6030801f1ff501f600d8017003e01fc33480611ff1007e00d807f002e19a416585d908324d4c24d807d0c86007ca7880790b4901f603e801b002e17940be84050bb2495416580451ec6109c41590dd100505f603f885880fb006c00b807d02fa34a403f8669059601140c781f12bee067c12882cb07ee34fa0cfcf39080a349a0c7cd39050a0b2c175407d80fa05f600d801705960114058407d8036005cafb82cb07ee006c03f801705960114334807d02fa07d40c78fc1033e087c7e9419f8dc23f8c45e9232831f07d401e852d0f7e54742028fdb043e3f220bec07d0036005c16580451f9607bc0be821f1fb901f600d80170596011410a864500fa07d4228407d9fda2ed410e85a50a4a0b2c022807f0cd201f2022c07f26a6106433485d90c8e08dcb5e94f1176a21a42bf8ca6802f018400b80451ed102463778314808b0b2c00d80450cde026c0c780910111063e0c7801b008a0b2c04d80b0831f005c68182cb008a065400d807f26a657dc04d84a105fe106400b818f033e068603f804b27b214620cfc017008a006c16581950bb201fc17f93530136063c1fd840a832b57dc00d807f26a6128417f84190bb2191439781df0c6e4f642bf86d2831f08747b1929502fb17e49194045808a005c6814045803601fc9a984890832005c16585d9008a47843218579003e0914a788091018a08dc11596bd034204b43798437094e0f4c029817d1cc63bac9dc8fb082fb12dc41a915d226e209ca8b9528818b02440c78088812301fc9a9806904760712022c0171eda011404880c50162006cacf812d00fe4d4c24480172d7a1bcc25b915d104e53eca9440c580360114048959f025a01fc20c804b0a324d4c16585d900d257dc05481c3042a0a8c374862b0a1a097c1c881b314ee03141394091803608dc10a821d0a1a024494a9233152a19142fc4091803608dc00b8f62808b006c02280b101220b2c089c069003601fc9a984190bb2011c0ae871c8123006c00b8045043a02447c48f7f251a3ec420282e5084d0246048801b043a005c0228f712d32044c39c803f16e61c8a089cf791f0e4a54370409180d2006c022807f26a61064165804702ba1ae413d857b012654f428785f9042a) (q (ReplayFast.packedGroup 6 0x42e47558f3703562292018c017004e2c3c01880ac80df0b54130857080c703042354031802e009c5878643046a082c0cf40278036005ca20809b011e018400d83d7004e0994031806f0eae084c01887070e1e191437980170bb2013428182012eae0fcc78f81dd2176424486290cd088e04a204dc01b004e0184132806300de1d5c2ec864508425c9431b8587002e5d5ca7887b9006206cc06b408f802e00c42ec80270c8a023a037c5d90062009c322801700de080a047ccbf015d01be01880610036099403180270e0e1c3c32286f3002e1764281806f26aa04b404d81d9011e02c403f86450bb2108431d827b014206da04dc06f00fe176400d80270c8a140c030826500c6005c02685550a4a1c1c387809b08425d5c1ed81c905e6077204dc0310161023e6408c8706ee320a037c5d90036009c322850300c209940318607002e1554018808f036a026c3dc885f07b601ba04dc031015d023e2ec801b004e1914281801700c20994031804d0aaa1494018870707b607240568081084207743a897568063023c00b9367003600c41ed806104ca018c013870f013617643228cbf009201fc0d481d904fe5ac42b883f12e0a0bcc2fa8104811f018400d8031002e4d9c1328063004e1c3c04d85d90c8a32fc29281c907b6012403f870703ba1d7459a4031802e08d4030801b04ca018c01386450bb203643ab8031260618dca138bd904fa4a4a018c02701b2018400d826500c61d5c109801726ce1c1c32285d9009a5d5c01883f30842023a06cc01701b24be2082c687020a53fa06cc017046a009c322820d0155009e030801b04ca018c00b80270426084403f839101b24d9c97c829307b61494100810d071e072416282e2811f09941ed808f03bb5d541718b470b3602fc0ee4211802e018400d826500c6009c0558391084202042ec8647046a096c3c091610c7a0a4ca5881c1021b17642a085530c020dba018c1d904fa0fc2013c01704aa01240138239021a01fc334806100360994031841d09c246a40e3818b0062070497c92e510ba0392086c01b002e0954793801704aa08e4a458017004e09549aa812d25f2018400d826500c6043437982112182434c1bb90ca84234684b3894b10a160f6c0e2cb3716261d1c59d410d802e009c030801b04ca018c108860504aa01fc9aa81c5084204340e541c5838a02c212ac1c5016508460e28027002e1764101ccbf0165071601392f9002d009e030801b04ca018c00b85d90a8215542a98601004e0dbc1ed896680df058413981c4804f006c030826500c618040378027016101be2ec84210d0a0e84bab402780c2006c13280630c02005c2aa83db004e076412a87090c3a080c2ec826905a60b54201806f0b360fcc10842558a1e2cd2013c0170aaa006c1ed806104ca018c30086070a4a17640cf829b0152096412a94b12eae0fbc42f81c905c621cc8de801d004e5adc0958fdb1a823f5c74893b91e3909ee05f859a84d3006c0ec8601296209fc1f84027804e09ca132c2cb18fd09462ea9484837f033c278406380360f7400b85d900c656040df8647016506fe00b85d900c6560430882350165018e00b932700c606fc00d80610a4a14d45c98c77190200fcb1a4211817e06da106c01b0c3a07640cf41bf802e17640df958104a2083430841bf8422191c00b8063083a1764128807f07fe21c40df42518c8e02b2108c017296608e4106c23501590806168836506c21352031c01700c608d411c80b280c75444031416182c23f520f9c37d00d905867e182251bbd018e00b806302c2006ca2083db0166006c00b806126aa08e405886850422130435a86b7041a32520e2cfd71bf63f6cb4d906680c717640b0801704a2058400d801700c214942aa83db00c607cc28781c501621a14af3820c838b005c0e2850f047252cc030801b02c214942aa81f300c60f6c106863123460804132420d96762ce43a18b3684032ce4583832b158507ce8608d69212e5d7486941c9a176358c866975d212107160b080b280c7006c00b855507b6154c0b088732bd246fc0e286030a1e08045408063162609bc7df41c5802e17640e282390c19071600d91a50bb2131c0564161aa5a005a047d6e51c35006e00b801b011e544c20c85792e1e1b7c32185d9227a53c42a48dfd02c205ec39781c90b8a4cb434b93892c421a020b0c643083217642bc913d2e1e53c42a491e11bfa52c42fa95ed0eae595c0e2820d039211b49cb408f8036190c2ec801700471524304401b802e008c00d808f0165006e011801b002e37f420c85d903e605848f2886882c3005c00d80230bb20584128d5810165058600b81f31bfa154c8d593530d0a47c2011c01b0046058405541df8f02077a0f9c2d50832176416c95f729e2540c323826083ab2c84568826f152906fe250974e822721cc8b981c080d72d6c5ac87451641009e0ea8b188037005c13d8553003601fc9a9823926aa37f4013808f016201a4afb853503e615ec03586450c02036408982690a1e03145118250822718c424b87dc80d7005cafb855500fe4d4c11c84190bb21834315859b086e581a013c01704f6154c00d807f1bfa10642ec86472a5a544ca78862b0d0246d405f8027056a06f40ae89c8804f005c03f8553083254b431595131bfa176432394f10d024d4c21b85550226) (ReplayFast.packedGroup 6 0x348c7b580e11fe903a608380e88203089c7eb409f813e3f22075d2692d01027e80280eb013d03be8bc95b3171a145c96740eb9c0e349a04fc09f203103061ea857908322b04180409f816201d47f590050166027c057c41b07aa01a41e78577049a012c05d409f80523fe2037c71b151a155c1dc40618aaa572a016c02d00c1009e0139005004e005c80e8fdb1fd63794018c13b00dd00b60169615004e00c4802408f882a4f52018c02d004e005c0188fdb06fe023c04f80af02765bd429284072d523312057c027002e00b40188fdb011e0dfc04f94a9105643749dd8184813f3f6c71e8043027603bc043408f86fe383485794a91056437404f4031804e005c7ed8031203a023c09d81311b6d023e2038fdb06fe01bc662842525ee20aa037c04303c500c670690af0276078c01d8d52805b009c00b802d046e00c486f82211ada005c87595df1e8e04cc7ed86fb015212dc75d8835082a5632018c2370442011c7ed9667025a02a4037803123b21244780406f9eb63614a298ed080633d446bb945301523b0a016c027200a009c00b802d080e3f6c0188e2f1c1a04fca54882324be111cb594031827652740218fea805b42bc71e940321f5009e3a08031004e00b4047839100dd029e0a3935505e101be3a085f91fae005ca45900b0e4201bc7e2408f815e00b401380310e82005c0608721011e3f5c1c885f9020201bc0538df280df1d04596873d26124e3c03740a7843a1d042fc8391093e029c00b80ea82031d0400b95dd1659023e0188027005a02bc0608de108221c847e2808f1df9030600b80c11c5503ae593938f23760e4a060c01720a603047a6838301d60874a8c8795061a027c7eb40eb87061d047eb8391044a2aea060c729235a2bba047c729092a0554ad187ae805b009cb0a8031004e02bc7eb837f002e00b4060808f01d60874021813b011a03be3ca830d013f4eecb04408f804e00c4057802d0182005c7eb809f011e03aeb3a80ea811f1d0400b87211fae0dfc09d93bb0a2257740478b2714a229740919549161a0c8c57e40c1802e3f5c04f81fd06fe50e4060821d01de378402181a1011903be0a6815514763cda060c0171fae027c390837f0e82029c00b95dd164e1e6c52e81551df900b601880af1fae37840168e74813f0dfc715813b299e1e541869609029a0554b6540278e82143c04f80310e82143c07790030e82005c7eb837f01821c8401340c1827e005c6b980c101523b02077c0af00623f5c1bf80ef1c4604ec6b594cf14261e52077d5851bc103060ad958926fe4e72057c0311fcd023eaee8ad680db4e3c39b86e907fd00c6018826700c31d042888741013d00c63a0801700c2023c08080af006203bc3a0801701821c847df83910bf22cb439e9309271e46ecaee82c30c124fcc03640af802e37dc0578405005210a40568df08203023cb0a806101361d0400b80318e421444018406d86fe01b2018c741006103bea458741002e0e440149049083614447df80930202196c78c40c18e823a340ad8fbf072217e41a5814902e23c6409889f68137005c6f5408f80c21d0400b850f011e026c04fc3910bf22c8204dc741013e026a047c741011e027e3908030811f1014047905b1d1a056c214882b21ba03bc7df408f9316023a04dc405084a208c92f80a91c6a5bdc702408f811e101421288231042497c89b95891d925bdc74c408f880a352c6658d7d19ca0dfc09f8237091601ec0ad840d03090186202808f2dca018404d80430181026e0218405002e027c0fe92ad03c610a409d80ad1a82026c78e40ad883601a4390840503b1027e02184050159026e04f975c80c35b94202801700c240fc3908029085240cc410806908360742030c405002e026c39081fd0852208c41087910fd20774034841b00c2056431141dda0ce353409d927883b320840e8c0610c461fa40acc2450aca445427483d28137356401d809b2939030e32d8f248183133ca4e40ada93a04ec0978f252d1a5bd204dc13b20dd00b6016813b2281023e3a080170a1e023c3908b5b004e1cf498487372376554416982d106920dc458486770cea2d645708a5b053e0c84b72911508f2162c1c0815902aa2d345aa95530d6607443bc408f802e023c00b901500861c02047c405215251dc6ac406fa3760b0c0f993f30c11018620d806908221c8441488210c4621bc3f4856525360f4c1f484e28063009c5ad83752376532cb67402796b63bd459040238a1605f200dc09116d2020c1ff4017804e008c00b801b00c2099417a8b0f0165008e0138017161e026c01880270c86005c2a485d900464c5497583908047009c32185d90046107401880ad03be1cbc1c84023815a009c00b8b0f0c8600c4011801b00c217641af81d90eae077c132806f0e1614f43838681011e0fbc06180c083b300c40568390839357dcb4941b5acba097a019c267006506ce11985148357126c2a54113a2d2044a0d4c6bb069d05ee20b817a833f1934b58415d81060de2031c4a100c504362948a18820b57dc31440d981061a2a060c6270255008e2ec8017004e190c011408f811e3f92056c031002e009c2a48235243a0aa4a49815d22c2009c00b85490c8608d490e94930eae0a0ca13406f85b201ba04dd3670159023e04783132172104c755408f82c2377ca8c92010f1e))))) (q (q (q (ReplayFast.packedGroup 6 0xb360548feb051210143f98e8e85933a9ca298f3282b305646ee42c18c9615e42b983f082b3347c15382c102b20b3c52986211ce10b061538ff100520f9c7f241599bba347c0ac840705823f4a0acc159059e04dc91a879110460b2416c814105990b66a7d8ea4859b48d43c888230f2a45749248424859353ec7474159854e013416794750f2a4574186813d0052056483382c92125056603482cd00d241bc8598ab302b242bc2fe973505ab56dc60342cf802e3fc2166c25b168a4482164d24928ed0b060a0956e855320ac86e88230f56497c099961b157a060c21f9412854f101ca3b42a387221c6405b42938e8219240044225844a089c714405f880a017a142c0370cf60642140c001293909f632f80170cb906c60148ff6834b1afc450842c83430f94a35417f85a24c1a090c67107710406248848b1e7502ee0148ffa80bf1024b7540098012017c7e6409f80fe06c204ec1ad06b9017e059805f009601fc004809f016202747e2812100d202ec058809f001202cc02f809d1fa23f140909513083657dc034804b0292114c90c916d02020f4c2d085170ab64f24353966f01c65b3407380f92a4230b488f81a0824300a46998405084a20ac86e88210fd2208c3dd87ab23e6012c624814908a64864a4592251e1e149410e8f7b092a055494296490c72069409040bb87aa45e41e880ba813b02c4059805f0012544c04f817f080a143413080af00d257dc20d809d1a6e415c0878425104a20ac4f391f521ba03e45d78f7f1f7e09d47898131250909d6025807f028602f492685d5073617ea04ec405084a208c92f8ab31f7d017e04f8009016602747e2840500be544ca44903704ea34c4212882b21ba09f4786928504ff04c47df427d883601a462d807f093e0ffc24f807f008e4db49da85fd089a11549f795b684eb02740049489206e027c13a8fc482430484098835684f700fc9be405f84c240d4825807500be12541a58f10813b0024164809f00123f1404e8e8102b65144698409da81a1fdc66a405fa0824fdc742405d8826122c559805d106a1744008405d82b6122c559813f106a20fc89b87e9002243749bc805d013a139c2e9818500be531c1ad889a84eb34c42028e81084a208489b933f174e4eec7864273827a1014a22949d06ee17a4001426180523f0a0bfc0091f89032637e837680130024a4480c9013e05fc130425981262b420bfc17f04b109a621080690af244541e983f106e258c2132c98b2c310986215882b21ba3f4cb1c8ef884bf57dc63b4259801209647f782592026027c12f8259088e528cab8425fa012096600494891fd252240648009013e101413a425580523f9210dcdad1ecd0566799859d20dd048e20c8d2e81930024a448fe68013048c00480c9025300a47fe41238166012c0ac80b30246002409480c8835749542ef8419093e01fc33e93ef2d7606aa094cc9b0162012cafb841b00d2086c6c4842d10521df40a4921908a61494080916d02524d2c1e9421b80d2106cafb804b085a20948fa8213025201dc08381492432114cb8880e316d645b435386810a2e0f4a109c4530201048e05981230166002404f80c90a1a084c6c4810f13ce03e47ef907306f62c82109c50d1fbe381c6bd842b027e20ac52690dd028658e467e41ddab3e50a41ae4129a52a53dc6c440098192027c0ee8009025200a469092190a9e0846014820d9b5a3da2094c029025234820ecd2950b9904a62158829242a00a47fd821b1fa900260ee80b30192027c0048129005207646af8dad1f390766215882323e6497c3a981d88253153c1ae843f005214344c5898916a63fdc09485e72ba1002604f80c901660774106400380060024ae8420d8856208c8f9925f005250642928ff70b923f52101d0c706b90776059804b03ba05661ea91790a7605620f1c35d251e13620eec1dd2a4a077410a823d03c6299a100c3390666287a0f9ce630a563b120f1d2951a5207c468141dd83ba02c20efd51b287a16e20eec0b303be027c0648405085220a490a882b21ba09340ee837b0802091488a814d0992061a0efc0c90166027c0ef824d2022381c69241df880a10a441191f324be09343a981dd9a3a381c7ee41d980523f520eacc392b3907463fe819a836f00a46ef41b182864c8c26e40c981924022070d2072736039a06bc1411d2e0ef2064c0c908a602cc1ae80c901c2076402580b12bee106c15580d7020319f41ae85432356012c03f814922da4cac0d840d780d2106c10a81d3151e05248b683d31526168423d8aa08193038405981d9009601fc28680b12bee106c03482ab03ba077c08083b11a46043c4f380f9254a462c42e80c9089e115c06a80d707a62a542ae8681149a07e41a88a9c820314341ae81df00fe04040e881f9152a0abc2828a97036e279c9038b4883a3438408781d113ce03e4952885d20e60752080c1011ad5077e10a81d31529077602591792b6601fc03485c3171a0f44903843308e60f2496781b7058e0b4c0d6838b03a907661ee928b2c5904060e8810115a107460498fd7027e29320d0c76f06764452070c0b3024603820acc0b1017709341ea80ba824702bc05840e1813e03842a792250246056485b810f1fae0dec7654159954a10fcab9845f1032207c5a14123954a1b746ae845f244a14345a640e1813e) (ReplayFast.packedGroup 6 0x110c5c685c31fbe15f4a77846f038647dc0b6816b040e0b0c01b83b3019e063c120854f037d063e19a818f07121c62161c24d279d070e7ef8b8d00d2020488a8257050609e4b968b69066a0bdc15a82f9279e00dc06781c281b7065406d82c3080e51dc6f442c3810212b464f841b2bee101c158c3af050e10fc24490d6850f13841d783552909036e2568c9f0296013c20d80690102184c06d8037240e0f4c1438c2d05a208262c2851d04110a1e20d80810c264454a64863304132d8c99941c9809e45b42278472832b013c3098195025a049422194a2824b509405e806902ba013c20d855d07a645b4227847305a6058c33c8124832b184c034815d032a08241ea8b8d0b8615f49e7877f0a9e113c06e95a12bb611cc16382790391082610482fb2e6a1bb4603420980d2057420380bd084a208c3c89279065201a40ae86130836101c21288230f2249e405e95f7031608240e491dd04ae09e41438de90aaa022a104c15d0aba0f4c05e82c705860ad41048473272219dc253947d05610ca6309841b080e1094411925f00d257dc04083271bd2018421f8457089e12d49a2872480c3013c931851b00c24a940724327858e0b14998419580d2057402795f7284a036c1ea8b8d0b8615f49e7851f22da038415a845723ba065206dc4ad0a1a013c20d80690aba0f4c8b680e101b6043c4dd42b18aba0f4c212845b104620843c887e924f2569c71d4099aa260a9c0558099064e101c214882324be47cc1584327865212b473e86d1064e0cac20b8ba904661554986832d01ba530c10c432ba61a10fcab88e78864f12b45f28e7d1bfe0cb41958326865b08dc03f841709c20ebc22b844f268a4f64307860b0ca64b92195c407084a209441591f521ba043c95980771c9e07d47224329ad32050c05e924d1fbe10fc09f95711d9e105c25287c6864f3b341918e64859349f42f64289a95249fc5c54099aa260a9c055828900aa101ca2984292542208c410925f23e644dc3a980991fb6446477b4289851237fc1268d491ee50a2614482c9175227a434a42898096599c11b86132d320a240e3c555261a03749c894c3038e0a5c2ae92d72b4a56c2144c2892ada27a476f4325889e48ba191c10f01710c4e20b83ae85934084ab68f72854f0a9c0fe82c8854f0b2405482a71bbd0bf60148efa85930b2415384070852208c8f9925f0052377c3a98fd48593101c153802906460f7417e94a9264e20948fa82c91d622ee472f42c9a95200a420388a306265a641644323864602ac2a38651009608dcb33876706b90c8e0148eb31c3a2c7401e947f1f410c4e70d956d1b910bf60148eb321aa3874ab689e91f42185c79f42c99e7a3b9cab68e488183030416482fd015237aa183c12d026650946de4301a48612d217ed24128e90bee0b3973527864452172c43f05b3013c93183b30a8e0f72164c0c1095a096c16482d9222a02a40a681a505ca0bec216882b21ba043c64f818285f705340b3842d021e20ac86e871303050b9620280a9084a208c92f8ab31bb50b6606082d905c90bce087818302371ec43d987ab23ea507408d42e5815206da171c6f706ed0b660d280c08593005c0548de9034b096ca3a8795061a1e4c8fa803b027a06920e8c7930f2a47d418681a5821e1ea49d98182833718acb9c918906b90306060815882a700a47ff414fae2647fa08fc14f08320f541e5811e829f192c20e83d5060215e41e5846f08d21ff431b913d0e6a081c94f85c6823f192c1ea8d6f03a1035e11880d6818302aca89819b018227a401481330922012c164814f1db22fdc22182371daa3a64087811f1dba194c96b8e6b175e07d43c3878b0f1a497c3dd830d242612dc83b843f06660cdcac5835c829f005c73e411f8df60dfc0d240c18336514c73f80291ce6544c0608e7b005204cc21682d910462094415925f0f5647d440e90dd2c365ab408f9285021e41dc2208077030607ec0f68153029e0e14400882d0f4a119c35684848337012ca89819b05c60b941798f61046e0254a7d8b1d021e209401e91f51de20bd603b930d0aaa4bf2179c02900fe12b400b8c111e7e1064a5094fb163a4f4c411803d1eb2497c77782ff0e92150c3ac92b085cb394c00b8e5085c700a417182c900aa0b94b4c90d885cb005c7ef8c8d027e493421f8457089e4f5c2e090ce85c70b8c172805525425a6488682ef882e0362172c2e501822c740a1803d17523dc2172c01700aa53eca2892a1104a05348fa91550c2e1f7a171c2e32d323b62171c0171fbe2fcc09f924d087e115c22785c12ae23b3a164ceb5002e3aca0cdc19b05b23bda0cdd5130052066c739840905923f52060c3d522f214ecad9807f0602030417f81a883370b8c204819b05931bf409f82c883370b947f08c3503363f72172d56d0c2e3d92171ce6f05b310b4166c82324be47cc3a942c98d8a22020cdc64b07aa35bc3fe85bd03350a266a48f7082b3347c0ac80a902b20a241648e7113d23be205cd4a901722eba164c2c902be3fba164c0a9080e0b2401e8b1d1d1e08b43fd42c982862ea47b342898512347a008c48b00210a260ac80a905123524738428982b202a414482c9059a0b3e20e80d8859b39c4a298ef885933a9c16484a5222e5142144c0a9059a0b3c00b8ea5051242b2167cf99215e3a9c859913326a9)) (q (ReplayFast.packedGroup 6 0x38d471980cb1c5e326471880d11b9a4c342aa843f0a1a043c2168825015a47d440e8e3700ee121c329859516a5034664c8e31019f07d42e640cbabee106c034808109c2043c64c8e31085a20ac3c68077175e079c6e68051018f08d4986855517760e342ae96208147005480a409d9932404a03ec8230f2247cc93c812d00f902660299478812b4f546d5407d88a64864ba084d680d710ac41590dd0ba2211403e8341066e41da011c4d7277a08648d5401d9d263e24ab690808017002c68d800b003a0982006c0ad29510016002800d28f1008602391152ad60d9c06d401d803a002c7e0401d80160264059806b003a06e44488017083601a4afb9513064a011401094632a0a0f4c36994850b424f2400b80811f7e064411e810f2b3e03447e686fd13bd008603588912a2657dc059801d03720c940228215002e03bcabe9625083601a4040846f078a008c102971509f616bc9f783170bbe4cf422b869927921a9c05183f104fa1dc488f89e503ca0082011c01d00d6544cafb81b9064a0114011407d859210b2022d52f2562115c0759484804700740359115016606e4034957d2a9e0974448841b0102008600b84ad1f7e08f409f959f03360084022925a8043012c06e80cb06ba146c01b401d895a1434059806b1122005c20d80690102544c04a807d0b86518c1e98023222a012c2568fbf23ee04fc0708021018e024c067817306c659c407c81e9003a0272067c2af01ee03f496181c0818f2d3c1b184be8043008406580c7019e0772070d1f700961bfc11e80370d22567c0658363033607a2011c0170c5a18d400487411596008a03ec095009601a4afb8081240e00dc03e8205020616bc0b984730bc2177c16880f9089e1b4c0c881af01c901f604080690096481c01b841b2bee4454b11825d0dfe3efc5b4807d27820e2c07d802101c207a404ec0e50c565ce2010c021037a0da203ec2c7032a0ad404e847320e601f43359500812b106c03495f70476057413a83470096050c04a823b010207248b680e1058e040c22b82bd2ad50276025920708e600dc219809c82db1a7c931406b80d60f545c6806901023264059804b24a20566ad993cf006e0334a75406b80d602cc0ac8fbf0cb2106c034813f02da024c2168823104a20ac92f91f323ea207486e87531e2e41848329077021e124405c840700ee060c10184b71f061f940a68543066e4454a648ad882db04fc32c804b012a10b4411882b24be47cc86e87531e2e41848329077021e124405c8407040612dc7c181bb040101ae035841b2bee02042569513075e0a1c7df843f091204fc180406b895a106c040850d02da1964004874100da008c8bd955500d5008e00487410722008a0b6c4ad02b202cca89804b083601a4afb8081027305d409c80db27d24ccc168816d16c650aa0bac41b00d2020488a818f02e60b440df816da40e11cc01b844f261a1bfa0acc1250165036e9f4841b00d257dc0408263058a078406d41258286049209cc04f0bba176c319948507a64c3490393ff006d036e1e992070d1d0266058800b8132002c06440d7827e0b8c02e4011a26e0042064c0291a41002e04c8159001602a40ac80990192035c005806904b644840a6889101b601a412d9121029a33ac91687910f56592ca3940db809e005c2568cb319921244099842d104620ac154925f21ba1a74b5684b7030a3334379837501b5035e005806904b644840b38017027212b406b83e912be122c9108d8281af34ac06b82731fb504e600b8cc519921014214882324be15ba064c15901320324a8981390015050600a8cc8827304e469684ad193e106cafb80810282101c25682b0827334b4af984ad193e052c09c8141802a34aa09cc407095a326428688d1119e05b4212888b222a208c13c949a8193544c0ac8099001634b403484ad017a057409c81672e6a509406482d4827300542568d2b01bf01a40ae80bd083632642ae812507a60304064816302ca5714239818b089e0182064c41b2bee222c88a825704f2006c04593db2bfd030664c841b00d257dc19382350aaa4b5c15a95e48017544c00580c119a6102469680170192027c69640db8c9a09aa04fc4190096050c92687cb012a115c1fc84a5052209e4a78863b0afe027a060c00b0182036c65d8cd71fbe1024b71944481b732dc6958141244208c40d040c1802e34b2005c0ab080e544c060800b0193032468e82cd0851032667189e919f9002e055951301820bbc064800b19ae337c6678ce30dfa04e41bb400b8192101c21488231042497c36695f3095a12dc0ba86fd00164a847ed40c981b6335c66f8ce3027e032206dc4ad00f6012c03f81430a1a025406f82910912099469540c1895a0304b4c832d16ea27a45bc40c18096599c0968237080e12b4b4c95f302e2070c8ec850d01b6030466f8ccf02aa296a060c40700f610a44c5975a8023056c06080108387101c66b8cef114652a206dc653085234044518ce681831864a7e409982b2030404c80a902b2030404c82a72a26036a0dfc20907a50656027920708e600dc33d844f03220ad44f240db802a036a0b6c41b00d20204309850d0146285c0c7817305a20dc4528861b02da292a0c7c2d702060f4c0b6c5850a3a19fa00dc3150dda006a06dc0692bee0204256804f032a052c64f80db07aa) (q (ReplayFast.packedGroup 6 0x7ccac48fb080fb0f5492891790a4a007c035c845043a567ca548821226e050c0298ec300d63a4a029d589011e3d42026c417278a105c06c804d1d92514c7ab404d9cee52a44109137011e3bfa015d4a9104647cc2e8803d045a44b458e8ec4803f3b246a48fb4800b014c0148fe501560014026825b002e01f4005804d000a02ac0298fe92a26007c04c809507be170c00b802b04b64454081847308660414529409584b602742028094813b3cb409780668133096c32580a504d1007e02680050156014c12d911500d2108416083df04b644540b3842100d20b04b12802904be544c00f82df0b8611a4b8a84fb012e00ec3098b3b15ba1abc1ad8099170a0ad45408af7039a0a748bb805702124994216409980ce04bc7728b911e5d02565cb842480a70134055825b000a005c0059513012a014c03ec3a900cf00ec04c405384b6014c03380df0361019e014803b013a019c1f184051e7604bc1799279029a1e4c89091f52b0d019e014803b084a208c8ff8791045e49e4097811680a700ec0338167094a44840128053024e1ea409693a880cf01f41f280810052027417f8067018204b40978c09009e4a2c229921926c202d41ee40c1829a0382033c49901020bfc2108029002e448491580250032019c0e78bed2e260ecc1dc923507ba53a42d9929f0f2e0fc421e920b09da048204ec02900760e7404cc1d124f101f601d807d02ce0264890407d813a02045de85cf093201f205ac0bf253d0276014839d2add025602680050156096c00b9115029a02541d480e0812b0134055825b222a544c0058005012a027406080df080a0f8c0a6803b016a3c02060c0df28de109c11888230f22536c93c409d885a208c3c8826d2469025612d91152bee02040b3809517da0bfc04e8b910ce64fac76f407d80fa109a04ec25b222a059c0a68891013a0f8c01d8f03016b04bc179409d876e3c0a04ac42d10461e4404e9278800b002c0268ddd012a00140db9513016a096c88a95f700d21084040804f08a6486406f80c10cfa150c19892070206036e01b81bd02e603e44f240c181be224488a80c101b610b206fc453093e05149b740db9056437441291f5029a043c5d781831b5204c46e240c1829a38e4087842b105643740c1812d26c602f440a40b584b644540a695f71122005c0b381b9016a38fc00b8325008a230c6e981f5171d02d604081b904b644540b395f7112201a45de85df0b9e2fb424c814d002e013c90c8325008a14949e480db09ae518c096851b006e02d46d5842d104620ac8f987ab21ba17bc08c8185063a5172002c0291c2e2244718825b0052385c88a814d178e2f2c04b8613021e10b4412882b104e47d486e80770306061c0f681fb013a38bc2868405000a03048178ae1139a19345488e370d7e2b8a060c05708c203ca04ec25b222a059c64f40959bc636642048427104244dc8eb814d2b3a102404a404d8016544c04e80c11bba3fa406f82551fe200a412f83df171a170c07580ef07be21ac203803b23fe0134b8040ef8836020424c83ff0bb618cc88a8039019503ae203803b01d5037e7f88ddd01be101c328803b23fe0874b8085492922194401d842523fe208c10e97010f2218441059279265204b4097813b27da3c6a03cc41b00d2020403c8469248a170a06fc0df1bb903ae09b91fe81bf101c00a842510461e441d49278818b055409882f2818302746ee8a5f1ce1027600580ab013a06c40608853244a054c014803b080e053a060c1b1018208a40148dc91c3e043c99b80b91c3503060148e1d002a387a051d57308be4f7a04ec0ab0016544c04e80a32412031406080df0fce018206fc0df084a208c3c89279025a034620d8069009e114c90c916d01a20f4c8b5911481a3013c229916d26c603441e940df880e59ea060d5131bd21f9c0628061abee106c0348081009e114c90c85510a7e195405f803701820182062d2092bee106c04084992666031406f902501cb101caec8f232add031620d808109324cccafb80c501bf515c1d740cb893211a427786550e221342062c41b0102126499985cf00d2390c71f810f080e10b44148825105621bc8fa881d21ba01dc3f2861f048a44540a681671186060a051c09d2bee106c03480812a26179490480c7018a037c028867d08a648640658543222a46ac99985e30cee028cb8a83d30aba034401b40cb8cfa57dc20d80690102114c90c854322d646ac1e993330196178c28886770145037e06280152db648d43c88823085644245c88fb8818b57dc20d808101be03140a6832508a654bc349812d01c310bc93c40c581be106c0408499266657dc034888b222a094c12b828304f218cc0bd83d305ba11a433e841b0102126499995f72bb2114c15a952f0146597431586e70a120314364836d1fc5037e20d808109324ccc2f297272431036e24c84ef09a24f2490c40d1a43205fc61640cb80a219f4afb841b00d2020490385d523564ccc2f186770c561b9c23982c702061b3c44582e12229031e00a8dea814754bc31584d0813b544c05180cb013a404caf8842510461e4493c80df17d50276065803b2bee106c034808101a22e1404e80c701b6440a063c05109c2031a06dc40721065272068c0cb0836020404e80d109c2405401d8407293a0bec5f540d1a2063ecc19190fc8197) (ReplayFast.packedGroup 6 0xc1493581cd038a1c9a056c0150302023c6f54067805200140338ffd015700a40c08dde80cf00ac05280052bb202ac7ef88c31bd202b4812825b00cd02b655a968e815709041d38181002a37ac0478c53072a0e9c1ef8c412ec22b12052c02b0156585405680b5015600ac00283a72a26029410e82331cf25d747338e79005239cc1a5807d1cfe39f41cc85d129522edc41096651c8902d601580ab2c2a02b4002802b0156029410e82332a26126405c807f1cfe18942e782ff005202d424c887f05e214240b784752cde1bcc38a80f51ce6460c4f1807d1ee102e601f8407084a208c8f98809075610fcb3786f32c4e39f205ac41d082e3ad2056cc0d00090296055948b005501ee8098017202900ae01580a900f5027e09689d480f7018403d409da4be1244a0a869a80f700146068e76805700ac002807b2dca069400b9702811f108412d80690582445203dcde300c3001401f94b880570184015800500f6023c01f92dd28e5023e80990150362023c04e8235013e52a429288230f22533c64f813b025a5c5c00680bd1fc6194cb42409f807e56aa04ed0112d4a3db2047c407011e101c21288230f22533c09685490ca208d4a48921d2512327a047c03f2402109441188250f2220248fa94cf075a04ec9438f8880f70184002803f1bc6014c03d803f060e275203dd71d29a50186b728061000a00fc6d3846480c35b940028de300a7101cac1402b800a00ac0c0803f002a38d402983e32e3a0c1ca0440538302560c71a402b800a06046d3803f08ca00140c08da7007e534c2e894a9105221bcb558821226e208c8f9803f2a3a149c29794d107322f1c6d0807b00aa0a9414a810d23ae545cb0c82ed0be20d6407682490db2198a005d4d31bc500160028d1b000a3f040028061011e002c015826100a6544cafb8421278e084a029c0172cfd002e0478061000a002c0148053034e027482486e5208d027602981a70096020420d824d278e025632c80090e8247f40368511072205f2029c02900a60254afb92090112043c8328f830172418204ad2090dca3e1406790628017023c03080050016025404e9059047215549869355085a043c41291f525fa01da04ed05b0052410c04a824d0bca52a432c809d20aa02b4004409d8052410c1269057295220ac86e8825103a47d420d8069021e01dc3f296dd048a44540a68167030609fc7894095a0b6025482b83231efd0256014904307aa37fc8bc90590a4a32e4422408f800a02ca030c0050161014e82486e5208e30c4044402b80163f1c002c02b000a347a020d53f07be03bc2e1402b800a0324002800b2a2600ac6928041023e02a400b93c71892014c7ef8ce319fa1b546c14053a91609e41488149175202a46698c492432114c0a493c70832005c20494fb1046208441591f30fd2437443b863d0c761c7c2bf855b0d4e038c0838ceb02a259241888182808300aca89800b000a34941758d2b0dca34b2015c0050016544c692802b00c2096c88a804100a219f4afb8069010210642299219020a150c8d5833127de11b421c832501b5010665b801700a63454020801d19fa04bc920808680a7544c12d9115029a047c0298b91085a208c3c8846280a74864292801d1ee2014c67d94ad045e0f8c1f28c89025e1e3c3ca85f3226a0c3408e81850642351a030cd25196e334c00e840929f6208489b8ceb289604bc1404053a57e3dc2015d513000a002c69282db00560074029808f1a561f9c0308ccf19be0674668408f88a6105c69580ab010257dc1d7405388a62dc46648cb10fce020420d83af00c100ae16d85e5003e00ac90c8525241202ac068812d2dc62114a3584051b0900ae24c84172432149466980812666173cb71924b0bdd007e6588141199500760a281d4800b002c002801d003e0954a8985ab0361007e0058005003a00ac05484191fd2023c0a4948b17520874148828b05e206d400f8ea300a6397200fc2f1003d023e0029513001600740158fe9002e01f62bc864b083201fc0a4948b051609e48f7857107e20fe42f084752dde523cba1875511d901ae24a80c48057544c054802b00d610640548149278a2ea472b8409084e208489b95891edd01ae08f80a9083201fc04f84530292522c349821d05220a2c18c8d491cf6014e0c981f503d639ba015c09f0055011617f8325008900ae73b94531dfd007600280a9000a002c00e802b0362014c014804b0292599c7fe40538052014c3728eb480a700a43728b1d007a48947d1401d800a002c00e802a809b05449c093d480573fa40a48ba905e239c400fc409163a53ec01e88212b1a3b9200ed513003a007c015804b02924864904948b1892599c5d48b6b1da60874148828b03663f7c18c81f503d500ae02a804b0292599c9e392a12035007e025801f00563b14763810f085a599c41291f5175e01dc73181e7261a03749c8402b803e012c01582331752050c0e384090f8a3d52015c0550056014c01e810f0099014e9508fb0809b4edc807402b809a00f4087840922be4464015404d9f663094196402b8812457c0a88efe803f37fc809401d809a00740a4921929162ea4292821d108a39fc02a8b1d254200f47dc401d809a017c03e8423104220ac89b90dd003a2ea40968143003e562402990fa803f3b0c9428e4c803b007c00e806b0056)))) (q (q (ReplayFast.packedGroup 6 0x2c006803f002e0524a45821d2bae10b421f8823104a1eec8fa80111ee901ae013809b003f01b4006800b003e3864b3c95f72952101c01f94d1104620948fa87bb087e0b2c9b68149011e213c0088edf1eca01ac7b7401183de28cc0748076801701b42f2801100f60044005800d00f201f401f809f26a901f600b8fe1002e087c7ba4079804e026a008c079080e5aa4292807d26aa002c02980690102087411085eb031a3f6401f840729a210fcb548525083657dc040821d05960044270922f0d020aec3bd85cc80fb003400580531fb2087c7b6407980a6009c6f1400b801601b6006805f84ce02c2005c0170016017c80a406186f658aa02fc00b007e560c202805f00ce3f6a02fc017007e003492e957d13aa04fc0998f248017002c0298fd8802300fc77f806b201d002e00694a91042002c20396a90a4a497420d808104ce00fc00b83a70a1a017c0309355047209644858ac307be16fca93864f0b7616a422d839100da072c1158acf202e004480f400b807e0034013805f295220948fa840729a210fcb54852500d2106cafb8081059648bc00584e100c24d5411c85eb031a1a0415d953480c3101ca698f6c8017101c005405fa95220a490a8830804f021400fd25d001900461cc863f09161854a5e40018002007c0138011028e03c200fc029001a34840068001002259d404c4011803e544c002800d004e00040088d1d19d600a46908131002e0e9c0a4948b00fa0a441ef8a40803f001400680270002004402381492cce05245d4801f1a55010603f8499011e0ffa00fcd2d2b52340a008c00d0132009c006800500c2003400280b500520004013800d000a0e9ca8980111a82352c00a80411fbd00460148001004e003400295131a42025c1d38041003e0294a67879110460604008404180d257dc20f8499010201041ff80790ca2176c01c922f03b6195451d85ff0196170c1e985ad0afa1aac15c816a802352a46c74001801a349405c80ad004e003400280110152017c68e801719a6102409f800102b6349a02fc005001a009c05680b90152520c0a6945519a5004605c8027001a02a406080c300be00446c78d4b17462e846c280d719c90046214882119a6004469340c3800a02b405c84a529064c7c0b483152906050c05e8047074e22749b04001884a208c415925f101243740c18107049610fc5c583ab19c6000456f40c1815a02e40af802681730034692800d000a02e465d8043189e275205cc00d196e5bec00240ad801a34940068ceb001a009c05680a913d2334a05acceb196e4ab469340ad800a003401380ad00c3005c03040ad815a34b4203842510461e44a678cb6815b1b346a1813119ed02ae69488971a41029609a8cea81335b9465b4061adce32da013cd1b001b00340028027291100ae1e985a90799009e013800d0161009e015800d002e026401380610052001401f80a51fa2109ca688829087e20cc7df80ab208a412439085f900d61d344208f0e8157003400b80a5000a0e9c04c8fd1005a1974a938061005600fc01394d1087e011c9f340a58056003400b8099004e018400283a72a26011c13080a50c9e253a052c03f2bee023c9d893148133003405880610056213c00680292a260264630808e81330184015884f2a2657dc047c1491092522a030c00d00c23f1a033c13f13a900c639786490c6d00ae00680b2804f101c202905e801b029405480a50056001401f951300ce005c0478029001a214421288230f2220241d5843f036e533c577813b10f63c72006c08f002e106c0138099001a02ac00b842510461e44a678aef0276030a006c0ad001a00c47ed40ada74a1e44a67813b1fc5026600b8099080e02ae202901c804f106c047801701020e9cb8e8027015601b4b54851107be2e3459a829705322f3c5408b37038a165472040ab811e009c32980172e3a00fc1d383df171a170c212882310120eb4292973d262a28ec28e810305a25bd40b94027874e19440138ded002e5c7401f870f084a208c415880921ba0eac1d6843f0a4a1314b9e96ef025a2d1451d40998e1e10945b09200811f023c04c80172bb200a47ff840705fa132c2124099811e00a4040841f09320ffc2ed8017007e0e9c5e08e1f01320f6c70d85832d4a52a4ad58dc9104a149411a91f52c0608d4b9e823f083e5814089816b2e762a2204cc029002e023c70f84070102107c24c83ff0bb600fc1d3865107b2043c2128823104a20248fa83ad00ee14940f385c713b24a942c5408f874e57dc020865101324b1cafb8079002e020420f849907fe176c2708039245e076c340821d26e604b490084071fc2480420395190f2a0c3404790288133005cafb8081083e12641ff85db09c200e44e5922f0d024dcc0968ddb1bd6101c212882b21ba37b4047c37f20ed019e00280670052023c05590cf01323872047c00500560294033808f1bd2406c04cc42b10461e441d494ce811f06040478099015a10148ca8de6815b06046208e38811f00540c08dea80cf001403380ab0251019e05680a500ce00ac05c80e5000a00ac052808f2a262e14aec95f7083e02d47b0924115dd023e0479024817337a4056c0a5002a00140c0951300ce2e14afb841f015a37ac05ac25b22ea589427e911509b6025c00283a7021e0f7c2e184ef09f6275c5408add1676) (q (ReplayFast.packedGroup 6 0x475f402f8002348a014c41709320ffa013c001200500860008de0803f1bec15140098842059c29b9436800b01fc02240038a221d040044001800a00040018d1e8017013c06a83b2800b000400286c1001600a40018d20801700840058037003e000c65b401fabee01a4001870d008600c400f81ab004e349a00fc01f00d2106c0408003000200142168823105247cc90a877d1a06088c29581f1005e09c42cc85cf048a159499986a32229010e025858d0836020400f8001000a099c2f28094806f000c65b801f0062213c443842c8063000c692842d10460004002801f0006497c8f981df1a3900be0008005005e007a005c00b07aa000c694400b80d20eec00180ab0006002c65b804b015e21aa005c001000a099c05980031a52170c034870d22f2012c04083d12b6606a420d84a307fe2e3400f8001000a099c2f2941b279e019c1fe4003801600c400180ba8063008400580030002001400f842d021e20a4415921521ba5a2c7ee402f844644b2005c0011c0e0012001c0030015003e00781a2800700840008029006e3f94000800504ce007c2f28031000600dc14980690246010c0008005003e00bc000800504ce0e44288801f0bca043c38189d31572083c049971f0331010e0188001006e10b4411925f1fd600047f480010746007a01bc003112200dc91280310052000c448842d1046497c01b854f154a10fc00f80431fee00c4000800504ce007c2f28ab30966012400440438052430c5c58fda8007000c02180010062000c7018001000a007c03084268007000c904805e8007000401880531c06007c2148821104a47d403585d11fd2000c7f5406b80023fc2029c031015e201401b8427104a47d441191f324be20842a78aa5087e00a400f970d0062014c7fb8ff90007122c001848c80a700a40354037806202bc02940318016008401b80310002001400f842d00c320a4415921521ba0f847e940378062482401080310002001400f803700c241a421688291056485486e83e080c30004002801f005e10b4414882b242a43740308fd2806f00c4034807f082e0004002801f04ce179402583d5076609341da83cf0a7615f40c8803680d7007c0008005219216e483c4031800200a47f2805f000200a47f28001000a00a410680290062007c2a78aa5087e3ffc7fb82891fa900c600080291fca00c402fc001000a00a4912820c806300c401040538002084400240318062010a024c6491fc500c61658001000a00a401881b900925a9c2e681ef0a9a3e72024c001000a012410e959f025a10b42e6882b04de4bda024c1b900960b2c00080050052007c21685cd1046079c0f7925f23e61af43a98fe30c923da42a7853d28c21b4a018c0291bbe0214005401f8052007c0188d20803f00a40188ffd003e012400080050062099c0298043034e4a5401482670db600a43708fd480a7012401893370085012600b8001005200c4165801f00924254029932707ba4d54993930d0aaa08e400b802919224e82029c001000a00a4018801700923e8c0f78017005210b4414921526ca41e2024c01f000200c4029804900523fdc9aa812d0472101c0148255261a10fc86b8221020101260298049000200c401494411fc9012600f80530002001401480310596099c2a4805f211a02c49868029190608e4024807f083e13842e681e70a65017e029801f0002001401882cb04ce02c42a49355025a08e4024840700fe005c014841f09c210a4411925f1fca4d5c98683ed087e0fe425d86f30782289428985bf051a48a43f54053806200040358004803f00c400f8001000a00c40148ddf080e00a4133816128dd010e00082548063008402180311a55010e00580310596010cafb8089002e012c000800504ce01b49aa805f261a01a420d95f701021384029406d802e34b400080051a4a52a4414882b242a4374681806d1a39010e018804280db087c03040438002347a018c021008600c4036824d00020014703902080db000400280310086002c0ec804b00d2020413383d502b22e3201bc03700cf03349f0404380620b2c021800b00ce57dc044406780020014133801700bf37fc0258069083657dc04081250271010e0188069083657dc04082cb09c2002c0258043261a4d54029c0cd04a1010e018800b000200146ff81d8806300047f7803100164d54000812d000a10b4087882b21ba06241bd8fd28063000410d80048017000492e80048003002c0004011883a00c2006d1cf02460f7a005c267291200a4006800b1a41003600b800b1a5a000413380b10836004432d800c804f000468e874f19d50036000800b1a3a33ac3a795f70022003400582cb011e0c0a008c00b1a4a0044010c05f0001004600680470002009c005826700d2106c1658017002233ac1108021028617f405e823902ca17ec9e786a2804f000402f800b1a4a002c006957d19d6004620385691a39003600b800b1a5a00040058cb704ce010c26993f48017014c013800b001a004470c806a804f002c01381b68023002c0068011005200fc00b806d2192019c83c406d8052101ca5496a9104614940359355047204b47fb806d04423bea036c399013901aea548829242a00a47ea88311ed1014e005801f8052005c7ff40118052002c0138e17002e014c70f400b801601ac70c806b003e) (ReplayFast.packedGroup 6 0x4fc01b404d81e205cc113804d25c500ce0b28103021200cc03d80f703de020a000c13f02b2057c0008bff0ba2219c90f8c8b22ba044c03e859d06125cd40a9405381920234059802f021e059497187b323ea26f43d8925f0186014c9aa823905e9014e058837b027e02ec2a3926300ee10fc22781ef2c3e01c402986fb268a0224035408d82ca00bc9718d65257502262a3864f24c64ae451c400f83de00f48fa87bd001d020e5ff837b2c2501fe1138276803f04940b2837b0242007c094407d86f61bf41a2407982ca1c641c880b700c31be437e811880bb1bf4118808d24361e541f4915d0779001600280e080ab127c04183ff007221ea002c01700090146150883e809b00d43d84005800a099c42b4037826a00d692f86fd099a27c2009c37b283d001606480e1000a004ca8982db006a01fc31285cf083a126417f8149291621fc5d4821d04f20a44284857108ea59bc379871501ea278c0334035802600bc13d80c08027001416d8b6702922ea406182f102ca0524023807f012e114c90c93cb02e200dc8b68013020e03e49528b690a36044417b8035026227dc4fa831b13e500d606a80cf0312035a009c16501c654e408a8013026200c608780ce802727144df847b13810016002802717ea00ba002c0050191002e3158050800b001409080050616056409c810f00aa00c40b987b501b6059409f9383059e04ca002c30b015a030c017800500ba0c2c087800b0136048c20782cf006a0134068400b821e001402e801307ba0b6c03f82ff2b6605941678035151a1bf4005401386160084a3f8165032a019a002c05d2a260c2c07e802f00f20474091816900aa00140b282cf00c205ec068803d045a07d4295915502a254ac6a2878707c6004c5b74079804203bc087805502ca0b3c03c8151280e167203cc16b01d2001406b852b22aa065c3c3405d8616024403c810d011205d403e815b02ca04fc559805d106e4e72086c05527a65624096879f23ea043408e812317524554030410d81de4f4a03cc113022e043408780790f6a035203cc165032a185c03c4091861603f4048811f0112212c052411fa7a656243cf88172ae6026c077c13f02c9024628681130156045c086840f021e2eb406a8165027e06340a68143012203e44dd40ad806203c40af80ef021e047c056840f10362eb407980d902ca04fc88c818c823f043c018811f01e60bbc3da80d8823f043c9e993b7025a04fc01e8ba91ec903f6a89811e81c300c4057403782a200da06ec143017a296437180508123050c05e8127012255aa018c03110ad0116087926680630c2c018404382760592018c415005e01140878031004208dca45822100862fd45d680e08087043c07e804301a100c6017810f008a1054a89802102ee00c45d68555261a08dcacf80b104420374227816b27220a5c9a140318042011404b802728ce00c20bbc415005e043c0108045046e063c5d6822101bd01160c88021005e01140818bf503320482022c191005e01145fa80c2808b00bc087819100420114119948b01fa00fc13d9707022e05340a8948301a1011602a804500c205dc07e4199a26201120c8c021005e10540c8810f02ca066409f8bad031a4f4c2794199812e048402293a300610646010802f082a043c0b28191027e2eb40c693d3029a06541878ba90286037a0cac6fd027e00f4953878724be065ca1e84ba8323063c119948b004d063e0228026831b4e048eb400b948a002c4ed406f93f64bd2028c05100dd062e33686650cd6199c9f140b18aa2115c931408d84620232022c0450041010e01f8042808b0bc420a818a806f056c06a4031806e00c2021c1512e0d00de89880b0806302c4b0a818d008600dc087803102ca08b402281f50a5601dc1238786831b06341ef839529160524148816505e2019c05d8a412cd60f7cb90418d882a31240c5c067005e037c087803d02a2457a0c4c03d276d0446343811082ef05dcade4001800208920c2c0010bad05fe00081d2806b000401a417d800258020bdc00106e505d60008b9482e70004878416f800243ba0b5c001181505a60008c9682cb00047eb416180022f0a0afc0011c5505760008bc482b300047144153800236ca0a7c0011c59051e0008ca4828b00046504141800243b209cc0011ae104de00090bc826b00048044133800243a2094c00121e5049600090508247000471141218002438a08ec00121c1046600090e6822f000486f411380023892086c0011ad904260008d4e8207000484e41018002422a07ec001213103de000909e81e7000487540f1800235ca077c00121c903b600090f481d7000482640e980023d22072c001188d03860008f2881bf000477e40db80023d2a06cc0011e99035e0008ee881ab00047a340d180023d12067c00119e903360008f368197000478840c980023f12062c0011fe9030e0008fe68183000480240bb8002401a05cc001201902d60008e74815f000480540ad800242fa055c001217102960008d5c813f000485d409d8002385204dc001216d02660009040812b0004640409380024302044c0011ad501f60008b9880f700047c8407980023ea2036c0011ef901ae0008fae80cf00047b5406180023e9a02fc0011b95014e0008c2280930004713404580023af2021c0011cc100de0008cda8063))) (q (ReplayFast.packedGroup 6 0xe600080ea806f0004065403384ba0132018c001072100a6000823c804f0004064401d8002026200ac0010429004e000806c801b106c026400980d20132002c10f000a028c86290d5002641d2002d0f7220e004c7ed4001809a55940028017001a009c20f801b2a260004283831305b1000600080df018600240268005002e0034013801b00e2544c057806703fa00e4062922f0051002600280170012006c00680850002064c0b294e102fa54cc3ca830d239a00bc0878c1d0171003600080df001a0302002c005009a04d40048085002a02ba002c005018a0134017810f0012096c01d8031025e021c3ca830d222a05340c14005809a544c09a8009000200bc1dd8181018600740b5800514625cbc06881cf01ad0076017800900760072018c00101bd007609793ae801b0024097802f007612549428155023500260258020800b013402280018096008400e8165000a00bc01d8001002e030c09d80870f2a0c34004814d03024e740944009809a0594000813b005e00ec043879323ea096cac39120800301340259513004e006c000800d00aa0022000c001029a00bc01d8165027646449ce4001809a5674000401d803a01340188017000100c60258165000a00bc09a8031023201740a74031800a059409a80610e320dfc2898b2505322d62006c04d000a00340764009809a001400480ec804f0194026400d83fa024a004c01502510016004800500361434326804b001a059400b8241004e2b42006c04d02ca0024002804b2a26006c326825b0ae2108405380170a1a00bc0188069222a45d411d814d23ba0e1cb828773053600cc00680370d3a1b0c0f4871b2bda178431e4037809a193412d829b05be064c309802f04ce1ddc3ba872b151a48ec38d81d729ce1a0c15b83c513c207b457c82b30fb21f24570806f06a60d345804033809a108433085790d8e171491d877680630134002801b0c9a096c2b882672a26064c0048421014e005c309850d08ee00c42c686610416085c1c38fab0e62434405282df0d8e1ddc546871b13c21a0c15b8ae1039a07fc3e087c30f921f6c03782b306a62ba2018c04d02ca193412d85710c26544c04a83dd2e0a2b745408b310d6600c41c4911f051e53fc34e86cf0d320702018c1cd005e099c3b98b13160e0d34173829f063e0c6c3e68a3f15ee042c06989d6801b047401b8048800b001400e80c3001a0594026959d029a00c40548032806300bc087813b0155003602686530112544c0b28055009a0014017810f04ce023400e80c3007e002401893ad013a04ec9dd80aa800b007402680a9001200bc061803f0086044c00293ad0139001602680090152099ca89864d04b615c421080a70186010c017810f015a005c0ac815d02c2184c0349115001a0534239866b0cf6041402f85610a6245644068811061a1e340c395bd00ee0b9c02c8057000a2b92056c04d005e044c01f843f25fe20bc22f94f90139010e061802f021e56740a68043015745040c140a7809a0b1c1698163227d029602691dd227d025602682d10f7202540cf4089809a01ec0fe87ed0289019603d81fd0289017609f803b00b9009629681f5140900664f689eb0e8a274a004c04d094a059c05580a7004a006403480650256000412d8009191e474c33b808907ba029432580b106d602b2058c3f10b460ee2044c04d0156029c0328069094a000400491d300320ecc02680ab0002029c0548017004a5cdc096802f0186059405881590112048a058c18110f2111c09040ad809a059c252947a8157576402640a7809a0fd412d801a814b013403483d8802704fc0094037827a00da04bc37b0a4a587203fc1f9137a49c403f40958bbe161a048ca8d02da1c6a046c0c9009702a40264023802e006c0a480170036012c026959f011a0d741d9853f0aa2151c30383dd00d20aac011408d802e114c00d408b802e029c00d4089827e48fa039c05b007e0dec93980728107586c41b92b281031ad435b817906da051a008c575002101f610a817f138d000e2d9800280f757dc04a40718102213202ac41b00a900a620d8235010200a427093450b360aecaf281da800b0014817406f800a093a00dc005003501ae397829280a703fc1428c8e809b001405a404581b207f40664037885e51d201ac005002e006a013c1350462008200dc0b50003009c00080a9003500ce06381588037000400d80af002a04d200dc01b006a00dc09e887d007651d43c991f5247a040404a879522ba544c04080b105b210fc227806f096a4d144308030803700840178033017a57dc20d9513027a043ca3a879510fa0c340c1814d1476222c88a82570116030c05e80b10a7e006cb5c403582be07f404e4033804204f40198035006f03c40fe80a4806b00eca3a87930f2a21f48fa915d247a033408082e52c3500ce017814b01be059401d813d092251d4022878f143a44d419b8321256e053451d9115141e095c5b4403181e607f40554001804e03240b296a100a6000409f80750066030c018804d026a2ffc11385d10fe2219c1ee915d0f9e5162018c16500ea030c019837b027e020420d941b0016196401880f102e605bc0fc8227006a1cb2018c16506f604fc09a86fd044e07dc4d489ab165603749c68243223e124401889ee8067059401980370f624b8c0174037830a) (q (ReplayFast.packedGroup 5 0x3400480050186015c00b800f005e544c02580410292522c003864f0056002c302810f0a22162401880b901f60062007c005018600d402b400ba5fe11cc2fb84370075001e0018001009a0104047802d007602e46e884c4800b000c03292090035000e0258003000a015c06184530ada522c90c8149008e0004026800b013e003402f83bf000e3dc2005c0050006015c061948b2432055c0178007001607e403384530ada312490c948b0292011c000804d0cfa11fc2a181bb035a059402e91ab06f659bc88f918d231d002e229856d243205240238001009a0074009800d0cfa150c9e2805f22da4da2003c19300060014014948a800b000c017948b0292008c04581651c32030c00a806f01be02ec03381311412180c0124003806a015c061804702ca000c02c802f0002013400d800706ba4cf421f844f00aa1224007800b06f6001437e813f00a212e2007c001009a113c00d8055091210fc0048165007e010c37e813f0972043c41c881d0906116ca829485264601a401b80830071001e013852502ca00bc003800b82420afc0a0400786f600bc03c8005823a043c03f4003805e015c000809f003a026c09b810103f2089c37e8097253900060138003003605941bd80730096013c00383bb005e0f741d9844f087e4a7401180030002150c007810f0146001403f8132800305941bd8007077600bc037801507ba29d403a810f0001001e005800300e6012c00d802307760594014837b030a567c0969513003e01dc324806b00d2024400380210bbe0042010c069009e52143b495b301621284031932b009200cc029401f80e2007a005c00300e6012c00d804500460eeca2c853d02ca002c227837b001e01dc28686dd00622c9458f806108be04ca007c073031601a4a8980e50d01001e0368080800701ec010807307764894033948b043a0524039845325b64a2c90c8525009e00bc02d83bb03de28cc3c387bb000e0ab407380bf000602bc072804500be0cfa001d48b043a01cc90c8525005e00f40f7928b001e1f4c432814908a65a5401181350176078cb0580030a1202e2039c02f018601f40f78165043e01ca03ec0c300ae019c01a80c300ae3864025407b810a012a03cc227027e1bf497189f10f61013603d804c8003000403e40038002000a029d56500a501ae000806a80ef00041494075800249da005d5650015007e000801e80e3000403c406f800205fa036c00105d101a60dc804c80cb2244026405faaca1a4a02ed5650d0d0166155804c80af0134000807480ab55949f7404b800202ca024c0a100990116210804c80870004092403f80023f1a01dd56507fd) (ReplayFast.packedGroup 0 0x203140018001009a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37717 : (runProg 6 (evenMask 217) (s37717,get4 s37717 0) p37717).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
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
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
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
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6409 := (m.poolC false [20, 33] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 33] [58] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6435 := (m.poolC false [20, 51] [58] 0 0 (by decide))
  have Z6437 := (m.poolC false [20, 53] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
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
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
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
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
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
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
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
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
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
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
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
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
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
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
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
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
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
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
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
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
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
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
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
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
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
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h36 h38 h44 h48 h56 h68 h72 h74 h80 h85 h94 h102 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37717 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3616,(R (R Z7604 u21 21) u85 85),(R u1 Z3 1)⟩,⟨Z1013,(R Z5078 u36 36),Z1013,Z1013⟩,⟨Z1958,(R Z6250 u94 94),Z1958,Z1958⟩,⟨Z2790,(R Z6988 u94 94),Z2790,Z2790⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3859,(R Z7719 u94 94),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1234,(R (R Z5375 u36 36) u48 48),Z1234,Z1234⟩,⟨(R u44 Z2239 44),(R Z6572 u104 104),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2945 121),Z7108,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4312,Z7839,(R u91 Z555 91)⟩,⟨(R u91 Z1428 91),(R Z5656 u48 48),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2431,(R Z6778 u68 68),Z2431,Z2431⟩,⟨Z3180,(R (R Z7327 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R Z4636 u56 56),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u16 Z1625 16),(R Z5984 u68 68),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2639,(R Z6874 u68 68),Z2639,Z2639⟩,⟨Z3339,Z7507,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3689,(R (R Z7627 u21 21) u85 85),(R u65 Z23 65)⟩,⟨Z1107,Z5125,Z1107,Z1107⟩,⟨(R u101 Z2000 101),(R Z6370 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2830 u56 56),Z7008,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u72 Z332 72),Z3888,(R Z7747 u104 104),(R u72 Z332 72)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5412 u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2313 101),(R Z6624 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2978 121),Z7132,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z644,Z4412,Z644,Z644⟩,⟨Z1504,(R (R Z5734 u48 48) u56 56),Z1504,Z1504⟩,⟨(R u121 Z2532 121),(R (R (R Z6809 u21 21) u68 68) u85 85),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3219,(R Z7349 u94 94),Z3219,Z3219⟩⟩,⟨⟨Z905,Z4700,Z905,Z905⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6021 u68 68),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2675,Z6895,Z2675,Z2675⟩,⟨Z3386,Z7536,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3750,(R Z7652 u104 104),(R u1 Z41 1)⟩,⟨(R (R Z1146 u85 85) u94 94),(R (R Z5153 u36 36) u56 56),(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R u44 Z2118 44),(R (R (R Z6417 u21 21) u85 85) u104 104),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2858,Z7033,Z2858,Z2858⟩⟩,⟨⟨(R u65 Z447 65),Z4144,(R Z7775 u104 104),(R u65 Z447 65)⟩,⟨(R u91 Z1378 91),(R Z5465 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2359,(R (R Z6723 u68 68) u104 104),Z2359,Z2359⟩,⟨Z3074,(R Z7150 u104 104),Z3074,Z3074⟩⟩,⟨⟨Z691,Z4512,Z691,Z691⟩,⟨Z1520,(R Z5776 u36 36),Z1520,Z1520⟩,⟨Z2574,(R (R Z6830 u68 68) u94 94),Z2574,Z2574⟩,⟨Z3264,Z7368,Z3264,Z3264⟩⟩,⟨⟨Z931,Z4929,Z931,Z931⟩,⟨(R Z1787 u36 36),Z6068,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2693,(R (R Z6946 u21 21) u85 85),Z2693,Z2693⟩,⟨Z3508,(R (R Z7568 u21 21) u85 85),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3810,Z7682,(R u1 Z101 1)⟩,⟨(R Z1195 u85 85),Z5316,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u44 Z2177 44),Z6460,(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨(R u57 Z2914 57),(R Z7087 u104 104),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u74 Z507 74),Z4212,(R Z7804 u104 104),(R u74 Z507 74)⟩,⟨(R u27 Z1395 27),(R (R Z5568 u48 48) u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2401,(R Z6744 u68 68),Z2401,Z2401⟩,⟨(R u121 Z3136 121),Z7308,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z744,(R (R Z4564 u36 36) u48 48),Z744,Z744⟩,⟨(R u91 Z1584 91),(R Z5852 u48 48),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2592,(R Z6851 u68 68),Z2592,Z2592⟩,⟨Z3304,Z7395,Z3304,Z3304⟩⟩,⟨⟨(R u91 Z980 91),(R Z5029 u48 48),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1878 37),Z6115,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u101 Z2740 101),(R (R (R Z6963 u21 21) u85 85) u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3570,(R (R (R Z7586 u21 21) u85 85) u94 94),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3633,(R (R (R Z7609 u21 21) u85 85) u104 104),(R u1 Z7 1)⟩,⟨Z1026,(R Z5084 u56 56),Z1026,Z1026⟩,⟨(R u37 Z1962 37),Z6260,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2800 u102 102),(R Z6993 u104 104),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3864,(R Z7728 u94 94),(R (R Z270 u8 8) u38 38)⟩,⟨Z1238,(R Z5379 u36 36),Z1238,Z1238⟩,⟨Z2276,Z6589,Z2276,Z2276⟩,⟨(R u57 Z2950 57),Z7113,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4332 u36 36),Z7844,(R u16 Z570 16)⟩,⟨Z1447,(R (R Z5689 u48 48) u56 56),Z1447,Z1447⟩,⟨Z2464,(R Z6796 u68 68),Z2464,Z2464⟩,⟨Z3192,(R (R Z7331 u21 21) u85 85),Z3192,Z3192⟩⟩,⟨⟨(R (R u16 (R Z803 u8 8) 16) u48 48),(R (R Z4657 u48 48) u56 56),(R (R u16 (R Z803 u8 8) 16) u48 48),(R (R u16 (R Z803 u8 8) 16) u48 48)⟩,⟨Z1650,(R (R Z5988 u68 68) u94 94),Z1650,Z1650⟩,⟨Z2645,(R Z6878 u68 68),Z2645,Z2645⟩,⟨Z3353,(R Z7516 u94 94),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3694,(R (R Z7632 u21 21) u85 85),(R u65 Z27 65)⟩,⟨Z1111,(R Z5138 u36 36),Z1111,Z1111⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),Z6384,(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56)⟩,⟨Z2836,(R Z7013 u104 104),Z2836,Z2836⟩⟩,⟨⟨(R u72 Z382 72),(R Z3934 u36 36),Z7757,(R u72 Z382 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5433 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2322 101),Z6660,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2982 121),Z7136,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z669,(R Z4444 u48 48),Z669,Z669⟩,⟨Z1508,(R Z5747 u56 56),Z1508,Z1508⟩,⟨Z2553,(R (R (R Z6814 u21 21) u68 68) u85 85),Z2553,Z2553⟩,⟨Z3237,(R Z7354 u104 104),Z3237,Z3237⟩⟩,⟨⟨Z913,(R Z4713 u56 56),Z913,Z913⟩,⟨(R (R Z1733 u36 36) u38 38),Z6038,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2679,Z6918,Z2679,Z2679⟩,⟨Z3441,(R Z7541 u104 104),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,Z7658,(R u65 Z67 65)⟩,⟨Z1167,(R Z5165 u48 48),Z1167,Z1167⟩,⟨Z2134,(R (R Z6426 u21 21) u85 85),Z2134,Z2134⟩,⟨Z2890,Z7059,Z2890,Z2890⟩⟩,⟨⟨(R u74 Z489 74),(R Z4152 u36 36),Z7785,(R u74 Z489 74)⟩,⟨(R u91 Z1382 91),(R (R Z5469 u36 36) u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2367,(R Z6728 u68 68),Z2367,Z2367⟩,⟨(R Z3099 u108 108),Z7161,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u74 Z715 74),(R Z4528 u48 48),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1553,(R Z5789 u48 48),Z1553,Z1553⟩,⟨Z2580,(R (R Z6836 u68 68) u94 94),Z2580,Z2580⟩,⟨Z3277,(R Z7373 u104 104),Z3277,Z3277⟩⟩,⟨⟨Z935,(R Z4945 u48 48),Z935,Z935⟩,⟨Z1811,Z6078,Z1811,Z1811⟩,⟨Z2697,Z6950,Z2697,Z2697⟩,⟨Z3536,(R (R Z7573 u21 21) u85 85),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3816,(R Z7691 u94 94),(R u65 Z127 65)⟩,⟨Z1202,Z5341,Z1202,Z1202⟩,⟨Z2207,Z6480,Z2207,Z2207⟩,⟨(R u121 Z2932 121),Z7092,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u74 Z511 74),Z4248,(R Z7809 u104 104),(R u74 Z511 74)⟩,⟨(R u27 Z1400 27),(R Z5591 u48 48),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2407 u48 48),(R Z6765 u68 68),(R Z2407 u48 48),(R Z2407 u48 48)⟩,⟨(R u121 Z3143 121),(R Z7312 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z766,(R (R Z4576 u36 36) u56 56),Z766,Z766⟩,⟨(R u91 Z1591 91),(R Z5869 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2600,(R Z6855 u68 68),Z2600,Z2600⟩,⟨Z3309,(R (R Z7492 u21 21) u85 85),Z3309,Z3309⟩⟩,⟨⟨Z992,(R Z5039 u48 48),Z992,Z992⟩,⟨(R u37 Z1885 37),Z6136,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2762,(R (R Z6968 u21 21) u85 85),Z2762,Z2762⟩,⟨Z3577,(R (R Z7591 u21 21) u85 85),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3641,(R (R Z7619 u21 21) u85 85),(R u1 Z11 1)⟩,⟨(R Z1036 u68 68),Z5091,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u37 Z1972 37),Z6284,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2805 u102 102),Z6998,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u72 Z285 72),Z3875,Z7737,(R u72 Z285 72)⟩,⟨(R u72 Z1243 72),(R Z5390 u48 48),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u37 Z2285 37),Z6596,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2954 57),(R Z7119 u94 94),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),Z4360,Z7850,(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨Z1470,(R Z5709 u36 36),Z1470,Z1470⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),(R Z6801 u68 68),(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,⟨Z3201,(R Z7335 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R Z878 u85 85),(R Z4668 u48 48),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5994 u68 68),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2651,(R Z6882 u68 68),Z2651,Z2651⟩,⟨Z3373,(R Z7523 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3727,(R Z7641 u94 94),(R u65 Z31 65)⟩,⟨Z1115,Z5142,Z1115,Z1115⟩,⟨(R u57 Z2070 57),(R (R Z6404 u21 21) u85 85),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2841,Z7023,Z2841,Z2841⟩⟩,⟨⟨(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104),(R Z4084 u36 36),Z7763,(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104)⟩,⟨(R Z1330 u10 10),(R Z5444 u36 36),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2348,(R Z6713 u68 68),Z2348,Z2348⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7141,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u16 Z674 16),Z4460,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1512,(R (R Z5761 u36 36) u48 48),Z1512,Z1512⟩,⟨Z2560,(R Z6819 u68 68),Z2560,Z2560⟩,⟨Z3246,Z7359,Z3246,Z3246⟩⟩,⟨⟨Z920,Z4724,Z920,Z920⟩,⟨Z1752,Z6048,Z1752,Z1752⟩,⟨Z2684,Z6923,Z2684,Z2684⟩,⟨Z3470,Z7552,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3780,(R Z7664 u104 104),(R u65 Z71 65)⟩,⟨(R Z1174 u21 21),(R Z5177 u48 48),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨Z2160,(R (R Z6437 u21 21) u85 85),Z2160,Z2160⟩,⟨Z2898,Z7065,Z2898,Z2898⟩⟩,⟨⟨(R u74 Z496 74),(R Z4163 u48 48),Z7789,(R u74 Z496 74)⟩,⟨(R u91 Z1387 91),(R (R Z5490 u48 48) u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2376 u102 102),(R Z6734 u68 68),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R Z3103 u108 108),Z7165,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u16 Z726 16),(R Z4540 u56 56),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u27 Z1560 27),Z5829,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2584,(R Z6842 u68 68),Z2584,Z2584⟩,⟨Z3291,Z7383,Z3291,Z3291⟩⟩,⟨⟨(R u27 Z954 27),Z4988,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1815,Z6086,Z1815,Z1815⟩,⟨(R u37 Z2703 37),Z6955,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3546,(R (R Z7577 u21 21) u85 85),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3830,(R Z7699 u94 94),(R (R Z163 u8 8) u36 36)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5356 u48 48),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2217 u108 108),(R Z6497 u94 94),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2936 121),(R (R Z7097 u21 21) u85 85),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4272,(R Z7815 u104 104),(R u27 Z531 27)⟩,⟨(R u27 Z1404 27),(R Z5601 u48 48),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2417,(R Z6769 u68 68),Z2417,Z2417⟩,⟨Z3155,Z7318,Z3155,Z3155⟩⟩,⟨⟨(R Z772 u80 80),(R Z4588 u36 36),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u91 Z1598 91),(R Z5956 u68 68),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2616,(R (R Z6860 u68 68) u104 104),Z2616,Z2616⟩,⟨Z3313,(R (R Z7497 u21 21) u85 85),Z3313,Z3313⟩⟩,⟨⟨Z1002,Z5054,Z1002,Z1002⟩,⟨(R u101 Z1896 101),Z6159,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6973,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,⟨Z3593,(R (R Z7595 u21 21) u85 85),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3647,(R (R Z7623 u21 21) u85 85),(R u65 Z19 65)⟩,⟨(R Z1040 u68 68),Z5115,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u101 Z1996 101),(R Z6358 u94 94),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2821,Z7004,Z2821,Z2821⟩⟩,⟨⟨(R Z322 u8 8),Z3882,(R Z7742 u104 104),(R Z322 u8 8)⟩,⟨(R u72 Z1247 72),(R Z5401 u48 48),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u101 Z2304 101),(R Z6617 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2974 121),(R Z7126 u94 94),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z639,(R Z4384 u36 36),Z639,Z639⟩,⟨(R (R Z1498 u85 85) u94 94),(R (R Z5713 u36 36) u56 56),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R u121 Z2519 121),(R Z6805 u68 68),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R Z3208 u94 94),Z7341,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z896,Z4684,Z896,Z896⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z5999 u68 68) u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R Z2670 u36 36) u56 56),(R (R Z6888 u21 21) u85 85),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3380,Z7529,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z35,Z3745,Z7647,Z35⟩,⟨Z1140,Z5146,Z1140,Z1140⟩,⟨(R u121 Z2106 121),(R (R Z6410 u21 21) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2854,Z7027,Z2854,Z2854⟩⟩,⟨⟨(R Z429 u10 10),Z4112,(R Z7771 u104 104),(R Z429 u10 10)⟩,⟨(R u74 Z1349 74),(R Z5457 u48 48),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R Z2354 u38 38),(R Z6719 u68 68),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7146 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z681,(R Z4488 u48 48),Z681,Z681⟩,⟨Z1516,(R (R Z5772 u36 36) u48 48),Z1516,Z1516⟩,⟨Z2568,(R Z6824 u68 68),Z2568,Z2568⟩,⟨Z3259,Z7364,Z3259,Z3259⟩⟩,⟨⟨Z926,(R Z4911 u36 36),Z926,Z926⟩,⟨(R Z1763 u102 102),Z6061,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2688,Z6928,Z2688,Z2688⟩,⟨Z3475,Z7559,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3789,Z7675,(R u1 Z91 1)⟩,⟨Z1183,(R Z5188 u56 56),Z1183,Z1183⟩,⟨(R Z2164 u108 108),Z6454,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R Z2908 u104 104),Z7083,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u74 Z500 74),Z4180,Z7794,(R u74 Z500 74)⟩,⟨(R u91 Z1391 91),(R Z5499 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2381 u102 102),(R Z6738 u68 68),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u57 Z3111 57),Z7170,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u16 Z731 16),(R Z4556 u36 36),(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R u27 Z1570 27),(R (R Z5848 u48 48) u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2588,(R Z6846 u68 68),Z2588,Z2588⟩,⟨Z3298,Z7389,Z3298,Z3298⟩⟩,⟨⟨(R u91 Z971 91),(R (R Z5017 u36 36) u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),Z6098,(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨(R u101 Z2729 101),(R (R Z6959 u21 21) u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3563,(R (R (R Z7582 u21 21) u85 85) u94 94),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3839,(R Z7703 u94 94),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u72 Z1230 72),(R Z5369 u56 56),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2222,Z6546,Z2222,Z2222⟩,⟨(R u121 Z2941 121),(R (R Z7102 u21 21) u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4296,Z7834,(R u91 Z546 91)⟩,⟨(R u91 Z1424 91),(R (R Z5634 u48 48) u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2424,(R Z6774 u68 68),Z2424,Z2424⟩,⟨Z3173,(R (R Z7322 u21 21) u85 85),Z3173,Z3173⟩⟩,⟨⟨(R u16 Z778 16),Z4612,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u16 Z1618 16),(R Z5968 u68 68),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2626,(R Z6870 u68 68),Z2626,Z2626⟩,⟨Z3319,Z7502,Z3319,Z3319⟩⟩,⟨⟨Z1008,Z5064,Z1008,Z1008⟩,⟨(R u101 Z1901 101),Z6237,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2783,(R Z6982 u94 94),Z2783,Z2783⟩,⟨Z3602,(R (R Z7600 u21 21) u85 85),Z3602,Z3602⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3619,(R (R (R Z7606 u21 21) u85 85) u104 104),(R u1 Z4 1)⟩,⟨Z1016,(R Z5081 u48 48),Z1016,Z1016⟩,⟨(R u37 Z1959 37),(R Z6252 u94 94),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2792,(R Z6989 u94 94),Z2792,Z2792⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3860,(R Z7720 u94 94),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u72 Z1235 72),(R Z5376 u36 36),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R (R u44 (R Z2245 u36 36) 44) u48 48),Z6580,(R (R u44 (R Z2245 u36 36) 44) u48 48),(R (R u44 (R Z2245 u36 36) 44) u48 48)⟩,⟨Z2946,Z7109,Z2946,Z2946⟩⟩,⟨⟨(R u91 Z557 91),Z4320,Z7840,(R u91 Z557 91)⟩,⟨(R u91 Z1429 91),(R Z5659 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2432,(R (R (R Z6793 u21 21) u68 68) u85 85),Z2432,Z2432⟩,⟨Z3181,(R (R Z7328 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨(R (R u16 (R Z799 u8 8) 16) u48 48),Z4640,(R (R u16 (R Z799 u8 8) 16) u48 48),(R (R u16 (R Z799 u8 8) 16) u48 48)⟩,⟨(R u16 Z1626 16),(R (R Z5985 u68 68) u94 94),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2641,(R Z6875 u68 68),Z2641,Z2641⟩,⟨Z3341,Z7509,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3690,(R (R Z7628 u21 21) u85 85),(R u65 Z24 65)⟩,⟨Z1108,Z5127,Z1108,Z1108⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),(R Z6372 u104 104),(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56)⟩,⟨(R Z2831 u56 56),(R Z7010 u104 104),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u72 Z334 72),Z3890,Z7754,(R u72 Z334 72)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5413 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2316 101),(R Z6626 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2979 121),Z7133,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z647,Z4416,Z647,Z647⟩,⟨Z1505,(R Z5735 u48 48),Z1505,Z1505⟩,⟨Z2537,(R (R (R (R Z6810 u21 21) u68 68) u85 85) u104 104),Z2537,Z2537⟩,⟨Z3233,(R Z7350 u94 94),Z3233,Z3233⟩⟩,⟨⟨Z906,Z4704,Z906,Z906⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6023 u68 68),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2676,Z6897,Z2676,Z2676⟩,⟨Z3390,Z7537,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3752,Z7654,(R u1 Z42 1)⟩,⟨(R Z1147 u94 94),(R Z5154 u36 36),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u44 Z2119 44),(R (R (R Z6418 u21 21) u85 85) u104 104),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2886,Z7034,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z450 65),Z4146,Z7782,(R u65 Z450 65)⟩,⟨(R u91 Z1379 91),(R (R Z5466 u36 36) u48 48),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2361,(R Z6725 u68 68),Z2361,Z2361⟩,⟨Z3091,Z7158,Z3091,Z3091⟩⟩,⟨⟨(R u74 Z702 74),(R Z4516 u36 36),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1522,(R (R Z5779 u36 36) u56 56),Z1522,Z1522⟩,⟨Z2577,(R (R Z6833 u68 68) u94 94),Z2577,Z2577⟩,⟨Z3265,Z7369,Z3265,Z3265⟩⟩,⟨⟨Z932,(R Z4933 u56 56),Z932,Z932⟩,⟨(R Z1788 u36 36),(R Z6069 u104 104),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2694,Z6947,Z2694,Z2694⟩,⟨Z3509,(R (R Z7569 u21 21) u85 85),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3811,Z7683,(R u1 Z103 1)⟩,⟨(R Z1196 u85 85),(R Z5317 u36 36),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2179 44),(R Z6464 u104 104),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u57 Z2929 57),Z7089,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u74 Z508 74),(R Z4216 u36 36),(R Z7805 u104 104),(R u74 Z508 74)⟩,⟨(R u27 Z1396 27),(R Z5569 u48 48),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2403 u48 48),(R Z6745 u68 68),(R Z2403 u48 48),(R Z2403 u48 48)⟩,⟨(R u121 Z3137 121),(R Z7309 u94 94),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z761,(R Z4568 u36 36),Z761,Z761⟩,⟨(R u91 Z1585 91),(R Z5853 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2593,(R Z6852 u68 68),Z2593,Z2593⟩,⟨Z3305,(R (R Z7489 u21 21) u85 85),Z3305,Z3305⟩⟩,⟨⟨(R u91 Z982 91),Z5034,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1879 37),(R (R Z6118 u21 21) u85 85),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2748 u85 85),(R (R Z6965 u21 21) u85 85),(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3572,(R (R (R Z7587 u21 21) u85 85) u94 94),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3635,(R (R (R Z7610 u21 21) u85 85) u104 104),(R u1 Z8 1)⟩,⟨Z1028,Z5085,Z1028,Z1028⟩,⟨(R u37 Z1969 37),(R Z6264 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2802 u102 102),Z6995,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3866,(R Z7733 u104 104),(R (R Z271 u8 8) u38 38)⟩,⟨(R u72 Z1239 72),(R Z5380 u36 36),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u37 Z2278 37),Z6591,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2951 57),Z7114,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u44 Z574 44),(R Z4341 u48 48),Z7845,(R u44 Z574 44)⟩,⟨Z1450,(R Z5691 u48 48),Z1450,Z1450⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6797 u68 68),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3195,(R Z7332 u94 94),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4659 u48 48) u56 56),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5989 u68 68),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2646,(R Z6879 u68 68),Z2646,Z2646⟩,⟨Z3355,(R Z7519 u94 94),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3696,(R Z7633 u94 94),(R u65 Z28 65)⟩,⟨Z1112,Z5139,Z1112,Z1112⟩,⟨(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56),Z6391,(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56),(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56)⟩,⟨Z2837,(R Z7014 u104 104),Z2837,Z2837⟩⟩,⟨⟨(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104),Z4052,Z7759,(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5436 u48 48),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2325,Z6664,Z2325,Z2325⟩,⟨Z2998,(R Z7137 u104 104),Z2998,Z2998⟩⟩,⟨⟨Z670,Z4448,Z670,Z670⟩,⟨Z1509,(R Z5748 u56 56),Z1509,Z1509⟩,⟨Z2554,(R (R (R Z6815 u21 21) u68 68) u85 85),Z2554,Z2554⟩,⟨Z3239,Z7356,Z3239,Z3239⟩⟩,⟨⟨Z914,(R Z4715 u56 56),Z914,Z914⟩,⟨(R (R Z1734 u36 36) u38 38),Z6040,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2680,(R (R Z6919 u21 21) u85 85),Z2680,Z2680⟩,⟨Z3443,(R Z7543 u104 104),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3757,(R Z7661 u104 104),(R u65 Z68 65)⟩,⟨(R Z1169 u21 21),(R Z5173 u48 48),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z2148,(R (R Z6428 u21 21) u85 85),Z2148,Z2148⟩,⟨Z2892,(R Z7060 u104 104),Z2892,Z2892⟩⟩,⟨⟨(R u74 Z491 74),Z4156,Z7786,(R u74 Z491 74)⟩,⟨(R u91 Z1383 91),(R Z5470 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2368,(R Z6729 u68 68),Z2368,Z2368⟩,⟨Z3100,Z7162,Z3100,Z3100⟩⟩,⟨⟨(R (R Z721 u80 80) u94 94),Z4532,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨(R u27 Z1554 27),(R Z5799 u48 48),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2581,(R (R Z6837 u68 68) u94 94),Z2581,Z2581⟩,⟨(R (R Z3285 u48 48) u56 56),(R Z7374 u104 104),(R (R Z3285 u48 48) u56 56),(R (R Z3285 u48 48) u56 56)⟩⟩,⟨⟨Z936,(R Z4959 u48 48),Z936,Z936⟩,⟨Z1812,Z6079,Z1812,Z1812⟩,⟨Z2698,(R Z6951 u104 104),Z2698,Z2698⟩,⟨Z3538,(R (R Z7574 u21 21) u85 85),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3817,(R Z7693 u94 94),(R u65 Z129 65)⟩,⟨Z1203,(R Z5348 u56 56),Z1203,Z1203⟩,⟨Z2209,Z6488,Z2209,Z2209⟩,⟨(R u121 Z2933 121),Z7093,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z512,Z4256,(R Z7810 u104 104),Z512⟩,⟨(R u27 Z1401 27),(R Z5594 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2409,(R (R (R Z6766 u21 21) u68 68) u85 85),Z2409,Z2409⟩,⟨(R u121 Z3144 121),Z7314,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z768,(R Z4578 u36 36),Z768,Z768⟩,⟨(R u91 Z1592 91),(R Z5870 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2604,(R (R Z6857 u68 68) u104 104),Z2604,Z2604⟩,⟨Z3310,(R (R (R Z7493 u21 21) u85 85) u104 104),Z3310,Z3310⟩⟩,⟨⟨Z995,(R Z5040 u48 48),Z995,Z995⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6140 u104 104),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2771,(R (R Z6969 u21 21) u85 85),Z2771,Z2771⟩,⟨Z3579,(R (R Z7592 u21 21) u85 85),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3642,(R (R Z7620 u21 21) u85 85),(R u1 Z15 1)⟩,⟨Z1037,(R Z5092 u36 36),Z1037,Z1037⟩,⟨(R u37 Z1973 37),(R (R Z6350 u21 21) u85 85),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2806,Z7000,Z2806,Z2806⟩⟩,⟨⟨(R u72 Z287 72),Z3879,Z7738,(R u72 Z287 72)⟩,⟨(R u72 Z1244 72),(R Z5393 u56 56),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u37 Z2290 37),Z6598,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2955 57),(R Z7122 u94 94),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z618,Z4364,Z7851,Z618⟩,⟨(R (R Z1494 u85 85) u94 94),(R (R Z5710 u36 36) u48 48),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),(R Z6802 u68 68),(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,⟨Z3205,Z7337,Z3205,Z3205⟩⟩,⟨⟨Z883,(R Z4672 u48 48),Z883,Z883⟩,⟨(R Z1657 u80 80),(R Z5996 u68 68),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2656,(R Z6883 u68 68),Z2656,Z2656⟩,⟨Z3375,Z7525,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3729,Z7643,(R u65 Z32 65)⟩,⟨Z1133,Z5143,Z1133,Z1133⟩,⟨(R u121 Z2093 121),(R (R (R Z6406 u21 21) u85 85) u94 94),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2845,Z7024,Z2845,Z2845⟩⟩,⟨⟨(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104),(R Z4096 u48 48),Z7766,(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104)⟩,⟨(R Z1331 u10 10),(R Z5447 u48 48),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R (R Z2350 u38 38) u48 48),(R Z6715 u68 68),(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7142,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u16 Z675 16),Z4464,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1513,(R (R Z5768 u36 36) u48 48),Z1513,Z1513⟩,⟨Z2562,(R Z6820 u68 68),Z2562,Z2562⟩,⟨Z3247,Z7360,Z3247,Z3247⟩⟩,⟨⟨Z922,Z4728,Z922,Z922⟩,⟨(R Z1760 u102 102),(R (R Z6049 u21 21) u85 85),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2685,(R Z6924 u104 104),Z2685,Z2685⟩,⟨Z3471,Z7554,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z88,Z3783,(R Z7665 u104 104),Z88⟩,⟨Z1180,Z5178,Z1180,Z1180⟩,⟨(R u74 Z2161 74),(R (R Z6438 u21 21) u85 85),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨Z2900,Z7066,Z2900,Z2900⟩⟩,⟨⟨(R u74 Z497 74),(R Z4164 u48 48),Z7790,(R u74 Z497 74)⟩,⟨(R u91 Z1388 91),(R Z5491 u48 48),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2377 u102 102),(R (R (R Z6735 u21 21) u68 68) u85 85),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3105,Z7167,Z3105,Z3105⟩⟩,⟨⟨(R u16 Z727 16),Z4544,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u27 Z1564 27),(R (R Z5839 u48 48) u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2585,(R Z6843 u68 68),Z2585,Z2585⟩,⟨Z3292,Z7384,Z3292,Z3292⟩⟩,⟨⟨(R u91 Z964 91),(R Z5005 u48 48),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1817,Z6090,Z1817,Z1817⟩,⟨(R u37 Z2708 37),Z6956,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3547,(R (R (R Z7578 u21 21) u85 85) u94 94),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3833,(R Z7700 u94 94),(R (R Z164 u8 8) u36 36)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5359 u56 56),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z2219 u108 108),(R Z6499 u94 94),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2938 121),(R (R Z7098 u21 21) u85 85),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z534,(R Z4276 u36 36),(R Z7816 u104 104),Z534⟩,⟨(R u91 Z1421 91),(R Z5604 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2418,(R Z6770 u68 68),Z2418,Z2418⟩,⟨Z3158,Z7319,Z3158,Z3158⟩⟩,⟨⟨(R Z773 u80 80),(R Z4596 u48 48),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1603,(R Z5958 u68 68),Z1603,Z1603⟩,⟨Z2618,(R (R Z6861 u68 68) u104 104),Z2618,Z2618⟩,⟨Z3314,(R (R Z7498 u21 21) u85 85),Z3314,Z3314⟩⟩,⟨⟨Z1003,Z5060,Z1003,Z1003⟩,⟨(R u101 Z1897 101),Z6160,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2778 u38 38),(R Z6974 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3594,(R (R Z7596 u21 21) u85 85),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,(R (R Z7624 u21 21) u85 85),(R u65 Z20 65)⟩,⟨(R Z1041 u68 68),Z5116,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u101 Z1997 101),(R Z6360 u94 94),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2824,Z7005,Z2824,Z2824⟩⟩,⟨⟨(R Z323 u8 8),Z3883,(R Z7743 u104 104),(R Z323 u8 8)⟩,⟨Z1249,(R Z5402 u48 48),Z1249,Z1249⟩,⟨(R u101 Z2307 101),(R Z6618 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2975 121),Z7128,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z640,(R Z4396 u48 48),Z640,Z640⟩,⟨Z1501,(R Z5714 u36 36),Z1501,Z1501⟩,⟨(R u121 Z2523 121),(R (R (R Z6806 u21 21) u68 68) u85 85),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R Z3209 u94 94),(R Z7343 u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z898,Z4688,Z898,Z898⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6006 u68 68),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2672 u36 36) u56 56),(R Z6890 u94 94),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,⟨Z3382,Z7530,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3746,Z7648,(R u1 Z36 1)⟩,⟨(R (R Z1142 u85 85) u94 94),Z5147,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨(R u121 Z2109 121),(R (R Z6411 u21 21) u85 85),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2855,Z7028,Z2855,Z2855⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4124,(R Z7772 u104 104),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u74 Z1353 74),(R Z5460 u56 56),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R (R Z2355 u38 38) u48 48),(R (R Z6720 u68 68) u94 94),(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7147 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u16 Z685 16),(R Z4500 u56 56),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1517,(R (R Z5773 u36 36) u48 48),Z1517,Z1517⟩,⟨Z2570,(R Z6825 u68 68),Z2570,Z2570⟩,⟨Z3260,Z7365,Z3260,Z3260⟩⟩,⟨⟨Z927,(R Z4914 u48 48),Z927,Z927⟩,⟨Z1765,Z6062,Z1765,Z1765⟩,⟨Z2690,Z6929,Z2690,Z2690⟩,⟨Z3489,Z7560,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3792,Z7676,(R u1 Z92 1)⟩,⟨Z1184,(R (R Z5294 u48 48) u56 56),Z1184,Z1184⟩,⟨Z2170,Z6456,Z2170,Z2170⟩,⟨(R Z2909 u104 104),(R Z7084 u94 94),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u74 Z501 74),Z4184,Z7795,(R u74 Z501 74)⟩,⟨(R u91 Z1392 91),Z5529,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2382,(R (R Z6740 u68 68) u104 104),Z2382,Z2382⟩,⟨(R u57 Z3112 57),Z7171,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u16 Z733 16),(R Z4560 u36 36),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u27 Z1571 27),(R (R Z5849 u48 48) u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2589,(R Z6847 u68 68),Z2589,Z2589⟩,⟨Z3299,Z7390,Z3299,Z3299⟩⟩,⟨⟨(R u91 Z973 91),(R Z5019 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z1867 u68 68) u104 104),Z6105,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u101 Z2732 101),(R (R (R Z6960 u21 21) u85 85) u94 94),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3564,(R (R (R Z7583 u21 21) u85 85) u94 94),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3841,(R Z7704 u94 94),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1231,Z5371,Z1231,Z1231⟩,⟨(R u44 Z2226 44),Z6550,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2942 121),(R (R Z7103 u21 21) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4300 u56 56),Z7835,(R u91 Z548 91)⟩,⟨(R u91 Z1425 91),(R Z5636 u48 48),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2427,(R Z6775 u68 68),Z2427,Z2427⟩,⟨Z3174,(R (R Z7323 u21 21) u85 85),Z3174,Z3174⟩⟩,⟨⟨(R u16 Z780 16),(R Z4621 u48 48),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u16 Z1620 16),(R Z5976 u68 68),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2627,(R Z6871 u68 68),Z2627,Z2627⟩,⟨Z3322,Z7503,Z3322,Z3322⟩⟩,⟨⟨Z1009,(R Z5066 u48 48),Z1009,Z1009⟩,⟨(R u101 Z1902 101),Z6238,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2784,(R Z6983 u94 94),Z2784,Z2784⟩,⟨Z3603,(R (R Z7601 u21 21) u85 85),Z3603,Z3603⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,(R (R (R Z7607 u21 21) u85 85) u104 104),(R u1 Z5 1)⟩,⟨Z1019,Z5082,Z1019,Z1019⟩,⟨(R u37 Z1960 37),Z6254,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2794,(R Z6990 u94 94),Z2794,Z2794⟩⟩,⟨⟨Z247,Z3861,(R Z7724 u94 94),Z247⟩,⟨Z1236,(R Z5377 u36 36),Z1236,Z1236⟩,⟨(R (R u44 (R Z2248 u36 36) 44) u48 48),Z6582,(R (R u44 (R Z2248 u36 36) 44) u48 48),(R (R u44 (R Z2248 u36 36) 44) u48 48)⟩,⟨(R u57 Z2947 57),(R Z7110 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4324,Z7841,(R u91 Z558 91)⟩,⟨(R u91 Z1430 91),Z5661,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2433,(R Z6794 u68 68),Z2433,Z2433⟩,⟨Z3183,(R (R Z7329 u21 21) u85 85),Z3183,Z3183⟩⟩,⟨⟨(R (R u16 (R Z801 u8 8) 16) u48 48),(R Z4652 u48 48),(R (R u16 (R Z801 u8 8) 16) u48 48),(R (R u16 (R Z801 u8 8) 16) u48 48)⟩,⟨Z1628,(R (R Z5986 u68 68) u94 94),Z1628,Z1628⟩,⟨Z2642,(R Z6876 u68 68),Z2642,Z2642⟩,⟨Z3351,Z7510,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3691,(R (R Z7630 u21 21) u85 85),(R u65 Z25 65)⟩,⟨Z1109,(R Z5131 u48 48),Z1109,Z1109⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),Z6380,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48)⟩,⟨Z2833,(R Z7011 u104 104),Z2833,Z2833⟩⟩,⟨⟨(R u72 Z335 72),Z3891,Z7755,(R u72 Z335 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5431,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2317 101),(R Z6628 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2980 121),Z7134,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z665,Z4428,Z665,Z665⟩,⟨Z1506,(R Z5736 u48 48),Z1506,Z1506⟩,⟨Z2541,(R (R (R Z6812 u21 21) u68 68) u85 85),Z2541,Z2541⟩,⟨Z3234,(R Z7351 u94 94),Z3234,Z3234⟩⟩,⟨⟨Z908,Z4708,Z908,Z908⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6028 u68 68),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2677,Z6898,Z2677,Z2677⟩,⟨Z3403,Z7538,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3753,Z7655,(R u1 Z45 1)⟩,⟨Z1148,(R Z5155 u36 36),Z1148,Z1148⟩,⟨Z2122,(R (R (R Z6419 u21 21) u85 85) u104 104),Z2122,Z2122⟩,⟨Z2887,Z7054,Z2887,Z2887⟩⟩,⟨⟨(R u74 Z486 74),Z4148,Z7783,(R u74 Z486 74)⟩,⟨(R u91 Z1380 91),(R Z5467 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2362,(R Z6726 u68 68),Z2362,Z2362⟩,⟨Z3093,Z7159,Z3093,Z3093⟩⟩,⟨⟨(R u74 Z704 74),Z4520,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1524,(R Z5780 u36 36),Z1524,Z1524⟩,⟨Z2578,(R (R Z6834 u68 68) u94 94),Z2578,Z2578⟩,⟨Z3268,(R Z7371 u104 104),Z3268,Z3268⟩⟩,⟨⟨Z933,Z4934,Z933,Z933⟩,⟨Z1799,(R Z6071 u104 104),Z1799,Z1799⟩,⟨Z2695,(R Z6948 u94 94),Z2695,Z2695⟩,⟨Z3512,(R (R (R Z7570 u21 21) u85 85) u104 104),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3813,Z7685,(R u65 Z125 65)⟩,⟨Z1199,(R Z5320 u48 48),Z1199,Z1199⟩,⟨Z2181,Z6477,Z2181,Z2181⟩,⟨(R u121 Z2930 121),Z7090,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u74 Z509 74),(R Z4240 u56 56),(R Z7806 u104 104),(R u74 Z509 74)⟩,⟨(R u27 Z1398 27),(R Z5573 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2404 u48 48),(R Z6746 u68 68),(R Z2404 u48 48),(R Z2404 u48 48)⟩,⟨(R u121 Z3138 121),Z7310,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z764,(R Z4572 u36 36),Z764,Z764⟩,⟨(R u91 Z1586 91),(R Z5857 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2594,(R Z6853 u68 68),Z2594,Z2594⟩,⟨Z3307,(R (R (R Z7490 u21 21) u85 85) u94 94),Z3307,Z3307⟩⟩,⟨⟨Z985,(R Z5036 u48 48),Z985,Z985⟩,⟨(R u37 Z1880 37),(R (R Z6120 u21 21) u85 85),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2753,(R (R Z6966 u21 21) u85 85),Z2753,Z2753⟩,⟨Z3574,(R (R Z7588 u21 21) u85 85),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3637,(R (R (R Z7611 u21 21) u85 85) u104 104),(R u1 Z9 1)⟩,⟨Z1030,Z5089,Z1030,Z1030⟩,⟨(R u37 Z1970 37),Z6270,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2803 u102 102),Z6996,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R Z272 u38 38),Z3868,Z7735,(R Z272 u38 38)⟩,⟨Z1240,(R Z5383 u48 48),Z1240,Z1240⟩,⟨(R u37 Z2281 37),Z6592,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z2952 57),Z7116,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u16 Z582 16),Z4352,Z7846,(R u16 Z582 16)⟩,⟨Z1457,(R Z5692 u48 48),Z1457,Z1457⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R Z6798 u68 68) u104 104),(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,⟨Z3196,Z7333,Z3196,Z3196⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4660 u48 48) u56 56),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1654 u94 94),(R Z5990 u68 68),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2647,(R Z6880 u68 68),Z2647,Z2647⟩,⟨Z3359,(R Z7520 u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3719,(R Z7634 u94 94),(R u65 Z29 65)⟩,⟨Z1113,Z5140,Z1113,Z1113⟩,⟨(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),Z6392,(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56)⟩,⟨Z2839,(R Z7015 u104 104),Z2839,Z2839⟩⟩,⟨⟨(R (R u72 (R Z402 u68 68) 72) u104 104),Z4064,Z7760,(R (R u72 (R Z402 u68 68) 72) u104 104)⟩,⟨Z1307,Z5441,Z1307,Z1307⟩,⟨Z2329,Z6680,Z2329,Z2329⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7139,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z671,Z4452,Z671,Z671⟩,⟨Z1510,(R Z5749 u56 56),Z1510,Z1510⟩,⟨Z2557,(R (R (R Z6816 u21 21) u68 68) u85 85),Z2557,Z2557⟩,⟨Z3240,Z7357,Z3240,Z3240⟩⟩,⟨⟨Z916,(R Z4716 u56 56),Z916,Z916⟩,⟨(R (R Z1735 u36 36) u38 38),Z6045,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2681,(R Z6921 u94 94),Z2681,Z2681⟩,⟨Z3446,(R Z7544 u104 104),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3775,(R Z7662 u104 104),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1170 u21 21),(R (R Z5174 u48 48) u56 56),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u74 Z2150 74),(R (R Z6433 u21 21) u85 85),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨Z2894,Z7062,Z2894,Z2894⟩⟩,⟨⟨(R u74 Z492 74),Z4160,Z7787,(R u74 Z492 74)⟩,⟨(R u91 Z1384 91),(R Z5474 u48 48),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2371,(R Z6730 u68 68),Z2371,Z2371⟩,⟨(R Z3101 u108 108),Z7163,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z724,Z4536,Z724,Z724⟩,⟨(R u27 Z1558 27),(R (R Z5819 u48 48) u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2582,(R Z6839 u68 68),Z2582,Z2582⟩,⟨(R (R Z3288 u48 48) u56 56),(R Z7375 u104 104),(R (R Z3288 u48 48) u56 56),(R (R Z3288 u48 48) u56 56)⟩⟩,⟨⟨(R u27 Z941 27),(R Z4972 u48 48),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1813,Z6082,Z1813,Z1813⟩,⟨Z2699,Z6953,Z2699,Z2699⟩,⟨Z3539,(R (R Z7575 u21 21) u85 85),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,(R Z7694 u94 94),(R u65 Z130 65)⟩,⟨Z1206,Z5352,Z1206,Z1206⟩,⟨Z2211,(R Z6493 u94 94),Z2211,Z2211⟩,⟨(R u121 Z2934 121),Z7094,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4260,(R Z7812 u104 104),(R u27 Z518 27)⟩,⟨(R u27 Z1402 27),Z5596,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2414,(R Z6767 u68 68),Z2414,Z2414⟩,⟨(R u121 Z3149 121),Z7315,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z770,(R Z4580 u36 36),Z770,Z770⟩,⟨(R u91 Z1596 91),(R Z5871 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2606,(R (R Z6858 u68 68) u104 104),Z2606,Z2606⟩,⟨Z3311,(R (R Z7495 u21 21) u85 85),Z3311,Z3311⟩⟩,⟨⟨Z999,(R Z5041 u48 48),Z999,Z999⟩,⟨(R u101 Z1894 101),Z6146,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z6970 u21 21) u85 85),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3589,(R (R Z7593 u21 21) u85 85),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3644,(R (R Z7621 u21 21) u85 85),(R u1 Z16 1)⟩,⟨(R Z1038 u68 68),Z5100,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u37 Z1974 37),(R (R Z6352 u21 21) u85 85),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2817,(R Z7001 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R Z298 u102 102),Z3880,Z7739,(R Z298 u102 102)⟩,⟨Z1245,(R (R Z5399 u48 48) u56 56),Z1245,Z1245⟩,⟨(R u37 Z2291 37),Z6600,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2956 57),(R Z7124 u94 94),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z621,Z4368,Z621,Z621⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5711 u36 36),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u57 Z2490 57),(R Z6803 u68 68),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R Z3206 u94 94),Z7338,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z887,Z4676,Z887,Z887⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R Z5997 u68 68) u104 104),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2662,Z6885,Z2662,Z2662⟩,⟨Z3376,Z7526,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3742,(R Z7644 u104 104),(R u65 Z33 65)⟩,⟨Z1134,(R Z5144 u56 56),Z1134,Z1134⟩,⟨(R u121 Z2096 121),(R (R (R Z6408 u21 21) u85 85) u94 94),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2850,Z7025,Z2850,Z2850⟩⟩,⟨⟨Z406,Z4104,Z7768,Z406⟩,⟨(R u74 Z1347 74),Z5452,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R (R Z2351 u38 38) u48 48),(R Z6717 u68 68),(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7143,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z679,Z4472,Z679,Z679⟩,⟨Z1514,(R (R (R Z5770 u36 36) u48 48) u56 56),Z1514,Z1514⟩,⟨Z2563,(R (R Z6821 u68 68) u104 104),Z2563,Z2563⟩,⟨Z3251,Z7361,Z3251,Z3251⟩⟩,⟨⟨Z924,Z4732,Z924,Z924⟩,⟨(R Z1761 u102 102),(R (R Z6050 u21 21) u85 85),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2686,Z6926,Z2686,Z2686⟩,⟨Z3472,Z7555,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3784,Z7673,(R u1 Z89 1)⟩,⟨Z1181,Z5180,Z1181,Z1181⟩,⟨(R u74 Z2162 74),(R (R Z6439 u21 21) u85 85),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨Z2903,Z7067,Z2903,Z2903⟩⟩,⟨⟨(R u74 Z498 74),Z4168,Z7791,(R u74 Z498 74)⟩,⟨(R u91 Z1389 91),(R Z5492 u48 48),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2379 u102 102),(R Z6736 u68 68),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u57 Z3106 57),Z7168,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u16 Z728 16),Z4548,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u27 Z1565 27),(R (R Z5843 u48 48) u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2586,(R Z6844 u68 68),Z2586,Z2586⟩,⟨Z3293,Z7385,Z3293,Z3293⟩⟩,⟨⟨(R u91 Z967 91),(R Z5008 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1847,Z6094,Z1847,Z1847⟩,⟨(R u37 Z2714 37),Z6957,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3548,(R (R (R Z7579 u21 21) u85 85) u94 94),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3835,(R Z7701 u94 94),(R (R Z166 u8 8) u36 36)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5363 u36 36),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R Z2220 u108 108),(R Z6521 u94 94),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2939 121),(R (R (R Z7099 u21 21) u85 85) u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4288 u48 48),(R Z7817 u104 104),(R u91 Z541 91)⟩,⟨(R u91 Z1422 91),Z5606,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2420,(R (R Z6771 u68 68) u104 104),Z2420,Z2420⟩,⟨Z3160,(R (R Z7320 u21 21) u85 85),Z3160,Z3160⟩⟩,⟨⟨(R Z774 u80 80),Z4604,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1606,(R Z5960 u68 68),Z1606,Z1606⟩,⟨Z2621,(R (R Z6862 u68 68) u104 104),Z2621,Z2621⟩,⟨Z3315,(R (R Z7499 u21 21) u85 85),Z3315,Z3315⟩⟩,⟨⟨Z1005,Z5061,Z1005,Z1005⟩,⟨(R u101 Z1898 101),Z6162,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6978,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,⟨Z3596,(R (R (R Z7597 u21 21) u85 85) u104 104),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,(R (R Z7625 u21 21) u85 85),(R u65 Z21 65)⟩,⟨Z1095,(R Z5120 u48 48),Z1095,Z1095⟩,⟨(R u101 Z1998 101),Z6362,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2827 u56 56),Z7006,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R Z324 u8 8),Z3884,(R Z7745 u104 104),(R Z324 u8 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5404 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2310 101),(R Z6619 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2976 121),(R Z7129 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z642,Z4400,Z642,Z642⟩,⟨Z1502,(R Z5718 u48 48),Z1502,Z1502⟩,⟨(R u121 Z2525 121),(R (R (R (R Z6807 u21 21) u68 68) u85 85) u94 94),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R Z3210 u94 94),(R Z7344 u94 94),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z901,Z4692,Z901,Z901⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6008 u68 68),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R (R Z2673 u36 36) u56 56),Z6891,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3384,Z7533,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3747,Z7649,(R u1 Z38 1)⟩,⟨(R (R Z1143 u85 85) u94 94),(R Z5148 u36 36),(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨Z2112,(R (R Z6414 u21 21) u85 85),Z2112,Z2112⟩,⟨Z2856,Z7029,Z2856,Z2856⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4128,(R Z7773 u104 104),(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1355 u94 94),Z5462,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2356,(R Z6721 u68 68),Z2356,Z2356⟩,⟨Z3052,(R Z7148 u104 104),Z3052,Z3052⟩⟩,⟨⟨(R u16 Z686 16),Z4504,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1518,(R Z5774 u36 36),Z1518,Z1518⟩,⟨Z2571,(R Z6827 u68 68),Z2571,Z2571⟩,⟨Z3262,Z7366,Z3262,Z3262⟩⟩,⟨⟨Z929,(R Z4917 u56 56),Z929,Z929⟩,⟨Z1782,Z6063,Z1782,Z1782⟩,⟨Z2691,Z6930,Z2691,Z2691⟩,⟨Z3491,Z7564,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3799,Z7678,(R u1 Z99 1)⟩,⟨Z1193,(R Z5297 u48 48),Z1193,Z1193⟩,⟨(R u44 Z2172 44),Z6457,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R Z2910 u104 104),Z7085,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u74 Z504 74),Z4188,Z7796,(R u74 Z504 74)⟩,⟨(R u91 Z1393 91),(R (R Z5544 u36 36) u48 48),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2394,(R Z6742 u68 68),Z2394,Z2394⟩,⟨(R u57 Z3118 57),Z7172,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z739,(R (R Z4561 u36 36) u48 48),Z739,Z739⟩,⟨(R u27 Z1572 27),(R Z5850 u48 48),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2590,(R (R Z6848 u68 68) u104 104),Z2590,Z2590⟩,⟨Z3302,Z7392,Z3302,Z3302⟩⟩,⟨⟨(R u91 Z977 91),(R Z5022 u48 48),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),Z6106,(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨(R u101 Z2734 101),(R (R Z6961 u21 21) u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3566,(R (R (R Z7584 u21 21) u85 85) u94 94),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3854,(R (R Z7709 u94 94) u104 104),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1232,(R Z5373 u36 36),Z1232,Z1232⟩,⟨(R u44 Z2227 44),Z6556,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2943 121),(R (R Z7104 u21 21) u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4304,Z7837,(R u91 Z550 91)⟩,⟨(R u91 Z1426 91),(R Z5637 u48 48),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2429,(R Z6776 u68 68),Z2429,Z2429⟩,⟨Z3178,(R (R (R Z7324 u21 21) u85 85) u104 104),Z3178,Z3178⟩⟩,⟨⟨(R u16 Z783 16),(R Z4624 u48 48),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1621,(R (R (R Z5978 u21 21) u68 68) u85 85),Z1621,Z1621⟩,⟨Z2630,(R Z6872 u68 68),Z2630,Z2630⟩,⟨Z3326,(R Z7504 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z1010,Z5070,Z1010,Z1010⟩,⟨(R u101 Z1903 101),Z6240,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2786,(R Z6986 u94 94),Z2786,Z2786⟩,⟨Z3613,(R (R Z7602 u21 21) u85 85),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3632,(R (R (R Z7608 u21 21) u85 85) u104 104),(R u1 Z6 1)⟩,⟨Z1022,Z5083,Z1022,Z1022⟩,⟨(R u37 Z1961 37),Z6258,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2797,Z6992,Z2797,Z2797⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3862,(R Z7727 u94 94),(R (R Z269 u8 8) u38 38)⟩,⟨(R u72 Z1237 72),(R (R Z5378 u36 36) u56 56),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R (R u44 (R Z2249 u36 36) 44) u48 48),Z6584,(R (R u44 (R Z2249 u36 36) 44) u48 48),(R (R u44 (R Z2249 u36 36) 44) u48 48)⟩,⟨(R u57 Z2948 57),Z7112,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z565,Z4328,Z7843,Z565⟩,⟨Z1446,(R (R Z5665 u36 36) u48 48),Z1446,Z1446⟩,⟨Z2434,(R (R Z6795 u68 68) u94 94),Z2434,Z2434⟩,⟨Z3186,(R (R Z7330 u21 21) u85 85),Z3186,Z3186⟩⟩,⟨⟨(R (R u16 (R Z802 u8 8) 16) u48 48),(R Z4656 u48 48),(R (R u16 (R Z802 u8 8) 16) u48 48),(R (R u16 (R Z802 u8 8) 16) u48 48)⟩,⟨Z1641,(R (R Z5987 u68 68) u94 94),Z1641,Z1641⟩,⟨Z2644,(R Z6877 u68 68),Z2644,Z2644⟩,⟨Z3352,(R Z7512 u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3692,(R (R Z7631 u21 21) u85 85),(R u65 Z26 65)⟩,⟨Z1110,Z5136,Z1110,Z1110⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6382,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2834,(R Z7012 u104 104),Z2834,Z2834⟩⟩,⟨⟨Z352,Z3930,Z7756,Z352⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5432,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2320 101),Z6654,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2981 121),Z7135,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z666,(R Z4432 u36 36),Z666,Z666⟩,⟨Z1507,(R Z5737 u48 48),Z1507,Z1507⟩,⟨Z2547,(R (R (R Z6813 u21 21) u68 68) u85 85),Z2547,Z2547⟩,⟨Z3236,Z7353,Z3236,Z3236⟩⟩,⟨⟨Z909,(R Z4712 u56 56),Z909,Z909⟩,⟨Z1712,Z6030,Z1712,Z1712⟩,⟨Z2678,Z6899,Z2678,Z2678⟩,⟨Z3427,(R Z7540 u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3754,Z7657,(R u74 (R u65 Z66 65) 74)⟩,⟨Z1158,(R Z5158 u48 48),Z1158,Z1158⟩,⟨(R u44 Z2128 44),(R (R (R Z6420 u21 21) u85 85) u104 104),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2889,(R Z7057 u94 94),Z2889,Z2889⟩⟩,⟨⟨(R u74 Z488 74),(R Z4150 u36 36),Z7784,(R u74 Z488 74)⟩,⟨(R u91 Z1381 91),(R Z5468 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2365,(R Z6727 u68 68),Z2365,Z2365⟩,⟨Z3096,Z7160,Z3096,Z3096⟩⟩,⟨⟨Z706,Z4524,Z706,Z706⟩,⟨Z1526,(R (R Z5783 u36 36) u56 56),Z1526,Z1526⟩,⟨Z2579,(R (R Z6835 u68 68) u94 94),Z2579,Z2579⟩,⟨Z3271,(R Z7372 u104 104),Z3271,Z3271⟩⟩,⟨⟨Z934,(R Z4942 u36 36),Z934,Z934⟩,⟨Z1801,Z6077,Z1801,Z1801⟩,⟨Z2696,Z6949,Z2696,Z2696⟩,⟨Z3515,(R (R Z7572 u21 21) u85 85),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3814,(R Z7688 u94 94),(R u65 Z126 65)⟩,⟨Z1201,(R Z5323 u56 56),Z1201,Z1201⟩,⟨Z2196,Z6479,Z2196,Z2196⟩,⟨(R u121 Z2931 121),Z7091,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u74 Z510 74),Z4244,(R Z7807 u104 104),(R u74 Z510 74)⟩,⟨(R u27 Z1399 27),Z5587,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2406 u48 48),(R Z6747 u68 68),(R Z2406 u48 48),(R Z2406 u48 48)⟩,⟨(R u121 Z3142 121),Z7311,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z765,(R (R Z4574 u36 36) u56 56),Z765,Z765⟩,⟨(R u91 Z1590 91),(R Z5863 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2597,(R Z6854 u68 68),Z2597,Z2597⟩,⟨Z3308,(R (R Z7491 u21 21) u85 85),Z3308,Z3308⟩⟩,⟨⟨Z989,(R (R Z5038 u48 48) u56 56),Z989,Z989⟩,⟨(R u37 Z1881 37),Z6130,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2758,(R (R Z6967 u21 21) u85 85),Z2758,Z2758⟩,⟨Z3575,(R (R (R Z7589 u21 21) u85 85) u104 104),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3639,(R (R Z7618 u21 21) u85 85),(R u1 Z10 1)⟩,⟨Z1033,Z5090,Z1033,Z1033⟩,⟨(R u37 Z1971 37),Z6282,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2804 u102 102),Z6997,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u72 Z284 72),Z3874,Z7736,(R u72 Z284 72)⟩,⟨(R u72 Z1241 72),(R Z5386 u56 56),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u37 Z2284 37),Z6594,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2953 57),(R Z7118 u94 94),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),(R Z4356 u56 56),Z7849,(R u44 (R u16 Z583 16) 44)⟩,⟨(R Z1469 u21 21),(R Z5708 u36 36),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6800 u68 68),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3198,Z7334,Z3198,Z3198⟩⟩,⟨⟨(R u65 Z872 65),(R Z4664 u48 48),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5991 u68 68),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2649,(R Z6881 u68 68),Z2649,Z2649⟩,⟨Z3372,Z7522,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3726,(R Z7640 u94 94),(R u65 Z30 65)⟩,⟨Z1114,(R Z5141 u48 48),Z1114,Z1114⟩,⟨(R u57 Z2067 57),(R (R Z6402 u21 21) u85 85),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2840,Z7022,Z2840,Z2840⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),Z4080,Z7761,(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨Z1329,Z5443,Z1329,Z1329⟩,⟨Z2336,Z6692,Z2336,Z2336⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7140,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u16 Z673 16),(R Z4456 u56 56),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1511,(R (R Z5754 u36 36) u48 48),Z1511,Z1511⟩,⟨Z2558,(R (R (R Z6817 u21 21) u68 68) u85 85),Z2558,Z2558⟩,⟨Z3245,Z7358,Z3245,Z3245⟩⟩,⟨⟨Z918,(R Z4720 u56 56),Z918,Z918⟩,⟨(R Z1737 u38 38),Z6046,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2683,Z6922,Z2683,Z2683⟩,⟨Z3469,(R Z7545 u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3776,(R Z7663 u104 104),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1173,(R Z5175 u48 48),Z1173,Z1173⟩,⟨(R u74 Z2152 74),(R (R Z6435 u21 21) u85 85),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨Z2896,Z7064,Z2896,Z2896⟩⟩,⟨⟨(R u74 Z495 74),(R Z4161 u48 48),Z7788,(R u74 Z495 74)⟩,⟨(R u91 Z1385 91),(R Z5489 u48 48),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2374,(R Z6732 u68 68),Z2374,Z2374⟩,⟨(R Z3102 u108 108),Z7164,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u16 Z725 16),(R Z4539 u56 56),(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R u27 Z1559 27),(R Z5820 u48 48),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2583,(R (R Z6840 u68 68) u104 104),Z2583,Z2583⟩,⟨(R (R Z3290 u48 48) u56 56),(R Z7376 u104 104),(R (R Z3290 u48 48) u56 56),(R (R Z3290 u48 48) u56 56)⟩⟩,⟨⟨(R u27 Z945 27),(R Z4984 u48 48),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1814,Z6085,Z1814,Z1814⟩,⟨Z2700,Z6954,Z2700,Z2700⟩,⟨Z3540,(R (R Z7576 u21 21) u85 85),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3824,(R Z7695 u94 94),(R Z139 u68 68)⟩,⟨Z1212,(R Z5353 u36 36),Z1212,Z1212⟩,⟨Z2214,(R Z6495 u94 94),Z2214,Z2214⟩,⟨(R u121 Z2935 121),(R (R (R Z7096 u21 21) u85 85) u94 94),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4264,(R Z7813 u104 104),(R u27 Z522 27)⟩,⟨(R u27 Z1403 27),(R Z5598 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2415,(R (R Z6768 u68 68) u94 94),Z2415,Z2415⟩,⟨(R u121 Z3150 121),Z7317,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4584 u36 36),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u91 Z1597 91),(R Z5954 u68 68),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2613,(R (R Z6859 u68 68) u104 104),Z2613,Z2613⟩,⟨Z3312,(R (R Z7496 u21 21) u85 85),Z3312,Z3312⟩⟩,⟨⟨Z1001,(R Z5052 u56 56),Z1001,Z1001⟩,⟨(R u101 Z1895 101),Z6150,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6972,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,⟨Z3591,(R (R Z7594 u21 21) u85 85),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3645,(R (R Z7622 u21 21) u85 85),(R u1 Z18 1)⟩,⟨(R Z1039 u68 68),(R Z5108 u48 48),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u101 Z1995 101),Z6356,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2819,Z7003,Z2819,Z2819⟩⟩,⟨⟨Z300,Z3881,Z7740,Z300⟩,⟨(R u72 Z1246 72),(R Z5400 u48 48),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u37 Z2296 37),(R Z6608 u104 104),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2973 121),(R Z7125 u94 94),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z622,Z4380,Z622,Z622⟩,⟨(R Z1496 u94 94),(R Z5712 u36 36),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u121 Z2516 121),(R Z6804 u68 68),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R Z3207 u94 94),Z7340,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z894,(R Z4680 u56 56),Z894,Z894⟩,⟨Z1659,(R (R Z5998 u68 68) u104 104),Z1659,Z1659⟩,⟨(R (R Z2668 u36 36) u56 56),Z6887,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3378,Z7528,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3743,Z7646,(R u65 Z34 65)⟩,⟨Z1137,Z5145,Z1137,Z1137⟩,⟨(R u121 Z2102 121),(R (R Z6409 u21 21) u85 85),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2853,Z7026,Z2853,Z2853⟩⟩,⟨⟨(R u1 Z417 1),(R Z4108 u56 56),(R Z7770 u104 104),(R u1 Z417 1)⟩,⟨Z1348,(R Z5454 u36 36),Z1348,Z1348⟩,⟨(R (R Z2353 u38 38) u48 48),(R (R (R Z6718 u21 21) u68 68) u85 85),(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7144,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z680,(R Z4476 u36 36),Z680,Z680⟩,⟨Z1515,(R (R Z5771 u36 36) u48 48),Z1515,Z1515⟩,⟨Z2565,(R Z6823 u68 68),Z2565,Z2565⟩,⟨Z3258,(R Z7362 u104 104),Z3258,Z3258⟩⟩,⟨⟨Z925,Z4904,Z925,Z925⟩,⟨Z1762,(R (R Z6052 u21 21) u85 85),Z1762,Z1762⟩,⟨Z2687,Z6927,Z2687,Z2687⟩,⟨Z3473,Z7558,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3786,Z7674,(R u1 Z90 1)⟩,⟨Z1182,Z5184,Z1182,Z1182⟩,⟨(R u74 Z2163 74),(R (R Z6442 u21 21) u85 85),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R Z2906 u104 104),(R (R Z7082 u21 21) u85 85),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u74 Z499 74),(R Z4176 u56 56),Z7792,(R u74 Z499 74)⟩,⟨(R u91 Z1390 91),(R Z5493 u48 48),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2380 u102 102),(R (R Z6737 u68 68) u94 94),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u57 Z3110 57),Z7169,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u16 Z729 16),Z4552,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u27 Z1566 27),(R (R Z5847 u48 48) u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2587,(R Z6845 u68 68),Z2587,Z2587⟩,⟨Z3294,Z7386,Z3294,Z3294⟩⟩,⟨⟨(R u91 Z970 91),(R (R Z5014 u36 36) u48 48),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R Z1865 u104 104) u108 108),Z6096,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R Z2722 u21 21),Z6958,(R Z2722 u21 21),(R Z2722 u21 21)⟩,⟨Z3550,(R (R (R (R Z7580 u21 21) u85 85) u94 94) u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3837,(R Z7702 u94 94),(R (R Z167 u8 8) u36 36)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5366 u48 48),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R Z2221 u108 108),Z6536,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2940 121),(R (R Z7101 u21 21) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4292,Z7833,(R u91 Z544 91)⟩,⟨(R u91 Z1423 91),(R (R Z5610 u36 36) u48 48),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2421,(R Z6773 u68 68),Z2421,Z2421⟩,⟨Z3172,(R (R (R Z7321 u21 21) u85 85) u94 94),Z3172,Z3172⟩⟩,⟨⟨(R Z775 u80 80),(R Z4608 u56 56),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u16 Z1609 16),(R Z5966 u68 68),(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨Z2623,(R Z6869 u68 68),Z2623,Z2623⟩,⟨Z3316,(R (R Z7500 u21 21) u85 85),Z3316,Z3316⟩⟩,⟨⟨Z1006,Z5062,Z1006,Z1006⟩,⟨(R u101 Z1899 101),Z6164,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2781,Z6980,Z2781,Z2781⟩,⟨Z3599,(R (R Z7599 u21 21) u85 85),Z3599,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3663,(R (R Z7626 u21 21) u85 85),(R u65 Z22 65)⟩,⟨Z1106,(R Z5123 u56 56),Z1106,Z1106⟩,⟨(R u101 Z1999 101),Z6364,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2829 u56 56),Z7007,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u72 Z331 72),Z3886,(R Z7746 u104 104),(R u72 Z331 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5408 u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2311 101),(R Z6620 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2977 121),Z7131,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z643,(R Z4408 u56 56),Z643,Z643⟩,⟨Z1503,(R Z5725 u48 48),Z1503,Z1503⟩,⟨(R u121 Z2529 121),(R (R (R Z6808 u21 21) u68 68) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3211,(R Z7347 u94 94),Z3211,Z3211⟩⟩,⟨⟨Z904,(R Z4696 u56 56),Z904,Z904⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6010 u68 68),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2674,(R Z6893 u104 104),Z2674,Z2674⟩,⟨Z3385,Z7534,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3749,Z7650,(R u1 Z39 1)⟩,⟨(R Z1144 u85 85),(R (R Z5150 u36 36) u48 48),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2117,(R (R Z6416 u21 21) u85 85),Z2117,Z2117⟩,⟨Z2857,Z7031,Z2857,Z2857⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4140,(R Z7774 u104 104),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u27 Z1377 27),(R Z5464 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2358,(R Z6722 u68 68),Z2358,Z2358⟩,⟨(R u44 Z3069 44),(R Z7149 u104 104),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u16 Z687 16),Z4508,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1519,(R (R Z5775 u36 36) u56 56),Z1519,Z1519⟩,⟨Z2573,(R (R Z6829 u68 68) u94 94),Z2573,Z2573⟩,⟨Z3263,Z7367,Z3263,Z3263⟩⟩,⟨⟨Z930,Z4928,Z930,Z930⟩,⟨(R Z1786 u36 36),Z6066,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2692,Z6931,Z2692,Z2692⟩,⟨Z3495,(R (R (R Z7567 u21 21) u85 85) u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3805,Z7680,(R u1 Z100 1)⟩,⟨Z1194,(R Z5309 u56 56),Z1194,Z1194⟩,⟨(R u44 Z2175 44),Z6459,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R Z2911 u104 104),Z7086,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u74 Z506 74),Z4196,(R Z7803 u104 104),(R u74 Z506 74)⟩,⟨Z1394,(R Z5546 u36 36),Z1394,Z1394⟩,⟨Z2395,(R Z6743 u68 68),Z2395,Z2395⟩,⟨(R u121 Z3132 121),(R (R Z7307 u21 21) u85 85),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z742,(R (R Z4563 u36 36) u48 48),Z742,Z742⟩,⟨(R u91 Z1580 91),(R Z5851 u48 48),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2591,(R Z6850 u68 68),Z2591,Z2591⟩,⟨Z3303,Z7393,Z3303,Z3303⟩⟩,⟨⟨(R u91 Z979 91),Z5027,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u108 108),Z6113,(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R (R Z1870 u68 68) u104 104) u108 108)⟩,⟨(R u101 Z2738 101),(R (R Z6962 u21 21) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3568,(R (R (R Z7585 u21 21) u85 85) u94 94),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3858,(R Z7718 u94 94),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u72 Z1233 72),(R Z5374 u36 36),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u44 Z2233 44),(R Z6570 u104 104),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2944 121),(R (R Z7105 u21 21) u85 85),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4308,Z7838,(R u91 Z554 91)⟩,⟨(R u91 Z1427 91),(R Z5653 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2430,(R Z6777 u68 68),Z2430,Z2430⟩,⟨Z3179,(R (R Z7326 u21 21) u85 85),Z3179,Z3179⟩⟩,⟨⟨(R u16 Z789 16),Z4632,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u16 Z1622 16),(R (R (R Z5980 u21 21) u68 68) u85 85),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2632,(R Z6873 u68 68),Z2632,Z2632⟩,⟨Z3327,Z7506,Z3327,Z3327⟩⟩,⟨⟨Z1011,Z5077,Z1011,Z1011⟩,⟨(R (R u101 Z1904 101) u102 102),(R (R Z6242 u21 21) u85 85),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨Z2788,(R Z6987 u94 94),Z2788,Z2788⟩,⟨Z3615,(R (R Z7603 u21 21) u85 85),Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37717 ok37717)
