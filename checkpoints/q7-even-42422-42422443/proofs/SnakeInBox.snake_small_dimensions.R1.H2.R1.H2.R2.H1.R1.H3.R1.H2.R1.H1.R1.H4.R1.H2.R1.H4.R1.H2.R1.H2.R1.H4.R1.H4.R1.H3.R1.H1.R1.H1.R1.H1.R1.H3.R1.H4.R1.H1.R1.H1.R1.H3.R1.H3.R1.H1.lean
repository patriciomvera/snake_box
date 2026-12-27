import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s15549 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 120955675049996) (lf 57349) (lf 57349)) (lf 1548349) (lf 131407143526599) (lf 3482023)) (node (node (lf 1204243) (lf 130853695766576) (lf 1204243) (lf 1204243)) (lf 1153027620231151800) (lf 139104127590573) (lf 123158390014004)) (node (lf 12819095707) (lf 7449731143) (lf 16443547861) (lf 6862963500321660567580)) (node (lf 16040468655) (lf 9298167940976811344076) (lf 2105473) (lf 131956429242426))) (node (node (node (lf 1597603) (lf 103364428267546) (lf 1597603) (lf 1597603)) (lf 33538661785629) (lf 128108608659657) (lf 878307490654584856)) (node (node (lf 954862087519273106) (lf 129757136912476) (lf 954862087519273106) (lf 954862087519273106)) (lf 7822338331541218279556) (lf 132507192058031) (lf 1035935129564659776)) (node (lf 11745419427) (lf 6241820741) (lf 16980599019) (lf 954873082634993692)) (node (lf 16174686383) (lf 140202699612375) (lf 141303956250817) (lf 139654084690046))) (node (node (node (lf 13355786375) (lf 1900648) (lf 13355786375) (lf 13355786375)) (lf 9298023808194401632412) (lf 9150666052579048063144) (lf 878297595452440606)) (node (lf 1677910025) (lf 110514274869385) (lf 141303419347177) (lf 1117009268907638868)) (node (lf 3959808045) (lf 122060220711062) (lf 114852675792889672658419772) (lf 1008908582387138600)) (node (lf 1515671) (lf 15369789603) (lf 3375401) (lf 103363220307976))) (node (node (node (lf 1155085) (lf 127556503011396) (lf 1155085) (lf 1155085)) (lf 12819325087) (lf 1126030764565946594) (lf 878304193461829676)) (node (lf 1279072875734867994) (lf 1794255) (lf 8389599349) (lf 131956831969382)) (node (lf 59927477723149) (lf 14698569883) (lf 9335178535360133824700) (lf 900815594528817196)) (node (lf 12416622745) (lf 134705812644037) (lf 3359035) (lf 8707908112678497615880)))) (node (node (node (node (lf 548871) (lf 130851279847436) (lf 548871) (lf 548871)) (lf 68723839311931) (lf 1044962122311188646) (lf 3539315)) (node (node (lf 12147957907) (lf 120958896275516) (lf 12147957907) (lf 12147957907)) (lf 565315) (lf 9298240007368015970476) (lf 878307492936286266)) (node (lf 999903581552459926) (lf 1695943) (lf 8658034793) (lf 1080958479038251036)) (node (lf 26941189365801) (lf 9298154428528259072156) (lf 70926889590849) (lf 138553499123836))) (node (node (node (lf 4630585349) (lf 127553684439066) (lf 4630585349) (lf 4630585349)) (lf 106115557187765) (lf 132506789404841) (lf 1116999920173121560)) (node (node (lf 1237015) (lf 8560289146082511536176) (lf 1237015) (lf 1237015)) (lf 1630279) (lf 140203773452463) (lf 1144021520621748288)) (node (lf 15503515783) (lf 134705007206597) (lf 17114816731) (lf 1035951070067343388)) (node (lf 12953460905) (lf 140202699514015) (lf 9482770506747171700928) (lf 1117024664419237990))) (node (node (node (lf 1122313) (lf 107763951239216) (lf 1122313) (lf 1122313)) (lf 8523358271) (lf 9150666052578913616040) (lf 1116999920575774750)) (node (lf 50031738724379) (lf 110514207752328) (lf 1085498367919587504) (lf 1117010368419266646)) (node (lf 58278008963116) (lf 8120885273) (lf 141304224768221) (lf 1026930677478359080)) (node (lf 104465954029718) (lf 8634112179769926238370) (lf 3440943) (lf 130851011411976))) (node (node (node (lf 24191134965764) (lf 129757136912476) (lf 24191134965764) (lf 24191134965764)) (lf 1581121) (lf 68726792429613) (lf 131954482970668)) (node (lf 14832345243) (lf 1925339) (lf 8389566549) (lf 136355549569144)) (node (lf 129754989985965) (lf 68725718605853) (lf 14093889002893577404478) (lf 7084387488397454164012)) (node (lf 16711688377) (lf 1062977070778040516) (lf 3408193) (lf 96766418878476)))) (node (node (node (node (lf 1204357) (lf 8117459182130410602508) (lf 1204357) (lf 1204357)) (lf 33539064438813) (lf 66527500755045) (lf 3449251)) (node (node (lf 12147990681) (lf 140750105870396) (lf 12147990681) (lf 12147990681)) (lf 1728707) (lf 69826438324271) (lf 1135014320964337722)) (node (lf 1368103) (lf 5839167571) (lf 140754200461496) (lf 6862999529118679597084)) (node (lf 35187660800044) (lf 567505785891504206) (lf 141304358904001) (lf 131956832010342))) (node (node (node (lf 13221568645) (lf 8781641055673546145818) (lf 13221568645) (lf 13221568645)) (lf 106115557138605) (lf 132506789388457) (lf 109964250284060)) (node (lf 10268893331) (lf 127007083520135) (lf 9372026984762365821102) (lf 125357748936804)) (node (lf 10920940896786378440712) (lf 1098999269653364932) (lf 9372081034554964132026) (lf 1080990364875931676)) (node (lf 8855301943827497320616) (lf 141302345490653) (lf 3547567) (lf 8190984947447971807240))) (node (node (node (lf 21991843241988) (lf 130853695766576) (lf 21991843241988) (lf 21991843241988)) (lf 4228243487) (lf 7449960547) (lf 123156577148968)) (node (lf 981871590655615122) (lf 127556839309448) (lf 1666398940121808978) (lf 126458871177318)) (node (lf 3288702989) (lf 6241869851) (lf 141304224653533) (lf 1008922876038512680)) (node (lf 3825639449) (lf 64328745918533) (lf 3473717) (lf 108860778528776))) (node (node (node (lf 918828892453707908) (lf 129757942218856) (lf 918828892453707908) (lf 918828892453707908)) (lf 11806492703664705568816) (lf 68177036607532) (lf 109964250431534)) (node (lf 14832345229) (lf 13758931085) (lf 7852433461) (lf 1144050657881211000)) (node (lf 1062952877965025420) (lf 68175962783772) (lf 141304358887647) (lf 1135030262943416364)) (node (lf 4094124059) (lf 1892455) (lf 3514795) (lf 122055186694156)))) (node (node (node (node (lf 1335431) (lf 8707908114877520871436) (lf 1335431) (lf 1335431)) (lf 35738221977629) (lf 57731206381608) (lf 3539325)) (node (node (lf 14295670937) (lf 120959567364166) (lf 14295670937) (lf 14295670937)) (lf 54980212441092) (lf 567514583058202670) (lf 963877535526600768)) (node (lf 11342766243) (lf 14430134419) (lf 8523849851) (lf 1080966175619760156)) (node (lf 11879702697) (lf 123710025195735) (lf 141304224686305) (lf 131956697989220))) (node (node (node (lf 4764803079) (lf 1605700) (lf 4764803079) (lf 4764803079)) (lf 139101174472861) (lf 136905372803241) (lf 1116999920441557020)) (node (lf 14429642899) (lf 8486430125394151096454) (lf 141303419363565) (lf 138551888470140)) (node (lf 828759099802173576) (lf 122609976533143) (lf 70926889492541) (lf 9298275991627431346204)) (node (lf 134153036562613) (lf 17181712604) (lf 3490077) (lf 8117261021547782684680))) (node (node (node (lf 13490135177) (lf 129754989428796) (lf 13490135177) (lf 13490135177)) (lf 12953575599) (lf 15906726115) (lf 1116999921246863400)) (node (lf 33537051025421) (lf 1679555) (lf 2056419) (lf 138553499082876)) (node (lf 7315234829) (lf 14832853147) (lf 139104664395965) (lf 1080989266169593896)) (node (lf 8120705081) (lf 128108474425541) (lf 3424567) (lf 130851011411976))) (node (node (node (lf 1155209) (lf 108863462883376) (lf 1155209) (lf 1155209)) (lf 141300197728433) (lf 139104396091621) (lf 1135014320159031342)) (node (lf 1302559) (lf 647239) (lf 16712114357) (lf 9150395792063801491480)) (node (lf 7449485359) (lf 123709890928845) (lf 1153061709118554302) (lf 9297996781644673400884)) (node (lf 137451705696443) (lf 131407277777123) (lf 3359079) (lf 96766418878476))))) (node (node (node (node (node (lf 155653) (lf 122055186694156) (lf 155653) (lf 155653)) (lf 35738222026805) (lf 131407143297191) (lf 3359091)) (node (node (lf 1237139) (lf 140749300564016) (lf 1237139) (lf 1237139)) (lf 1153027620231151792) (lf 9298240007368016167116) (lf 131954483036212)) (node (lf 14966579355) (lf 7449862223) (lf 16443547829) (lf 7084324429206577840156)) (node (lf 16040583343) (lf 8265136760400524181660) (lf 70927023841401) (lf 131956429291584))) (node (node (node (lf 873787397950718084) (lf 107762474844186) (lf 873787397950718084) (lf 873787397950718084)) (lf 68723570810925) (lf 128108608659625) (lf 109964250251288)) (node (node (lf 954862087250788484) (lf 130856648556636) (lf 954862087250788484) (lf 954862087250788484)) (lf 8412634141899923931268) (lf 140203907735759) (lf 131954483134528)) (node (lf 15503515811) (lf 121510330785989) (lf 16980599003) (lf 123158725361692)) (node (lf 12953460909) (lf 122610245099679) (lf 141303956119745) (lf 1144050659827368056))) (node (node (node (lf 1630343) (lf 1933420) (lf 1630343) (lf 1630343)) (lf 4362592315) (lf 8855486620552901755048) (lf 878304192522305566)) (node (lf 12416393353) (lf 128106595147913) (lf 132507057856689) (lf 1135023667417153620)) (node (lf 7181131821) (lf 999917328870719638) (lf 114852675792889672658288700) (lf 1080966176425066536)) (node (lf 1564839) (lf 15772475619) (lf 3408169) (lf 107761266884616))) (node (node (node (lf 1879154692) (lf 140750642741316) (lf 1879154692) (lf 1879154692)) (lf 17114325179) (lf 1941613) (lf 109964250415148)) (node (lf 1279072875734867980) (lf 1925327) (lf 8121131109) (lf 1117019164512288870)) (node (lf 130304812916909) (lf 16846119067) (lf 9445872510601273245884) (lf 1080959579623637036)) (node (lf 16711622837) (lf 134706081079493) (lf 3440955) (lf 9445777875628221857800)))) (node (node (node (node (lf 286739) (lf 7231916387398939181068) (lf 286739) (lf 286739)) (lf 33539064504365) (lf 1071984270166769830) (lf 3375481)) (node (node (lf 14295441555) (lf 122058407919676) (lf 14295441555) (lf 14295441555)) (lf 581699) (lf 9298226494919463764140) (lf 109964250529850)) (node (lf 319523) (lf 16040845519) (lf 13872528070710125199416) (lf 9150359765465805717532)) (node (lf 35737416622121) (lf 9298167940976408625308) (lf 141304359002353) (lf 1035953272043389028))) (node (node (node (lf 4630618117) (lf 129752707727386) (lf 4630618117) (lf 4630618117)) (lf 106115557187741) (lf 136904835915977) (lf 1135014318682636312)) (node (node (lf 2080579607) (lf 8781650099156684619868) (lf 2080579607) (lf 2080579607)) (lf 387352453672615942) (lf 9372026984762366017742) (lf 116561655914580)) (node (lf 26940786663433) (lf 14832804037) (lf 17114816699) (lf 131956428996636)) (node (lf 132504104607913) (lf 9371954918371161194702) (lf 9482770506746634698944) (lf 76974940848136))) (node (node (node (lf 13194743562244) (lf 120958090969136) (lf 13194743562244) (lf 13194743562244)) (lf 4228341807) (lf 1925227) (lf 1144021518340046878)) (node (lf 405340461017030674) (lf 1044945627757707400) (lf 1153054011731837104) (lf 1135024766928781398)) (node (lf 58278008946722) (lf 8120868889) (lf 139105067180253) (lf 1035937876733116456)) (node (lf 1515577) (lf 1876069) (lf 3375413) (lf 96766150443016))) (node (node (node (lf 11610988677) (lf 130856648556636) (lf 11610988677) (lf 11610988677)) (lf 70922862567473) (lf 59930498072620) (lf 1116999921515298860)) (node (lf 103914386186381) (lf 1053962173398220994) (lf 8389566517) (lf 138554572824700)) (node (lf 129754184654988) (lf 68725718556701) (lf 14093889002893577273406) (lf 131954818514988)) (node (lf 16711622825) (lf 1099005867797004484) (lf 3440961) (lf 103363488743436)))) (node (node (node (node (lf 1335429) (lf 8781641047976964751372) (lf 1335429) (lf 1335429)) (lf 68723570860077) (lf 57731273498665) (lf 3539321)) (node (node (lf 14295474329) (lf 108864805060676) (lf 14295474329) (lf 14295474329)) (lf 1859779) (lf 69826438291503) (lf 1144021520219095098)) (node (lf 3154452519) (lf 6107603027) (lf 136905574121656) (lf 7084360458003596869660)) (node (lf 35187660783656) (lf 427891448395448350) (lf 141304358772929) (lf 1117019164847833190))) (node (node (node (lf 1155205) (lf 8707908122574102265882) (lf 1155205) (lf 1155205)) (lf 106115557138589) (lf 136904835899593) (lf 954870333855924252)) (node (lf 10671562903) (lf 127008023044231) (lf 9372026984762097385646) (lf 126457260564582)) (node (lf 97318121824393) (lf 1761367) (lf 2072701) (lf 1117024659453181980)) (node (lf 1387172460931514421) (lf 15101313244) (lf 3383707) (lf 8707493781512778776584))) (node (node (node (lf 10268778631) (lf 107764756545596) (lf 10268778631) (lf 10268778631)) (lf 8523341871) (lf 8255299691) (lf 123158389915688)) (node (lf 981886983818403986) (lf 876635) (lf 2056437) (lf 16107962435)) (node (lf 7315267629) (lf 14967087323) (lf 141304224522429) (lf 131956429094952)) (node (lf 8120639541) (lf 13134604257418583777378) (lf 3522869) (lf 120955406614536))) (node (node (node (lf 1433759) (lf 130857453863016) (lf 1433759) (lf 1433759)) (lf 106115691421873) (lf 139104396091627) (lf 123156979802158)) (node (lf 14832607389) (lf 15906611405) (lf 16980582645) (lf 1144052856904466556)) (node (lf 1433647) (lf 558497487125119004) (lf 141304358887615) (lf 9150422825756193669166)) (node (lf 11585104751533025091610) (lf 61029942616135) (lf 3375461) (lf 127552744914956)))) (node (node (node (node (lf 1597575) (lf 8781713105571002810380) (lf 1597575) (lf 1597575)) (lf 68723839311925) (lf 65977744916520) (lf 3359103)) (node (node (lf 14295670941) (lf 129755660517446) (lf 14295670941) (lf 14295670941)) (lf 450406146856468484) (lf 567514582789767214) (lf 123158187761728)) (node (lf 11745435815) (lf 14698569875) (lf 8389615675) (lf 9150422815860589019164)) (node (lf 132503030849705) (lf 140202833862871) (lf 141304224686273) (lf 1135032465456332900))) (node (node (node (lf 1122439) (lf 1622086) (lf 1122439) (lf 1122439)) (lf 139100905971885) (lf 132506789159081) (lf 1135014318951071772)) (node (lf 14429708439) (lf 8486466154191170060422) (lf 132507192107185) (lf 139651400097918)) (node (lf 1044936280432255142) (lf 122060220809414) (lf 70926889361469) (lf 1080958479843557416)) (node (lf 1396149973103722518) (lf 6913040483) (lf 3359007) (lf 8191047997842755108872))) (node (node (node (lf 13490266249) (lf 130854501072956) (lf 13490266249) (lf 13490266249)) (lf 12953575583) (lf 16846266603) (lf 1135014319756378152)) (node (lf 51129237069837) (lf 1794253) (lf 2056403) (lf 139653010710654)) (node (lf 33538393350157) (lf 14967070931) (lf 139104127525053) (lf 1080990365681238056)) (node (lf 8120639529) (lf 130307497681093) (lf 3473719) (lf 140746616209416))) (node (node (node (lf 1450125) (lf 120958090969136) (lf 1450125) (lf 1450125)) (lf 141300197695665) (lf 132507057823917) (lf 878304193998700596)) (node (lf 10551960982613777399830) (lf 778319) (lf 16980549861) (lf 1008898685977034780)) (node (lf 11142328850567662002214) (lf 139103322218709) (lf 1153061709118423230) (lf 131956429193268)) (node (lf 1126004373065261210) (lf 128108608643271) (lf 3408231) (lf 103363488743436))))) (node (node (node (node (node (lf 286725) (lf 127552744914956) (lf 286725) (lf 286725)) (lf 35738222026797) (lf 1071984270166999238) (lf 3391859)) (node (node (lf 1269907) (lf 107764756545596) (lf 1269907) (lf 1269907)) (lf 1153027620231119024) (lf 9298240007368016167084) (lf 1116999922052169780)) (node (lf 14966579351) (lf 14966972615) (lf 16443416757) (lf 900814493943431196)) (node (lf 1071961176731410598) (lf 9298167940976811344028) (lf 70927023841345) (lf 123159531028564))) (node (node (node (lf 1089541) (lf 120956614574106) (lf 1089541) (lf 1089541)) (lf 68723570810909) (lf 136905372803303) (lf 123158389784600)) (node (node (lf 954862087519223940) (lf 129757942218856) (lf 954862087519223940) (lf 954862087519223940)) (lf 8412670170696942895236) (lf 140203907735727) (lf 1116999922857476160)) (node (lf 11745419399) (lf 14832804051) (lf 16980598971) (lf 1117002669220626460)) (node (lf 132504104607917) (lf 140202699612319) (lf 141303419248833) (lf 1080990369707769956))) (node (node (node (lf 13355901063) (lf 1949806) (lf 13355901063) (lf 13355901063)) (lf 4362592303) (lf 9150634525732254580904) (lf 878307491057238046)) (node (lf 101165338640520) (lf 128106595131529) (lf 141303419314353) (lf 123159665205334)) (node (lf 31888924573730) (lf 8120885333) (lf 114852565098911132447113276) (lf 1008911880922071080)) (node (lf 1564823) (lf 15504007331) (lf 3457321) (lf 122054918258696))) (node (node (node (lf 2952896516) (lf 122060555403356) (lf 2952896516) (lf 2952896516)) (lf 17114325167) (lf 68726792478821) (lf 123158389948460)) (node (lf 10537361549) (lf 1794243) (lf 8121131061) (lf 1135033563021803622)) (node (lf 130304007577741) (lf 9224371956933029675162) (lf 2089087) (lf 6862999537914772619308)) (node (lf 12953526441) (lf 9003074085041039229124) (lf 3506491) (lf 84671790792716)))) (node (node (node (node (lf 548883) (lf 7305703363693911605260) (lf 548883) (lf 548883)) (lf 33539064504349) (lf 1071983720075411622) (lf 3408249)) (node (node (lf 14295474323) (lf 129754989428796) (lf 14295474323) (lf 14295474323)) (lf 1614019) (lf 9298240007367613317292) (lf 1026927929907249210)) (node (lf 15235080355) (lf 1827023) (lf 140754200461544) (lf 9297933718055750565916)) (node (lf 35737416605737) (lf 1826911) (lf 141304358969537) (lf 131956697792612))) (node (node (node (lf 9463472261) (lf 130852219371546) (lf 9463472261) (lf 9463472261)) (lf 103916399665309) (lf 136905372803301) (lf 1144021517937393688)) (node (node (lf 5838675991) (lf 9445795942803289505896) (lf 5838675991) (lf 5838675991)) (lf 459410047710543878) (lf 9372026984762366017710) (lf 117661167542358)) (node (lf 57727649128457) (lf 16443482325) (lf 16846250171) (lf 1144037461124431900)) (node (lf 16174686377) (lf 9371954918371161129118) (lf 9482770504547611443392) (lf 76974940848136))) (node (node (node (lf 21990836584452) (lf 122057602613296) (lf 21990836584452) (lf 21990836584452)) (lf 4228341791) (lf 7449976939) (lf 878307491728326696)) (node (lf 405355854179819538) (lf 1044945627757707400) (lf 1153054011731804336) (lf 1144031966183538774)) (node (lf 1417261) (lf 1794139) (lf 139105067049149) (lf 131954818482216)) (node (lf 4362543157) (lf 59930162520133) (lf 3391797) (lf 103363220307976))) (node (node (node (lf 11611119757) (lf 127558247841886) (lf 11611119757) (lf 11611119757)) (lf 96718788228421268288241712) (lf 68177036656684) (lf 1135014320024813612)) (node (lf 121508719730843) (lf 14832738501) (lf 7852564565) (lf 139654084452478)) (node (lf 1062952877965025420) (lf 68175962783828) (lf 14093884496544365527102) (lf 1008922876306948140)) (node (lf 16711622809) (lf 1099008066820260036) (lf 3522881) (lf 107761535320076)))) (node (node (node (node (lf 1597573) (lf 8707863078881247084556) (lf 1597573) (lf 1597573)) (lf 68723570860061) (lf 66527500754985) (lf 3391869)) (node (node (lf 12147957893) (lf 129755526299716) (lf 12147957893) (lf 12147957893)) (lf 1613893) (lf 567514583058399310) (lf 109964250579008)) (node (lf 6912548903) (lf 14430150867) (lf 140754200363192) (lf 9297969746852769595420)) (node (lf 11879702701) (lf 567505785891438622) (lf 141304224751841) (lf 136355549610104))) (node (node (node (lf 13221601413) (lf 1441840) (lf 13221601413) (lf 13221601413)) (lf 139101174472885) (lf 136904835899561) (lf 963877533110681628)) (node (lf 10268893319) (lf 8486466157489772093634) (lf 9372022478413690945710) (lf 16107765955)) (node (lf 101716705222793) (lf 6376054855) (lf 70926889607277) (lf 1135039057962696732)) (node (lf 169332575764533) (lf 140752589668572) (lf 3375389) (lf 8781280757807751200776))) (node (node (node (lf 110511187370119) (lf 120958896275516) (lf 110511187370119) (lf 110511187370119)) (lf 8523341855) (lf 909419) (lf 131952670171176)) (node (lf 981886983952621714) (lf 58280156708930) (lf 2007267) (lf 16107962563)) (node (lf 4094009357) (lf 14832853203) (lf 139104664527069) (lf 1135030262674980904)) (node (lf 4362543145) (lf 13134604255219359170628) (lf 3359031) (lf 122054918258696))) (node (node (node (lf 1695903) (lf 103365904662576) (lf 1695903) (lf 1695903)) (lf 141300197744829) (lf 139104127639781) (lf 123158389964846)) (node (lf 121508719730829) (lf 14832738445) (lf 16712114405) (lf 900805697581842456)) (node (lf 3288719399) (lf 123709890978005) (lf 140204578824415) (lf 1080969475362652206)) (node (lf 138001394393243) (lf 13208364209916567371814) (lf 3391845) (lf 129751768203276)))) (node (node (node (node (lf 1335443) (lf 1261594) (lf 1335443) (lf 1335443)) (lf 35738221912093) (lf 132506789404901) (lf 3383707)) (node (node (lf 810733705035399300) (lf 130855172161606) (lf 810733705035399300) (lf 810733705035399300)) (lf 117111747322053) (lf 140203907735787) (lf 123158390112320)) (node (lf 11342766215) (lf 8043744303020015894674) (lf 8523833435) (lf 9297996768450533867548)) (node (lf 12953460911) (lf 123710025162911) (lf 141304224555201) (lf 136355549806712))) (node (node (node (lf 10134560903) (lf 1802332) (lf 10134560903) (lf 10134560903)) (lf 9298023808194401697964) (lf 136904835670185) (lf 1144021518205829148)) (node (lf 14429642887) (lf 8486466157489704943750) (lf 141303419363561) (lf 123159530987604)) (node (lf 1044931881915957384) (lf 122060220809366) (lf 68726792364093) (lf 1080962877890134056)) (node (lf 1564857) (lf 15504023779) (lf 3440927) (lf 8707556831907562078216))) (node (node (node (lf 110512261243017) (lf 120959433146436) (lf 110512261243017) (lf 110512261243017)) (lf 17114341567) (lf 16040943843) (lf 1144021519011135528)) (node (lf 51131384569883) (lf 1925325) (lf 1859795) (lf 131956697751652)) (node (lf 59927477755949) (lf 16846151899) (lf 9445872513900345000124) (lf 1117024660258488360)) (node (lf 8120639513) (lf 134706081112293) (lf 3506487) (lf 8117414143935113560072))) (node (node (node (lf 1450121) (lf 122057602613296) (lf 1450121) (lf 1450121)) (lf 869299194305118384) (lf 139104396091565) (lf 878307492533633076)) (node (lf 1288081174635470870) (lf 909391) (lf 16980549845) (lf 1080956280014962716)) (node (lf 11879702695) (lf 123709890928797) (lf 1153061708313116862) (lf 1080969476167958586)) (node (lf 137451571470490) (lf 131407277777095) (lf 3457383) (lf 107761535320076))))) (node (node (node (node (node (lf 548869) (lf 129751768203276) (lf 548869) (lf 548869)) (lf 35738222026781) (lf 1071984270166999206) (lf 3473779)) (node (node (lf 1728659) (lf 108864268189756) (lf 1728659) (lf 1728659)) (lf 1153027620096901296) (lf 8855504637150434525356) (lf 1135014320561684532)) (node (lf 14966841503) (lf 16040714439) (lf 2039929) (lf 1008900885000323100)) (node (lf 1450033) (lf 9298167940976811278492) (lf 70927023808577) (lf 16107962568))) (node (node (node (lf 872488965) (lf 122056126218266) (lf 872488965) (lf 872488965)) (lf 68723570745373) (lf 132506789404873) (lf 131954482806808)) (node (node (lf 954862087519273092) (lf 130857722298476) (lf 954862087519273092) (lf 954862087519273092)) (lf 8412670172895966150788) (lf 131407411994799) (lf 1135014321366990912)) (node (lf 15503581351) (lf 14295916741) (lf 17114816747) (lf 1026943870812586012)) (node (lf 16174686381) (lf 140202699579551) (lf 9482770506747171700960) (lf 1117024664285020260))) (node (node (node (lf 13356032135) (lf 2097280) (lf 13356032135) (lf 13356032135)) (lf 4362592287) (lf 9150666052579047833768) (lf 109964250300446)) (node (lf 32437673631771) (lf 127556839325892) (lf 1153054011731837160) (lf 131955758227542)) (node (lf 58277203640354) (lf 5839167513) (lf 141304224768237) (lf 1080969474959999016)) (node (lf 1368215) (lf 15772442787) (lf 3522857) (lf 129751499767816))) (node (node (node (lf 2953019405) (lf 127558113624156) (lf 2953019405) (lf 2953019405)) (lf 17114325151) (lf 68726792478765) (lf 1026927928967725100)) (node (lf 12684861595) (lf 1925315) (lf 8389566565) (lf 1144040762276560998)) (node (lf 130304812884109) (lf 1810525) (lf 70927023726687) (lf 7084360466799689891884)) (node (lf 12953526425) (lf 1099008067021611234) (lf 3375425) (lf 1146892)))) (node (node (node (node (lf 548899) (lf 8707655913298387664908) (lf 548899) (lf 548899)) (lf 68723570860085) (lf 1908841) (lf 3424633)) (node (node (lf 14295670931) (lf 130854501072956) (lf 14295670931) (lf 14295670931)) (lf 1630403) (lf 1957999) (lf 1116999922454822970)) (node (lf 15167963299) (lf 1958095) (lf 1153058410180968632) (lf 1008901984511967260)) (node (lf 26941122248744) (lf 69825364418591) (lf 141304358904033) (lf 1117018065336205412))) (node (node (node (lf 1122437) (lf 140747824168986) (lf 1122437) (lf 1122437)) (lf 139100906021045) (lf 132506789388489) (lf 878307490923020316)) (node (lf 5838725143) (lf 127008023060679) (lf 8855513644349823500462) (lf 15034024131)) (node (lf 10920940896786848227366) (lf 16443416773) (lf 16846119099) (lf 1080989265364287516)) (node (lf 16174817457) (lf 9371950412022486253726) (lf 9482761497348356702400) (lf 8117197971152999383048))) (node (node (node (lf 21991843241990) (lf 129754184122416) (lf 21991843241990) (lf 21991843241990)) (lf 8523341883) (lf 893035) (lf 109964250382376)) (node (lf 837756402579759250) (lf 127556839325832) (lf 1153054011597586608) (lf 125359359549540)) (node (lf 4094042157) (lf 6376104027) (lf 141304224719085) (lf 1117002670025932840)) (node (lf 3825639465) (lf 59930430971973) (lf 3424565) (lf 107761266884616))) (node (node (node (lf 13758734477) (lf 130856782774366) (lf 13758734477) (lf 13758734477)) (lf 11806492703664705601592) (lf 558506284292014124) (lf 878307492130979886)) (node (lf 12684861581) (lf 15906480325) (lf 7852564533) (lf 1135043458626453624)) (node (lf 129754989961356) (lf 51133331177500) (lf 141304358985951) (lf 131956429127724)) (node (lf 1531963) (lf 1099008067021611204) (lf 3547567) (lf 120955675049996)))) (node (node (node (node (lf 1204359) (lf 8781650055176219508748) (lf 1204359) (lf 1204359)) (lf 35738221977645) (lf 66527500738601) (lf 3416479)) (node (node (lf 14295441541) (lf 130855037943876) (lf 14295441541) (lf 14295441541)) (lf 46184119418884) (lf 499957839600140334) (lf 954870336271843392)) (node (lf 6912598055) (lf 14698602707) (lf 2056315) (lf 7084387479601361141788)) (node (lf 132503030849709) (lf 567505785623003166) (lf 141304224751809) (lf 1026943874570682452))) (node (node (node (lf 1613957) (lf 1540156) (lf 1613957) (lf 1613957)) (lf 106115557073053) (lf 136905372803273) (lf 123155771842588)) (node (lf 14429659287) (lf 7896134315035445444742) (lf 132507192107241) (lf 136352865214584)) (node (lf 128105521160329) (lf 122609976631495) (lf 70926889492573) (lf 1144046257217454108)) (node (lf 16443220149) (lf 17181712606) (lf 3391773) (lf 84671522357256))) (node (node (node (lf 11342651529) (lf 127555966140476) (lf 11342651529) (lf 11342651529)) (lf 12953575611) (lf 16040960235) (lf 131954482937896)) (node (lf 1286173) (lf 1695949) (lf 2007251) (lf 136354475827320)) (node (lf 7315365933) (lf 16846135515) (lf 139104664527037) (lf 1144037461929738280)) (node (lf 4362543129) (lf 130307766132963) (lf 3408183) (lf 129751499767816))) (node (node (node (lf 113261375897734) (lf 107763951239216) (lf 113261375897734) (lf 113261375897734)) (lf 141300197744817) (lf 139104127639725) (lf 1116999921649516590)) (node (lf 990895282651873420) (lf 15906480269) (lf 16712114389) (lf 1080956279746527256)) (node (lf 4228259887) (lf 139103053766869) (lf 1153061709118554334) (lf 7084387492795500675124)) (node (lf 104466222637210) (lf 13208337187768711561254) (lf 3457381) (lf 130851279847436)))) (node (node (node (node (lf 1597587) (lf 96767358402586) (lf 1597587) (lf 1597587)) (lf 68723839311901) (lf 136904835916005) (lf 3408255)) (node (node (lf 954848893111255172) (lf 140750776959046) (lf 954848893111255172) (lf 954848893111255172)) (lf 125908377215173) (lf 140203907735783) (lf 1026927930309902400)) (node (lf 15503532199) (lf 1744981) (lf 17114833147) (lf 1080969474154692636)) (node (lf 132504104607919) (lf 140202833862815) (lf 141303956250849) (lf 138554573062268))) (node (node (node (lf 11208302727) (lf 1818718) (lf 11208302727) (lf 11208302727)) (lf 9298023808194401697948) (lf 9150666052579048063176) (lf 878296495940796446)) (node (lf 1253401) (lf 128106595147973) (lf 132507192074417) (lf 131955624009812)) (node (lf 1044936280432255112) (lf 118211594469526) (lf 114852675792889672658419804) (lf 7084387486198430908456)) (node (lf 1515687) (lf 15772459235) (lf 3490079) (lf 1114120))) (node (node (node (lf 7379454317793297612932) (lf 122058944790596) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12819325103) (lf 16846282987) (lf 878300894926897196)) (node (lf 51131384569869) (lf 1695939) (lf 137455329886418) (lf 1135032463510175844)) (node (lf 59926672416781) (lf 14967070875) (lf 9445872513899808129212) (lf 1135039058768003112)) (node (lf 12953526453) (lf 130307766132933) (lf 3522871) (lf 8781496930589865377800))) (node (node (node (lf 11812307080) (lf 129754184122416) (lf 11812307080) (lf 11812307080)) (lf 9445602264933595545776) (lf 132507057627309) (lf 109964250480692)) (node (lf 10671579287) (lf 6375989319) (lf 16980549813) (lf 6641602571436743295004)) (node (lf 12819243183) (lf 139103322218653) (lf 1148555359906676926) (lf 9298023806540972556346)) (node (lf 137451705688218) (lf 128108608413863) (lf 3539303) (lf 108861046964236))))))
set_option maxRecDepth 524288 in
private def p15549 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x272e0e38184939314ac1318578938f098406949c586c60d844e1c3db07c6137a4e0c123078a043a4dfc2c1118526f605d8340937713ec1f349b986060b524dbc25f03f126d6192898e820f041408381c8936703a404280d293630bac069852d03f126be043833706390fce18083f2935b02144d088e09357263c17549a988d6112c1754995851e26524d3c04703912696226846a93470bcc2aa832d0711232e22b88ca93430e2406982611251267e16080370656267604f80a50166266e0f080c49333056448645ef860e17ba4cbc03300e1265622b8954814f13e4053499385de0f7c21a4991813a141404f441987e210624c7c45b131b116426f4959813a256404f498b8a660db24c4c3350555261e49584df08b60baa4c2c3df0ec5260e14682ef05d5260622a82d492ff137419e461588ae0c1c25b8614814f078c28840a1810e0c72008c0a7002202824bec15100c911d617783db07c60a7c495838908ea0baa4bdc36109bd252e17984830a9715542a5892b1296137a4bcc151123d25de17989758aa2120a4b9c5af0b5a147c2bf48f987ba23e22edc3d30bee176a1b9c53306e525c622b84bb090d25be1a7836e92db0bbc1f1848b09fa0a9a238c53708e10ad61fe82b491970c2c465496b8a020f9a4b4c3cb063e0a9a4b3c53708d925960f081b892c7036c03343ef83ae0fba4b0c02b06430c8414b495f864e137a1f7c3ef04dd257627a841f077a0f9a4adc5ed09a100361a8800d0195256628281b892330d44066800d801a0b521f9c3f30559236e0f7814a8ec70bb401b832b054d187601582968c2f0afc461461587fa12ba308c307056d18260bc87628c0f0c2402180768c0314ac13181f88bdf0ff415c4135808617ba099c133026a07222b9c4a311b5030e1878572805f00bc061429785120a5a14dc28905350a661448298855b0a2c15645f188221e52155c28b055517be18389188b8f17bc2e345158c2214522dcc5f10b7117de30085f68c0b185c30245f58c2e18522eec6170be916de30b85b68b7718742dd44d18c1213422edc60709a106ee2ee81ba8bb3176c0dd45158bb206ea21ac03105450c662d0851481730c6405c41eb83d610d2477c41f11dd0af614782bc856b0a3c15a46f983b21be218ec29106390a8614682a085770a3c15d42b7851e0ada1e4c29307910a9e14682a6854b0a3415242a3851a0a8a2e4c28d0b91255e18f838292ab0c1c175492b86ae24aa4a9c2d705c20e0a1f0c3d907c2137a4a8c28d059e0a8a01fc567093100f601e803e929f0564032403f807e07224a6c15900cd245e013806291870a3448b45d78376134446185d692570d5426f4855801603322efc1bb0bde177a2d5c5ab125616b2410c7eb10aa036c410494b85220baa4a4c5290af5251e29e846c8ae715cc0c184b0904b209406f80dd0fc920963f780d910492516002814692870c5426f441b8796106a026c12d0099181630284d0927f24fc06649418066039404280a48b7f17c42df493f8016052a490c005029501460818920809f0144000804e927b071413e493b86520c8c4984939851a00dc15349378b56169c0f4827c8237046c0c2493592620baa499c1f70a6124c622f845d09bd24be0a9846c925b007c175456189aa13642b0492b89e61582494c52503f1249e14984de924b079c13e4923807601fa2b1c0850ac52486042835f01a1247e0138064897f12fc257491d8062017a48dc04105820ae248cc3fd057e0ae209bc53308d9030e09b80c300bd245e01b82ed06560a8248ac11507e9244e17880709223128c24e82ea817302e419e48eb84c623aa487c7e901b6212a486c02b00c9242e0f1809c8bc309840fb45b58bc218742da80e08a2b07a421b8514921307b446349038872240a483c25d0b220a12482c0c703e5186e30e861a920707ac2874901838a0a1247fc02b00c510f621e88dc91fb0c5419f45cf8c22173a47dc61d0bc1047e214811f081123e61eb84de886b10d428748f789b615722e9c265095d16c62d885d291eb147c2bb45c58c021712479c52b03fd183e308860e91e313ec2ae460d906e05543f345cd8b9a1832413c1f1104d17b62d885ec8bfb18042fe48ef89ea23b40df850e8c0713e40f1850e8b6716cc30184d091db0ef420445cd8c2e1732475c52b0af517562d985d5037517e630e85f891d313cc28748e78a56137a3fcc87f02b21fe2472c51f0af1158e1ac80d08abf158c269855e91c702dc45ec3150679179e26c83e684e3091413883ef837622f42f343e982460f14203428787d213541f74283850e06f414148e1810a03421f2c50107c9237e2c9825d0af509de13d8277039122de0f485148b9300d445b417b82f606ec2e486110bb10ae614782b891bb07ac28a48db893a0bac18b83a10a52236619e81c50af5235e26984db066104fe05b80c4827b04f40df813e91ab049c469c3bd080d234614483cf00520a62467c45705d523361ad84de91970d7c175404d80720132464c45502f2051a463c4f30a2123160f382849187185c30248c1889e11aa45fc1bb0b9622f630e85d49177047c0e441fb84c614ac0fd48b9861e01da45bc2f1054522d60f380c4916712a43d4c12708191d763d484130eb922c608f840682e301b40b848af816e0cf23b9c243048a1dca1fac3bb07e91be60e681d70df1) (q (ReplayFast.packedGroup 6 0x15f20c8ca8303221e2a468c2fd110106460c88834880703c409f43d188060af20c8c7bf005206441e6c321107906463df884311a20a24014884505320f3451482fd07a20642468c30f142220ec021828f05ea28a4468831f10820ff401982bd01e204fc1a98a8b13e9284651482f905560d1c5084a8d810a042209fc0b9014a027c0f0813e9517112c09bc9e912b6053409b4a8982d227a2497c44f125d28d60a689e892b70bd407883888f172a0c03f4191889a054c0bc88d905aa11b40c88a350932146c104831312b61e2a302c6050bf62452543c3490d8d272e0e289ca950b0d3c500421b84361732541c0790fcd278e07380d28587040c3f8400b86a20374005402f858600bc4f182b894fb115453e4a818306181a51dc15d128d250605c80229243250407282f506b227a451d892094ff0d4450049cd86be273253ec179092d22c617a88b0933f115c4cf49b386b226ca53dc9cd01ed29e61a880db06e11f7e0aa87de94ef0b6c174848888e70bcc2428473091529d642d80df10d51eee1a8834f0f7522ae17e82fb115529ce0b18a718ab61212533c2f30ab6299c537c16312ad261e179898694730b5c51c49b9869e11544dc4a6d907a29ae06d881c94d30534486497b86c625ea533c2e9070d299616d82e90915298e16882b894c30c3403b42e385ae0b8c2454a4789a613641f549f3817607224cfc3fd13e500fe181803e9233037448c406982c201a2138c1d504e108764cf88c28433087410c45cd83a617324f9c18113e505261248148945b104c5164a0b860e282a48ac413122927a617a89e8921308d452345958b2a2422511c0351445287e1788a1e94bf02dc47e41eb89ea07aa51cc2e30911255e1798a3891630d644aa4393869e0e4a2e9c5d30955108e1de84231161187630e895711fd244e01a89128ac703a42b14435858210d252ec3571385284601c8a10855b0be41564a5b86b203b41c441ed83da14424d0c0890045249e148892692430bd4078808506b226844904a598796230249ac4f70a190dd6146832306ea24d252bc159123d12b625784ad04ce117c52ac39f0af5254601b895092730bbc49c4a5380720bfa528c0db122d292601882c10541273604280d489670f2c3b144ad89660b8c25645cd949217344e64a4f85ee01c24c4c085019d0bfe17f8988904b0fac17783e6904320944104a4d89c6105c0ed850a949713ac0d948dd88722372524c4e50365291e0ef8a4589fe06e2521c59703d2231a1bfc37f077129060ac8842947f173c0d948558a3607ca2b5c2650af905262c285190ad505160a4814505a62152065c35101950a6e1e5831f0535144e27c81e30a2528f60f184f9037128ee11d838884bf097c0fb4a398ab6122250dc28f0522286a51bc237050528d60c781d5032115662ac84de91b3115446c449b821e008a24ac04309360b4c24a491983e2115448c4a3385ce008a00cc01907d20ae2518c0e700a1032e06d80ca89370c241ca839101f20ccc03b82bd02e60fc424d49eb85b627aa517c031054928b608a83f787760fda25fc30f030212fa515c30f0086100415c492d86c607d44964453889a114c2ed400b82ae07c4066800b029523060a988c0945300a414b4a27858a10d2239c2f305d211cc1c442ad80720ab2512c15f00c9255e06b8956934f02ec19e4045808a269a511c2f1054128860a8890c943f00d41534955851e25522ebc3bb0bad28760218309056d0ad618382b4943702dc19f4a19838a06f4062492d925a034a50bc9cd0b9a06d250ac2ed054d284e0d182828eef0bb401882a68ecf03cc0084765873e099c2be470385ea03d4038409783ba02ac28a408b812e022c011421d843a08841088776816b02d410c86ff04061c0a10cc0b5040e08343b340b58e021d9410c876881630b9405a80b100452846014804a941f154c1c24a0d897227ea505c401057909c60c5811304e1282609687d6939b13944e64731882a1cc2503c0450571281621088ec94070a841f6478d8e9a1e3420b87949403113417e82d4872f03e4199839693ff057c236438b869e0bec16a4385870a0b6c1c5414b889e052a155c0390555123608a84130261121624282dd091927f609384068ad30e6c46f84db115d148e011812103911486290852305d5094e129856891cb10441fa48d982f205222f7c2c3008217ba3c9c28d05da0baa2a1c4e906d6150a3c7c21b0365162e2c58265094a23923c5c585049209ba3a7c4d309ae0e6c46c474b893e15f23a4c78b0e9e1d2c20887488f171e3c20b84150f151e3e3c984130f1d27ee22b848893f3147c2bd49f7869e0dc24fac35306160baa4f9c4bb061e12ba4f8c03907e527be2258533091127b618e898e8b8b17142e849c7938e23824f5c2e9090d0e0e174838293d300cc078807093cf0cbc4af492181ca238246dc44f02b20b54032834d000a236c06940c9889e056416a806700ca0324490498d891a121c290898c93cb116c22c83290646137a498c92901a90286050893085770a3c1e083bd00460aec15c83050171278e1ff81c893c300a419049df88ae12c203ac2e100ea23824eec5030371276e231816893030c044c049d9877a137a4ebc35d06b6270a4eac121021d274e22782d493a30ef4091810e93270b144c94147889e054c0a349cf889e051a4e6c1d30a15) (ReplayFast.packedGroup 6 0x2ac2158c9650a0613e415881a908922102521c3af076d27b62888a430b460e1242bc8571052037443347318e661cc437e49a1891229dc4f647a780aa0312346c2d705c2199e1c483b8863b0c7429884de8c6b097454c42cd80b222d2158c1e10372135451e89dd081e0b340d4863508120a3c0d7878d0562270408e42cd812a02440f089dd147a02243ae8909059a046420b8635835e0aca2f8c07d0189105e0918634859b070c20b81ab117604cc146828f081e0b3435885f10d65105e0d782e705b2120c0d180710dd2105c34686670dbe084c54b4417882e195a3aec1e104ae26840dc42b385661d743d3463582520472319c6350c660d1431c49a189a607e208ec0951341046608e811893fb27f415e4b03894a061222fc45f05d52c061ab835515ff270c3b149f9951a08722e9c5d313f1003e0078146823304640114afd8a4e15da57dc0f31551233e18788ce87070b741c14af990f626bc3e94af79542221257ac32f143d179e26985e695e70f0408749bd873a26f226ec4dd09b20d92550c1f110451e96010810f09ba13641e38aa08eb7137426a83308eb302cc1a0c39f02110ace159875908221d6a159c417082a1e9205ec0b900460acc05e83408e3b03bc38e4af183ee07e40428363136104e60e181bd027126ae14689d713552bbe22b830b1305265e01b89c3054520be17081428ef3060c45c471d85ee265a38ac41703a11c460898189025d12a60f8882e884312a446a42278842234a108c2110416088c110871c8423084438882270ef1084610982110e292a5e54b87fa95cf06fc0e380c494b700c452d49ff80620b04020805e938f1f344d7c12d108118160f48604892b02144e341b589e206d223ac35b135d0de605d8ae686eb0de41ba4143851a11d2066c3030929000e031806706a2000c16a8143019900be020802e87bb0da44ff43d787ae0f72576c03515a52bae03d819095d313741f349498956174c4a44a07806e2b4a4ffc44d13fd22f650388bc95cf0e7445e4a61814e0272402c4a504ca15e20cdc19b02350f3e40283cf100d24861958920894f129c09383c283eb0d8c0fa4a5b886a0b0402082bb14c108be1178a5a95cb0f2c50f4ae3943e244c240838895c3287c241831f1315283653b8386896712cc460499782ce265a4ecc35b06ba0ba418585710972283424384ab0a9e276249dc93b15c1298621a896b14911c5e01d8a608e27048c1e28408845f03cc042822f136518162d0842d0a1d086e0f484f50b4614420e8c589043504c60d985c5026106d60e881b484330eec302421790ee056c44240b5816a086410b8711040a1c4a10bc21704161c5a570c28d05da27d256fc2f30aa2283256ec0db00c52b6e27b85108193253c00380c895b3010c18482b89193019400288c895af115c17989f495ab01f40c84ad385de0f7c15f82a29247248c45c4ad185de0f7c2414acd806e008a55fc2f3132929c60c0830f08ae12ec2574a0982ce293a4f8c09f03c202924f1c2f3131a1554242449b80860c241478a09057202e41ff849a87bb0f744c344618ec60d4c23087929283010c184828f128126060218309051e0b444a0ca09003225022d6c8af057900260048a0084ef09dc2d643bf86561d8c17680f306a626bc3c98389077e15320fac08503ea278a3f2c1a10c0d0f0e1e18406864b01ec03e87bf064a27c44204325864a1f9c48f8a57029a00dc42182ef09860f7c15383270c1b0cbc4c64325864a1f9c01389f110c22664438860d0642219a306c9f110c2247c0a6815514e2215a192c3250c1a1f9441c802707991f964c087ef157e0d4451887e493030a2c4c04325959e183419288428c1b18345664acf959a05643f34acd923e1f9a565c07d0fad2b26177828d01e6156c461832b0ec611d455bc2e1071129c601480f30ab62ada537c10300ed29761aa8a5c8333066403b43258ab603cc0b182f3098629c45378a7714720f5c1ee82e707120c944c349cd82062732563c08513c5236e04288da92ff0fa4087897f057911861df846109a60f9a562c06500020fca561c1590ff92b0605b8340957f1fc41a787ee957b0bf417d881691ef135c47b44738056018c14c829701ae11ca533c0f314cd15661e582988a9b15342ac4ab982b2226a54bc15915711e561928087013d1e463ca8791082a1d32415ca9710552aee00b809c90b3216406f8868957305544464ab785320a5c239c3cb063e11ca55ac523024a0722559ca3d0145155e0b184850aae26322b1c2f31366158c1308a7303f224a422d848295630ba41c44aaf90d2036c415422f845e0292556c55b05e6122a555c7d301b61eda009c01d0026027a538c4c314e12aa62ad8472954f035c0284aa584f2029a551c27903612a861b282ea808b011419c82bc86db0d3c1b64a9f803a004c0524a9d85a60db2034c0df00d12a6e2248447077a0fb20a2c1f101b20512504c043056d06460c88a9d10fd06460c881591535229650488a4953b06440a88a9b921a064254bc0d910b1283e0798a0e951b020c546472f882e1cba229c2fd152d114622884529533077c0e444298852132254bc44d092d2a5619980f9072511be0ae846e952709640c2446f8a7a113c2374a3f947e178a548c315115e0272547c42105790c06226830105a92a2e2d2828294530cd4356478b84ba))) (q (ReplayFast.packedGroup 6 0xa3416c848907d910fe0d7828504b60314029868d00ed105e4b2895687a3244c38e8286878b09640cf8284875706bc483410d873e0ed201ec0dd011202542c985a504ea0264158802f0a060784062805900ae014c01e8447021a0b8e1f58825054104e650d813885630ac42d180a6856303740448099012a00bc1e885030c0a08c4119823503c20e1445a80a704f209d4086827307560abc3b541258cc604943b042af9002054443d42738e3a244c1f6412584b204942914139851a0a4c16c89a107d9046612e858d050900be04c802f056203741188233046a07841668095054a105c08c82af04e604e409982e315d621da09cc13908820a12139c2af01ba08c41198095023201c416c8272855f037416682af04f206a4301875c855f03741198417059a08d415783ab8e261c8a157c1e1018a078406e802f02720a142d182b1078a0b3402b8748827309d41dc4119882e0b3406e802f056208cc11a81e1096204e415783b9055e09e413a85a3087e04644204139812a0b34152813907561ff2220c5a302310f3e13c844087570ac409c83cf03c212c416682b1081206bc1d58448882f04e401781e1100201e40624273859a037413981a9035e2a6420b84428883054c3fc43c58b4a133a18ec15310f504e60f084b103c217c40f080dd046a08a4119823105620b3418e83c5012a0a943828139005e0184204885c827304cc09c843f881e1e342d287388273036c030813908132b5403f413990c2208c09c8118878b0ac452041198b3a046218ec31d11690eae55280dc863b13e416680dd03c2144c28882750b42163402b8053007a110a171c91315d6054c44a42af88121c9a099c7070ee20dac3b6405d8ea21bea01ec0dd036e022404a8229046a2a64091803b146614c4493841680770b94011402f81ba08cc114823503c20b8c04c8965133600f401782e506aa0d5c1a988af11be025404481b713da00ec2d28275023201743d3844100460f141d54119889222ec21f403b85c61c2c017c0dd046a0b8c04c823307120b644cd838303c200bc1d880950112046401d807704b2148a017c0dd046a0b8c04c8233007a266c1c18965076e164c13a80dd036e022404a8229046a0784086802f15820c7201ec0890079046612d807d050900f60f080dd05c602640998a1b012a0464289899b0eee0ac401e82af15820edc02085a504ea008c54c81230e6d0abe1d884cf10821ce415982af058d00f60f080dd046a08cc17180990266286c04a81190a2615a44cd838312ca0ac413c8273153200f420b8523096a131c39bc2b3108104ce171873704ba266c0f08593050a029c09980590ebb06bc3a4c78d10811cde06e81b70e6d1ce614284cf038604ec3c6473781ba08d411982e30132266c1c18965045207841d58095021a096c13a8a430e170d4c1db410d85262a6401e810d0045046608c8a9904e604ea1d5c92b06390b8e06e8233046a02641c242b181ba08c411982b101322aa2158c2b101ba08d4114823114ca2b1a158c0dd046a08c415886350e1607841718a6513360eac38d825915310eae12d89f30756042238dc05300ed1c2e06e8235046212142d283b88c6720a4319886685630ac406e8231046a06bc24242b183c2037411a8231090a070c14286310562016426085a10c12105c3a488408c67036c3f946318e3a01fa304c2d905ce122a153c2ef054d0ac606e8235046212140e18057056116762d28284856306ac0f08285098204f213ec24d1209037615880dd03c2070c13e459b8c62008a258c05701890f46219851282db1c6c39c82130e15037606e809102da266a0dcc3b30e4505b604c8a3d00a60f4450d86328273096c4c440dd9532096c3ae80d7131202640dc82b10506167406b80dd12ca0b9c0f08a9913ba0f4414185a30b4a1e9c02981390f7103760f08099056218d439b81b9050616942ce816d0b462a6406e89dd08162864166805708921e34438440b85ee120a06ec1e101320ac431a873703720a0c2d2859d02da118c25889e903c202642058aeb01b912c615889da82db035c4108965070612c40b689dd12ed0e0e16b8ab68373035c54c825b0e6e18d4158875d01320a0c4c481b910420e141c189530aa2166c258816d82da20ac3c281570f1220b4304881e8f13055c06c87e90c121fda3c2c87502a6182442d41b983720a3c4cd804107a11c4e3c2836b0f1110263cb836b0f3506e63ae8a9904b62a5c15882830c6a06e40f080c503c2277406b898901320e1402c805300ae102425e87dc8813144c42b87490e261024149811c8817277450f41b981ae2a5c3ae8a9904b6262415882830c6a078420589dd1612035c04c838503c206e451e805900ae13542d3840d09821d2442b4b0983c227740f081b9147a13542d3840d0992016402b84448817035c04c8a970eba2a6412d89890c6a0ac40f080d7070a0a0c4ee8a1f01ba064409c840b0fbb28f42d3440b8b42130442b82cb0815037642980dd10b9102e205874881bb037441147b98f1a112442b47af8f721ebc06c87dc8ea31d441b587548e6f0ac40f0825904f90f460f081b9023a1354087414582aa0512092c259024a2a62023c047060e0f4239ac7350b061cda158c2cd05612c1e20b8634960b0364411482b90561fd2558c28d05912a5e0f08a44856306bc158496585ba) (q (ReplayFast.packedGroup 6 0x1a3c12183c1013218a40eb816b018e192438d8379094a1b2423f80ad022e06ec2dc80e3028224321e0c21f01ae005400f8685013a073452585cb11f60f04324875984ce1d623a7c8470e461c1c134859d0b120a34148833111ae14143a788050d0a1b2423f81cd1496091408b85cb0baa02bc324879784ce295236dc3470d5907ee36d869c836f0a4c14881fb036e239a068c2e5003e034c3b580d08e471c8c2c485870de51e4627e828d05220cc236dc6db0b0e1b5a3c7c6b10f1b0a341478437058d1a86148828f0d411e2613284a503351e1628183ec8c7713dc1984389908e0b9416c8015003e18ec1c485890c7204e45304777868e1b1a340c6e90dda160c375467595862252332c6650ca619d4340827f0db11dc6063881c8df71bec142476d813a079c483476b873e23aa202c293051e1012234c6690dba11a4375476183be02723aec22b118a02723a8c6d70db6160c36c47498c4e0d2c35f423d85260a3c25087a88123005400d842f08f6017c11e809104811ce614688388e6f1b642c286da8e0f1c1c36c4727802a007c051411d89fa0472391c6f10b0a1bba38dc8470e0e16242c287650de11c5e42386a70d4a160c35487650d391c4600d87108e27214c13588488e230b7c03b470b868a1a5a383c5890dad1c1631485890c411bfe1a286988df7096c03b4405893e1012350c39b06751a3620986568cf7147c49344b585ce0b7c0d581e5078a12d2337c0590145198620a86b68cbf05043474217842e1ff2326c6b70d72160c35d447f88fe19ba2e2c5c50cb51816149828d09ea0faa2fdc6b108221ada2f8c1410ced16fe2df86e48b8b19342c486588b7f1b8c2c486a08b6b1a5435b85890d71167637586e90b121a8a109c6ed0b0a1baa105c20b0cbe1a1c109867a8417082c33082230d21082e105820f0cd9165e147828d058d15d63568a1b0c45150e1a386288a6f18bc34482150d4d117e186835d08bd00be177802e8a4f070448044ef86b22afa223c59704e90a8e22382ef05450ad615f82b4894714dc54e8966835707940d58906893b160c28c854288ff19e42c48676875f05643f543a982b225144a740b38166099c1cf810911d626cc1da40b7816e02cc1d7427f89d606cc2e28710831307340c441eb83d612120b5c5b510a903ee06380fa81fb0e3407e406f917e292a035c591035e09fc0b5816704ba08c411b806f00d6132c25184a5118a2aec03b416b84ba06bc2c88285037e01bc03f816b0f16061438b416b894a248a037c3a904ba06bc2c882850382231413f8237046205ac2bd83a500de16fc488413189de04c20b5c4a3093a15d40b58108875309740d78591118a09fc11b82310af216fc1d4416b925a01be037847f02d50ea62938529035e16443c583a90b3916fe00f801501391676175847f099509fe2c88a128463077c118827e8ad3049c0e44523885e0b1a26dc2ef132d133e22b84b70955131e10786fe897b0b8446742e985d22592258c3570a420e22244c79d0f3e16243c1432385da29241918329086a0104160803106ae0aec26f446794ba2992224c4bb13f5105e2ad8416845f00dc176832b045d0b861aa82e107ad111e4eb8aee888700a414c44418a8e153c493443f8746269a0f9c11709260fd207dc24d03e603ec2df85e48837044c0c5812e83ff07fc11f437185aa27bc1b843d585a228aa1e8c31707420d921e7c58d0af10f0628d827c870b29043f342e985d2268c4da438392a20d2420d4157889e055c4a3437b82ca27a21bac32906e90c760a888c885c70d4406d828b05aa019c2338a78850f0a540158a21050d0a9e1778037054e11d401742b185a22872143c321109109e612388bf031109d60f4850e84e707a42d18ada846b1c6c03f418989d61e3a09cc4f703d904ce18f8ae4824b059c07a855b141904861be8330823b0dec19840dd80860c2453140958612010c50e842705790226209884080e31d143aa85850b121e8a02ec3bb0bf617741ea4055830e01fa029c3a704ce02ec2bd84db068500f612880ab0ba900be1f189aa805b22d406e8055005e140c1188235007a014c016403d851a0a4c17383eb07da1304220402d805e0784044809500460f0404c802d01ba015401e8503096201641718071098212f45018a0f04ea08a416d8ac7153209e41188233046a048402e811d079e04ca08ec31d109604940bc886a80bb21a41188233046a04cc02e84430ff206243874071807a0ac406e82350b4e2c1c223402d805e140c06e8231046600b4038805305b20474139405583c201540178139035e0a140e18af28273078406e8229005e022402a8095046a01f4483850300a600ec519802300af14c4493405581ba08a411981e1005e022411a82310a060ac401e80570132025403e8385050a070c12d82590272262414383d10706015402088ed0f2218cc395438383860e0a143c1c3087e0154143443f888e0ef421f83ed05420b5c38d443f94721c6a01ec03d00ae266a1c1c139050f2bcc011403d83c200f414383c5013203741198235087d0a1e01e8099005e140c06e8231046608d40f08287018a015422483b9076e25941c183530f260fb4149811d87820472224ca770cce0bcc1dc428781ba08c411a8233005e140c1588099050e00f41dc428792ca230c4ab8a9b050d110e53687e68883) (ReplayFast.packedGroup 6 0x246126802d00a61aa4423859d0166025a01ec25d11e500b602988470aca02443a88681016e160c352802d035e00f412b8015003e1d74141403d908e160c342851905ca006c16f801f0d1e093c0d78283015608dc31c80d3007a19640f283c50df500f6293820f09d6073c0c48677022600f4142825b0c9203ee51f827c807b06f40f386291496172c01e80fb0ba906260e7820f04b208f41e286e303ce04543148a4b0b9623ec2ea827d01f702b432486c9073a0422055c8470b061a3c0d785270d0a083c12784eb0a320a4414780fb0cee096411e83c50dc606fc0e581e503ce02ac0c286590c52172c24781150c3615b42ea838d015a0d0c36440fb908e160c32f866a8157072c0d9402d8122014c42380b70b061a942b28681005a08cc0d78282805b077c09788470b061a3c31c81af050a149c12d802d0c9218a405580fa825f077c12b8229050103ee28c8291051e085407d838d071e0cec36440b7908e02442b2875100a61a9c377812f03121b0c05b819b869618aa05bc2e505be00b405b83b68313024402986a7108e159434081af0aca014c353812f0a0a015c0ef828480af0b9c172825700ad04be04888470aca1a040978189087619320c4c847012215940c4412f8122211c2b2812f0313165c326412f8cb60244377868709ca074c02986a7108e1594340828d051e103c09786df0c9a109c37282c90776012424685c10b8617e42ee81f3122a0f4c33c848f08c6067c265412f8122211c2b28681085e193207ec1c3037e06bc1424091822203f436a80910d7e029c0c4868709e222dc10d840f025e1ae20c4c0fd0daa024435f84e9022222dc10d840f0d6a04be21e842b108e1bac28c86830dba195c37081cf077604bc50d86c7062216cc2e585f3036614e41e9412f863e1c9a07ec11106321ae407e878f02220c6409781398d5e0244355412f82220a4414786af116e103c21284390d66193c08a80a70cfe073c09786ad067e286c4de80a90c46191c0da8255117d04be0e781150d5e139c28c8311027216c42e381b3025e08040c38a8a82730eec268411180a61a8c3c6869480a7211c02985650b0a1c8c109878d0d71014e134884700a61bcc09c859d0dde062436f8111081e104420285be8223014c3798847027209a437781d903121b7c2da859d051a0a3c08884a5033611fc2ff85c7058e10ec20d85c48223014c379884702721c1c13486ef03b2062436f85b50d421b2c2ce828d051e27243488349068a0b24163862b0d860124213843b013216fc2e281110d0d066e2ce848f094a127c23f85bf022e0fd20c4c84704d204e40c485b4832f107420241898272211c134859d051a0a3c291413980a604e435c84330b2d04e602981890dd5024600a801f02722b6c048890a8313014c0c484370d71062602986f303121b9435c843d0dbe022432d4189884a101208dc437126904462098115040604c2029c847036e014c0cb81110e6e1b5440284d31206046a088c197036e014c088819b03121e3411e86bb0d42201426985170a5607b4481864f0d561ac431186ad0d161acc0ea811509d202b418882430bad06260cd884705260a3c10986bf0dba1a8445984e90d6a1b1c370843d06221a341dd80a70d0606242e585d10b6617dc29a83d28337211c27a81ed01fa084c35f86270d421dda0cbc1b700a6211c38881970222066c0d082130f1a1aea0d0c2e705be0a3c35087650f2e145c0d381a111de03f425741a785be165c3c6842b0959068624786b50c9e1aac35886ad093e13a418882190d65066e21e86bb0f2e134c48186b4832f211c39b86d511ba046e0cb811b01fa1b3a0cbc6d5086e1aba08dc653080a02243684111851a0a4427b809107120cc207ec42d0c090246146829106fa18ea037c293051e1acc08f864e80a7211c2c482690c721674383872300a61924037868f0a5623ac1318805073615e423f86c9093e02bc2df81170e461624300822d0d0a073413c406f80a6211c1348589041201bc3828847022207bc13487230b3a0a4c14780fd11660994048866b032e1ce408d806d0322133403f847b00b21112048c8470e4609a42ce873905ce0b640a687890b8a06340d0819110ea133424580910c6103f6134859d05be03f2088c72304d2167416f84a501fb11fc07e81410cd503f60d3806d046901be13488470b121c8c0298649048e16740eb80ab00de1454059c0b3093e12942df811708fd02ce08888470b3a0a4c147840d0b7e045c08a847f0b8a09940cd406f908e162402986490156091c39182690b3a16f438884a501fa15aa029c8470e461c1c134859d04ce1c6c1cf874b094a16fc23f8117108e16243b5868f04121c6c2528773051e014c364806f0166211c2c485430d8101be049809b0c521be434280ad00dd06de423858904d2005400f80d7043e0de42ce87070e4603441e0809d1322027c0db868f048616ec3248267073e1d2c0dd45bb851a0a44063816b06ce0cc21e0c0d7108e0de4383872301a2087c2c4828f0eb219243a782470132297c34283c10d920734525868f015e172c47585bb01f91d3e10f80d7002a007c05286c1036e0dac3478243018e05aa1bcc0d7002a007c1bc8139014e02921bcc0d7002a007c53041bb8b7e1d3c06b88470e0e1c8c06882690b3a087c2c4873905260a441b3832d11ce)))) (q (q (ReplayFast.packedGroup 6 0x66c36140ed803601ac07680fc822f070449e40ed8042005400f80a305ce0b9427c89270a6208a400a801f1565027e219801a80430a3400a801f051e006c08b809f004204c442381fb0daa10dc08d82cb0c0619ba068c01b15aa047a04ec34f05f6274a02cc18703210086010823900b20a0c220819080b30a3c00d828d025d008600d8015003e016403580d1013a00842a480a681a3027c00d806b022e03b202cc01b051a0a3c02c809f022e034204fc01f0272006c03580150232027a09cc37f0263006c146828f08822b54164412f80fa0b2208ec06b0139045e08b811c823f0a3c558411d80360a3414780590a3e0084393410d8b2e006a070c0eb1411031e0e7813080df0a14029402185260a44070401b8d5e1ad400d864f00de04bc35b80210b0216942cc858f0d2a1ae435d8519023a10c408f80c7021a19c2010c01b0c9e04bc35b8847007a1ae401086950b0e1aec33d84fd031104be2cf88dc823f00f42c084e105260a34148861f0bea05ec355850106620f941b384630a7d0436148828f021a052208ec1d9007a16042838291051e1ac42fd811d0c1617e430d81f3029219c4086c38d067601cc356838f0c8d00862cc8293051e047c0d68283077212d42ad84ca803704e435b801b030e008408686b90b32211c097869505060ee42ad8190825f161c0c586bb0b1619c2086c1390d6e1ac4148828f007a16042d2858f149a1a5435d860b031617e430d8671029208f41c686b3067628a45164021825e1ae401e85a50d2a062c0c686710cc608f423d86b3021a10540e8867e803704e435b81db0042005400d801f032e04bc35c803d0b4a163c34a86bb033e166c0c48121851a0a442808120833f092428c803d0b021384149828d043e09b42f585e90c1e17d4285849d0a82103c355846307c904be27d812e832f04e435b86b1032e067c08c86b8833f076c01080150036007c01e85810b4a163c52686950d76184c38a82490bda19fc136809b043e166a0cbc1390d6e0626355817b868a0d2c2ba413985220a3c2cf8139007a1ae42ca88c70c46070419f86da81c313fc26f40d181c21e44068412f85260a3423c83ec823b138c208850a82330a34148811c822f13f433d4113851a0a442828330822319a41118682821b0a4c14687848133026436340fd8d7a18941a586d681a31b1406886bc81f716842c880ed81c2034e31280d30d890386172829105be0a3c19d833f01760eb206ac4eb09c21a12069c3490dad03461a38624818f124c129405380a600f4353402d807a00b437940b78fde14f43f5405784ba015a059c5a501f902be279844681570c5c21f403d8a6600f2054c2f715c1025e18283be81230b6c4ec40458382011203bc2ed15c5017e1458300807b024401e86d5035e017c0488847012e00f436a87510356241c0ef82830402072c0df825d160602a424f80770dad02a64238097007a1d4436a809104ba241c0df8b03050608040ef81cb00be06ac149828f1392103405780778ca6199420a86d080bf02444238097007a1d4412e86d5002a007c0d28a3704621db201ec03d00be01ae147828d00b30164164403d80d6024400a801f035e0a0c01e812f0456027201ec02d012200f403b806b035e03e439c82e5003e1a4c06a87710c7a1c4412c80ab032101de00d803d01f20b7c048806b035e02a403b40af8d1e17c4335403d80d6024401e80b3035e034414180a9146e08ac076810d015d02ce01e802d0c96040c1db403d80d6025c048802d007a1bc4316864b04b606bc2938109073a0d2436640ab805a024414281e50cba06fc14180970de2017c17382e505b20a441478a37045614c424588f9140a210420a86e6807b01ac04880ab035e097401e8527015228dc1a080af8c7e19040a08642815702440358015003e06bc3b0890680d7017c146828f059201ac313805900bd01ae035802d0dda1a8454340998692189a035c0970dd1017e35a80970122211c02f81ab0c99017e04b809100be026432781970d6e1acc0ed8661035e01ac48382830152198c0ef82010ce209fc33f40a9920e06fc12e8b028133025c326884680bf00b435d8099002a006c04883ab03ce017c39c806b00fe18245754099835e024204bc091005a07a404b878d07561aea04bc09103d200b417386b50b2e10ac28884d30dda097408c84bf079d024608880530d3a0edc02986a50d3a024433e81d3005a1aa41cd839f0d32191404c86890a36083c04b83490c41026605780530d4a211c2ce802d0d520a4c148852b11ce2724402848f093e11fc2df8251022e17642fe88e5068a1a7c2808696812f014c01686a90d4a1a741cd8699073e025c049870a812f014c32286a5012219f40e984eb01f618ba048c02d00a61aa41498291014e1a9434e80970132239c054839f012102a60298291052600b4354809911ce1a2405386a509c2211c34e80970a6e249c28b80d10b3a1ce405586450e2e099c3ac848f094a127c084862108fe16fc05481dd0496045c2ef83b502f618641b381870a8a118c0c840ab85220a4c01680530d52026447380a70d4a1a7404b80f90121026602980a70d3a025c17282d90a0a199a04bc053005a1aa404d86970d4a1a8437f409180a61914344851b0c5e14dc13e80c70bc617942e785b901c20dac34b80910c42026433e81d31495) (q (ReplayFast.packedGroup 6 0x36a0b8ca4702e104de1b287a5026d05c626e836509ae0faa0b5c087010a0d920b0c4dd009905464e2804c8203271c43a40db8152157200bc0fb0af604043bc8017019d000e06d800282971edc06d87ae82930cb44da40a1865624ac0508792828f115c25c84aa82370bcc25c811a8247116c09140d981b2222a0a1c15110ed05062b289de827325e43eb4137863600ea098c34d009904be2388969094504a629e8a9d1475048e1ae804c82430aa4000411f861a29ba08ecb010219046e22b89748233230c4c282ce822b0bd41a98114822f11dc1744115861a0132068ca1f15ea257a063c179028d00e618588cd0099001651889631039000641d80d1106a00e4063800502a20be408a806500020bfc033883f01ae0144064881c822b04540a8830f11861d8c03380d70286210a08ac15100ca000442182ff05de0434033883f06be29b200ac01508bd044e00a84b08223005455a410d802a233a05ec015017903f600a8af081f7005446540ed802a2b5a06ac01507ad02ce00a89868117005404540a9802a148202fc0150ae5013600a82ea804700540114039906a02a40638005009a054401c805f01660194033800101ae0bfc43689a500a20f2c3b1863280bf005406a806505da000417f886f0ec60c341a983cb135100e605480c7007200143df82c500bd035617c886b00ca0b8c0338001103a29d417f8a3110dd017e42288c302a2019c41e83dd00bd02ce1f9800112f902a6063800500721efc41a8843132605444228ac51081001601c80a9018e00144cc807d0f85001605480c701662664424815104020be4145806500ce001449780c913a6273c0a5836902ee05aa059c2f905162664429816100ce035c46d8b04815300e40598acb1072031c05480d50ab6034a06ac0c700560f32059c843009a02a406380b30ab620e4069ca6908e502ce059884910ba0544033806501b6000440e82ff1462217a059c02b12fa02cc42540a98152034601c807d0f7d031e02687e68153013405440b3850e1fa2054c8350fce20e4486814f106d026629781fc809b00e403c87be8093005422b82f7119e12dc1878ad701660b841fc840b12ee174c267403980921f9c01c883b01322114026809b870a247a026ca7107e20ab2024c07b007320d44bc87e7007220ec024809b009a0be4421844d05560cd4195813706a620fa026c83b0072012404d8845002a0bb44218a5313d21d8c41f814d079627d4225846a809320d406380a9107600e40638049009a25f44c287f2809301244be8a110fd9031e01c883b013601de461832b01e21d8c4178076807300e4421883b05f20a2c41e844f02ae274c1c5883706a220fc518881c8137284441c4039906a00e404d80a9804e1f9a04dc97d0fcd012601380290fd900e6063803905ee20ec17c80490136210441a812d05560e0c027409b88ae12dc1ef883d0152294c1a68aef107d00e6063883b0072026c42283f31081026e41e8835108a0be4145809b029a059c41b89b911b2246441f81ef139a207204dc3df143e0c7c04d8912818f031c0148838818f20e441d832114222172059c01508ae0c3c17984bd1295029e1358192813f0f2c4a8409b81ae0dbc072835110390266192883a812700540428acc80eb08ec522406f88b2260c3ad406b8a02250a02dcad907f6126a02bca0b021d014e2c083b6807b00540748359010a125417a8075136100b600a81230252008a010c90f1039007e1608a1c803726bc454812d10f9005639c802105b20b9c00f80150906034200ac28d051e006c1638021002a014c26284c10321007e086801f085e006a00fc10d003e027c010801500a6006c2d786e900d61a8404c401f821a008400a8053013e16a200ac015013600f400d802d00d603ea00ac021005a006c0378015003e016c08e82d905ce008403780930a02120c016805b013600f402b85a704ba035c47f80a708d202cc0d4819d15462234300820a816702cc077880681670a3c492811711fa034a053c1a3046e05c2049c02100de00b404d803d00ae169c17282d9051a0a441478331070e024c493856f0676034a02bc09b007a00b4037802105ce0b9416c828d052213dc2c6805706620e1c07980e91266249a04dc021005a1b6202dc2e505b2026c1c38112805b01bc0108291051e09cc00d806b0166044c02d86ef0c560d2436586a106760ec4016405b80de09cc00d8021051a0a3c16382c90092016c05386e900de006c148828f0166044c01e83b10676008414682c70592012402d80a700d60262059c02100360a3414782c70592012402d80a70d060084037827300360a3414782c70592012402d80a70166035406381a302210356374803d0b020a3414782c7081e1732063c02100de09cc00d828d051e0b1c164804900b6029c059803d0b02035420782250446031c0e98a16818f008417382d90c7219ac090806d09061022059c28d051e0b1c164804900b61bac053c40f035e16940598427085e149c141803d005a1b9436f86350402196c08a80c70d0d01be03780ed0042029c08c80fd0079029e035801a80df03b40108015003e163401e806f033a068c33c866d0236029c052822b02821a42037c58d03d20974037411982321bba08dc25d03d2163414040fd8b2603f2076c0ed004200b42d1801b00d616943a486e88233) (ReplayFast.packedGroup 6 0x160403a802503461dbc484877b111e228c11089f680eb026447b860309e602bc26f877b0f0614943c0820310b501c6009803d0b020edc2c080db00ea159403881e9021a033206dc5810f421e2c47a80da80eb160403a410d8b02068c03ac07501b7036c24440ed95fa23d456840d98b02004c0b180fb0ace0edc07640cd84ea23a41f1848480bf00045038872807b040406c810d0b02004c437884d00be0334445828304d600f4445882702f21df412f877480bf0364086884d0b020ed408d888b0506017a08dc71d0203036408687f1109a288442f40d982360dec06c811b021a1fc442f802b0ab2158a06cc11b021a1fc442f881d0056040406c8062823701ec08687f110ca258442f40cd8b020332076c58101da1e8413488f50ad612240f581b0821b004c000803f108903361db82f3024900fe18480430ace0bec01f80cd02e60fc43038397057904060b1802b00c6035c539829b082d03ee0098844807f0c2402183030ace03341f8803f057a0b4c0d240ed8f421e2c3c1401b8036013206dc57d0aee06f4269850e81a301840a540c3935e1f62010c061004101161828044814f113c1d4409989aa13642ae40718f3a01c43cf409184c22a0203ac7a10f3e16143c140718b061e8202fc26b0f05012637a872506961c8201cc2110e1a131c38040258f421e742c38782802f1bf439787328027004c00b804900be004c00b812108ae00e40b3870301ea2ab4489802507960a644494039824200e402fc013002e03b417b8307132a0d5402f818301aa046a02fc0130e3a065c3df801305ee265422b801711620264021819700ea04f41aa835701da20d44d780a7012200d44e18a1502360edc1948377126a0a0c495840b1416017c03888468123221457b8743029e12e404840a780ea20d401482990796046c41b814f0239024614180a71542024443140a791221c4c0c940918e261cfa03ac2f7132a0c1c0768457097605942248adf0a9610044a4401780261c7400b80008073065c00987d1110e0bdc22b810d00f621e409e818d135e029c44f84b9018601d400dc52f03f1005e00980170026006c04882f701f626540cb809900720a0c06887db0fa61f343db87cb0a7609ac0f8814f0efe1da423e877c81a3006c01c801305ee2654048835b002a0c1c09b80d1006a270c06d40d18036004c01c845705ee00544ca8091032e04dc08081468073004c17b899506b600541838457097215c401c84ab138610040684137829a05c208ec0a7108d006e00d81970f7d006e009801b002f0bdc4ca8043002e05ea00dc013028605ac48980d7060e00d406d82f7132a065c22b804300f6054409e8099026e14a405483b302820a0c00d811d0e8212a4448416b907a065c0098165027a0ecc0b589af0ea612e423e8755106e14ec423416b8026059441a414382d6010c00982f7132a0c1c0cb84570066050c0cf416b8086004c0a6819702d60bdc4ca80330286062c0b8c835106e211c4d780a682d70bdc4ca816512e205ac0b84183860e115c25b83fd1291024617b84570616013400a84bb02ca024201cc4b9007101d639d874300da1bf41068207042a1cf43a3875f03be01d20a0c4570972030c49b401785ee26541b08363060e115c30a84b707fa23e40c189eb0816133c0fc806d002e0bdc4ca806d0972115c240854f0281050e0728142812302440a3411d823a1d1209bc307026d040606e84a10c0e0e8c158401b935e2be400d81010336220a0bdc30707fa133c15e852907a1051e24388f114ed00e600982f7132a0c1c0cb84570ae2051c20080390a9e102c27a85a707320ac20b5c03301ca293a0a1c043060e050c1b0836306be05ac0198991007627042d6414387aa25ea0a0c30706c615744bd80c308020f2449484af003a01cc067411d8eaa16143ab401380021f9c0a0819708ae004c0bd87cb02861f3c179811c828700ac4868299029a056c1e58aad0f99004e0a0817b00260bcc086835706aa247c0a681a10ab6119c0a141a195fe085a009c14105e6010c086835501da009c18382f308ae247c0a68299052e018c1e5831f08e6035c2a584010792282c457801282f7065c1838457097613bc1798a710302267c0d3810d0802181c4ef83550166252c13383e3021202ec1584141832e050409087d100fe1f4c0bd87cf035206843ea41a985de069a0bdc7d303421f543d6802b03561f4a0a0c83d024205ec3ff819703520d3c0a0807e835304840bd87ff032e01fc40181a705de27843fe417b800206cc25d83070302181c4ef80f90aca05ec1a781a882f7009c48b817b154e20fa0d9c19700fd06ae0c08607020605ea0d3c4bb060e069a0d4c2fb0729069e0c0810d0c0e0e944ef41a586660e420d0c34f02830bec25d81810282181a0cdc53b13ed065e03c81a10002065c51087e680af0ccc0238056832f065c55f83231071065e0cb88390fce20f41778a49033629ac18f896f107d065e1878457032e20e20d0c07d1069066e018819a832f0bbc0cb8982833f05c424580a9026d066e16082a2832f271421a418d90f2053c443418b8972115c4aa830702e2120c2a38137826e0d9418b8046827727fc09d81c10679024622b830b012201320c4c48513d624c201cc0150071050618780f900e605041ca417b95ba207206dc2ef08ae25b4243848b0972))) (q (ReplayFast.packedGroup 6 0x24fa005c00b0f8101460ac89628007001c001400b80162072025cadd0f6d0036500800700c5002603d88390132000400680091462207452887e680930d9c0b182a7005e0c7c1a689d713162992004c001009211341b383b3091e014407c8073002e20741a88a7f14a2018400480070ce61fc40d781ad007e01ac34d8651009602b413840518fca181c369819507161dbc0ac87f0809300042478367008a026c3fa4045806e0c2402182ef140e25040248051007300e408481c30f4a008c05c80450579014618480430fca181c0be87a50046021c05c8557044e0af2024c16301ce005c47087e5138a27aa00bc0e700a1003600b844d05fa123c1b38049001a035c410805181fe0c240218051012603b450e82bd057e0fa2006c0f906ce245c00680b7103a27dc16140498fca181c0b9817f033a065422983f115b20afc24783670092035c48b81570fd50126067882103ee1c7c3848719040a0eba022c407078613744c1401b8612010c24783b300e61c3c01c81090386099c396849300361ca201cc1c701760af400dc4070786058200cc1f90a5a006a00bc04306ce00dc06c80f71042005c15f8ad315b2287444683ff03720ce419b80190bc202ac1ce83a7020e27040118045011e05bc05a803904f6157a022c2a1054a0b7420f841d07c214c413b855e8033223456c80430c0e05fc0ce81950ad207dc05a81e103c62704011808f0091005e1b380d9104203dc01b8043091e033400b80f90032008c04080450fea032c40e404586ce2084184801d854e00bc18f834d06dd006601b8309008600741f48019057a02ac4ce829d009a0f1c022801d020a03144ac4045837e043a017c2ef02460a9c03789e6802f00dc18480430fca181c0cc817302fa05fc0ce819503ee01140118087005e223405a851301e61cc446a801681e720640a28832805f0bbc153802f0c19011601b801d07d2006415e8045066e07244f8832f053a0a7c4c6888d021e02d426c83c70ac2144c026816d002e0e641d087350b5622b2066c367104203dc01b83090086123c1d980cd0c6e008c05c82bd122e03cc0398a8d0e1e070c133840707861cb426e898309220e2c40a40f38fca1caa076c037027e0c9c19e40d9806e123c1b380d901ae033c56988590fe9033e02880850086024c01b830907d2006415e813f053a0c9c19e81c501fe03f406740d98086024c06c8043012603b405fc103017e181c26c89d481db010c0498085122e123c184804301be201c17780a3063e0cbc193836f131e04c2051c03712722bcc4ee8ae70145037e0e081bf12fd036615f89c115b1033601b830900860fa415e813f063e25bc48b87f081870c9c23a40998132211205fc103139a28c44db86068133026452b807b0fcd0266009807b100e01ec009809a80d70bec1c940539122014c4454015857e17241ec8a2305e20ad404c801500d502c60ac811c814b037c0ad806680bf048444c402d8386234a008c02d109e030c05f8035005a01c402180cd005a030c05f805f110601c4184804300f200d4078832b0ec604fc15e895d077a0f9c4dd850312b6004454f80a5143202c454688b50235033615f85c9057603b202fc02d107e0ecc02f887a817f00b405f40c3805a030c03f8121101a0644066880a818700b406180d881c703cc4fc40d994ae1f2a061c02d017e03340384089889e02244a740bf832221da036c9af0e9901863698a00805b0644016883880b704843ff404f87661d4a016c02d00b6048444d402d819a00b401a806d005a018402d80350612010c02787e101e21d8c19583cb027e229420c82bc809f010c1848035114a013c05f80f10ec60cac3ca80110bce04fc28184df077a0af2030c02d00ea016c1d9813d114a1d4a016c061005a016c40385ef013b0c74453402d805a018602d8139100d016e02d80790966018402d883f0242226452c8a1f063e0ecc369879906da11941c54089800e0e2a030c05b006a0184036c2bf0b920f64076406182a6027402d806102d2244c3b7837d14b2287a030c83f00b6027417d830900da0bc407a80610fb623042a983cb143e03641ba80c3011229f206cc6d3070e0d344e9406180b6027409e818f02e6018430380d90ded01b602d809d027a26bc027806182a60d9c030873b031e064c0368169048a075c37e820104de17a42db80e2813b016c41f8075027a0ecc3698753013a2be2094c46f026604a202fc6d30139016e41f805f00b612cc09082fb10220d3c4e983b30da5016e03f82c10062016c016405f800201fc09d82ed00be296a09dc83f107a0bec1a78a25000e274a09bca1d152a181a092c0b91522029208ec0df00cd00b616080410062296c16b82b7123602e4016811d062a0434517411d915e04ea08dc5a90842181a086c4d715d103b615f849a8183063c027817702ea03041f740bd938202f206dc5c914462b641de896a81b328644fc40cd85821e1c4df83b2815f238c5174099857e0ff418388bd056901d618482bf00860ae41fd80350935017e17682c50062289c1ec849a80a700f4029899300be01fc576800080a7014c00980db0ace2112038c12110f1017e01e8581002601c407683b70f42159c207805e80e3160400980710ace0edc06d407181b21604009807111ea0edc03a80990f3a142442040998aaa160428640758a66) (q (ReplayFast.packedGroup 6 0x1c17e800300162022003c44f02a6000c005830512360fc4020846d14fa1fdc51280c900ce029c003817305aa047c1b4883080170b040208305123617245118423123a2744045400982e6003a001c7bf002e000c0c3807f0002006400a800908c6005c001818715120054005800d0012118c06d8043060e025c01d40158036005441e8017000600240948836802b20f410082f1006a03bc489814d002e000c0968009032604bc060400b80160024231800d002e000c0c384c9003a0b2c00a401d85e2002c006809f0049006e00688408017002c0048463001a005c001818709920072005c00b0012006c422400b8012118c00680170006061c264800b003b0b4400ac187027a01b2005c00908c6003400b8003030e132409e89af009e20f402180170006003400489af08c6061c264813d0caa211453f881d001605340ae891301d620da005c009002e000c32a818f02e6047c0058844801b005c00180550032003409a8000801b005400680750051003600e800d003100562078023002e225a006c00100860c1400b80030012061c231803505e200540064023802e000c0bc800902a604844d2818f08a604ac01184e7125d00a6207801700060484004889d05fa230449784e7018e29f40858022804b048400b8003001222740a989a4804701741fb400980021efc0048842801b0afc2e48ad9143a288c06183e107fe270420e835d0152008c026808d011e14b44898169047e2a4c303839d0f0d002600c8025003a01dc00b8003030e004c576803505de010c184800d0011009600e8019004a01dc41e402581f6005c00181790032005c001801d15da26bc1b38309005e0a9c1a689d7063e063c0a6891314ca035c1b9401d802e015400140199072005e00c80590f7e03ec00b8443079600e40148297063e0094231801d029a2bea00ec0290039009600b8039004a28d40164025802e0094019814f0ff500e601e871d13c2005c01c8187055d00f600b803913c2053c4444039802600cc4f0886a8067005c016c02908c6007614482fd08860a5c2768455003a0c4c16a401d82f229f40c78413003900964bc8016803b114416a8499092e14741dd85da80331efc00bc019000606440008019002600940018295005a220c01e84cd012a005c00e8029052e0c7c0198402804b0074009802d002e000c14a8033000200942608980804b00a4012855912ed00b600b801d022a0096078811713d1007603f801980f6005c001801d000200643f3802d004a0a541db82d1143a211c179829502021f94055861c805b009426183b714ce24340aa8052804b1544069401980020a5400c802509861f9c179830d06a601340a4847514d2278a00ec003108626643f340178006278441e4003802e21dc00b802d003a000c03881350026036c021830f007200fc01dc0f5006a0bc41958763124204fc089810d008e282c2a68af30142256c01d850301061d9c50c82cd03fd00fe0098a88807304d40098353022a24ec22e8a1f1376256a00ec02d002e000c00e807710fd00de01f8010805b005c03f4027807e21f200ec01b1101000e00b800310f5006606e82d10032287200bc7bf00f6005a00dc76313d20f2c0a689a4802f005c3f3801d0026006a00ec0010006005c3f38acf00260604303801d004e01940a68917006e00b4450403781ae2abc4158043006e0cac071821d027e024412d808714161534120401d8206004c01c8027003a019201ccaaf122d00b619582ed06b203a411789ac802f005c41c401985e60c241a9804d08b2129c303814900310096184804301aa0cdc5478a1c803719d448f40178006005c02f805b0232048455c891e802f000c41e8acf0c2e006c012891701ae0c24021803706561d8c09f8017057a23543034017806e0cac09f821d002e0af2012c80700360c24021803706561d8c56483e307b602cc043802300c6028a00dc61706120d4c3c9801b0612118200ec155012e223200dc9e5054d00661a98337073a02cc2aa8380802f1d8c0168a8c8007000c41a400b94fe2072004c019001600244c181c3002e13744fe40198612010c01c8606802f02e43d280228013272c1848043030a06fc0938008801b00d407080e5019d002e01b8459094e0af405c89d50045002615e80b90221000e004800302421f42001c07b10720024001800b0f56004c3e380511039002e02181811172040c07f80f900260c24049800b001a039c4e080ed057900363e080b10f8d002e04987b100ae01aa001c8390012005c3ec800b06ce00643d58aab103a0d4418482fd009200343de8003009500660058367008a1eac1b38aab0f7600343e3400b80320d9c410800b0f6a1f7c033400b86ce2084184801b00161ef41a8806080370d9c00e40198f921eec1b3882101ee006403487bb00c1006617e836705de281c1d9863700361f94303819506e1005e41c800900320c240218367006e039c0fa80931462270456c82bd057e03b41d98017024a04fc0e287e5033226241148513053e15fc159802512e61f8a00cc7c90086024c05f801900d31f043d587c500d2001c542401986ce1f1c0218093010a0c2450383e9019e0af4031801901fe0cf419380a280330bbc18487e50c0e05fc0ca80190312271453d4063940e0c2402180de80c30d9c3d9888d0f7a034422a815503e2) (ReplayFast.packedGroup 4 0xa003c000800300fa001c0098a2111010016002800f005625f40064005800a0c74006400780022b54001400580120012000c001107100163fe8001800e004c42180070002000c0028307123600c402082c1017a1842002c00f001a002c052815f000a20da006c00d1069002e0018001000e004c005883c801f2a0c001400b8bde002a003c001000626fc003400b85da296a004c0790005001e000800b00060b04018800f0012003400380108013002c00182c100620024007c993128100260038003001201e440d400980160034003800300f2002401b88148017003c00680070016004604e884e8017002c007c0030582010418282b7066e003a005c00300160c1448d83f1001a001c40d880f05fa29f2007c2ef0246136a006c07d0005001e0038463000601f4006800910a2000c03e8463004e0042006c00300fa001c4688007001a113400182c115b20fc403e80790082125c0b9811f0fd200844a6400d800601f400388508013000c1608ad9003e01042648429083a02bc48e4007800601e4003800905fa2af400688aa8013000c160800700f2002418e8844801b0224437400995b20fc40048a7d1025002656c83f114fa205c227838b001204da003c153000e0bf400688a305fa0294002885a801b)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15549 : (runProg 6 (evenMask 217) (s15549,get4 s15549 0) p15549).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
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
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h18 h21 h36 h38 h44 h48 h56 h71 h72 h74 h80 h82 h85 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6293 u16 16) u18 18) u80 80) u82 82)
  have u89 := (R (R (R (R Z6294 u16 16) u18 18) u80 80) u82 82)
  have u59 := (R (R (R (R Z6295 u16 16) u18 18) u80 80) u82 82)
  have u123 := (R (R (R (R Z6296 u16 16) u18 18) u80 80) u82 82)
  have u40 := (R (R (R (R (R Z7403 u16 16) u18 18) u80 80) u82 82) u104 104)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u168 := (R (R (R u40 (R (R (R Z2037 u8 8) u36 36) u38 38) 40) u48 48) u56 56)
  have u194 := (R u168 Z3689 168)
  have u196 := (R u168 Z3690 168)
  have u198 := (R u168 Z3691 168)
  have u201 := (R u168 Z3694 168)
  have u202 := (R u201 Z3756 201)
  have u180 := (R Z3799 u202 202)
  have u182 := (R Z3816 u202 202)
  have u183 := (R Z3824 u202 202)
  have u197 := (R u198 Z3854 198)
  have u193 := (R u194 Z3866 194)
  have u195 := (R u196 Z3868 196)
  have u132 := (R Z3353 u197 197)
  have u134 := (R Z3373 u195 195)
  have u141 := (R Z3441 u193 193)
  have u149 := (R Z3517 u193 193)
  have u152 := (R Z3550 u202 202)
  have u162 := (R Z3633 u195 195)
  have u163 := (R Z3642 u193 193)
  have u165 := (R Z3661 u193 193)
  have u174 := (R Z3743 u195 195)
  have u175 := (R Z3750 u193 193)
  have good : Claims4 f s15549 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z6953 u18 18) u82 82),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1500,Z2632,Z3830⟩,⟨⟨Z406,(R (R Z7510 u18 18) u82 82),Z406,Z406⟩,(R Z1655 u80 80),Z2797,(R Z4444 u48 48)⟩,⟨(R u71 Z764 71),(R u37 Z1970 37),(R u121 Z2980 121),Z5090⟩,⟨(R u71 Z1184 71),Z2376,Z3264,(R (R Z5689 u48 48) u56 56)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z7296 u16 16) u80 80),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1517,Z2676,Z4080⟩,⟨⟨(R u74 Z508 74),(R (R Z7554 u18 18) u82 82),(R u74 Z508 74),(R u74 Z508 74)⟩,Z1760,Z2839,Z4536⟩,⟨(R u91 Z973 91),(R u44 Z2128 44),(R u121 Z3136 121),(R Z5148 u36 36)⟩,⟨(R u72 Z1237 72),Z2420,Z3308,(R (R Z5849 u48 48) u56 56)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R (R Z7407 u16 16) u18 18) u80 80) u82 82),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1550,Z2695,Z4200⟩,⟨(R u44 Z574 44),Z1848,Z2896,Z4612⟩,⟨(R u21 Z1044 21),(R (R Z2221 u108 108) u123 123),Z3180,(R Z5356 u48 48)⟩,⟨(R u91 Z1381 91),(R u121 Z2523 121),Z3508,(R (R Z6782 u16 16) u80 80)⟩⟩,⟨⟨⟨Z247,(R (R Z7449 u16 16) u80 80),Z247,Z247⟩,(R u91 Z1591 91),(R Z2748 u85 85),Z4324⟩,⟨(R (R Z694 u10 10) u16 16),(R u101 Z1895 101),(R u57 Z2947 57),(R Z4696 u56 56)⟩,⟨Z1115,(R u101 Z2320 101),Z3209,(R Z5421 u36 36)⟩,⟨(R u91 Z1423 91),Z2581,Z3589,Z6878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z6957 u18 18) u82 82),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1504,(R Z2644 u123 123),Z3841⟩,⟨⟨(R u74 Z488 74),(R (R Z7516 u18 18) u82 82),(R u74 Z488 74),(R u74 Z488 74)⟩,(R u37 (R u1 Z1666 1) 37),Z2803,Z4472⟩,⟨(R Z773 u80 80),(R u101 (R u71 Z1997 71) 101),(R u44 Z3069 44),(R Z5098 u56 56)⟩,⟨Z1202,Z2380,Z3277,(R (R Z5772 u36 36) u48 48)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z7303 u16 16) u80 80),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1527,Z2680,Z4112⟩,⟨⟨Z512,Z7678,Z512,Z512⟩,Z1765,Z2850,Z4552⟩,⟨(R u91 Z982 91),Z2160,(R u121 Z3143 121),(R Z5173 u48 48)⟩,⟨(R u72 Z1244 72),Z2428,Z3312,(R Z5863 u56 56)⟩⟩,⟨⟨⟨Z141,(R (R Z7424 u16 16) u80 80),Z141,Z141⟩,(R u27 Z1560 27),Z2699,Z4244⟩,⟨Z628,(R (R Z1866 u104 104) u108 108),(R Z2908 u104 104),Z4640⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u149 149),(R u44 Z2233 44),Z3187,(R Z5376 u36 36)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2537,Z3539,(R (R Z6791 u16 16) u80 80)⟩⟩,⟨⟨⟨(R (R (R Z272 u5 5) u38 38) u134 134),(R (R Z7476 u16 16) u80 80),(R (R (R Z272 u5 5) u38 38) u134 134),(R (R (R Z272 u5 5) u38 38) u134 134)⟩,Z1606,Z2771,(R Z4356 u56 56)⟩,⟨(R u74 Z704 74),(R u101 Z1901 101),(R u57 Z2952 57),(R Z4712 u56 56)⟩,⟨(R (R Z1143 u82 82) u85 85),Z2339,(R Z3233 u59 59),Z5443⟩,⟨(R u91 Z1427 91),(R Z2590 u82 82),Z3615,(R (R Z6934 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z7003,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1508,Z2649,Z3861⟩,⟨⟨(R u74 Z497 74),(R (R Z7521 u18 18) u82 82),(R u74 Z497 74),(R u74 Z497 74)⟩,(R u101 (R u65 Z1703 65) 101),Z2821,Z4508⟩,⟨Z936,(R u57 Z2067 57),(R (R Z3101 u108 108) u123 123),Z5115⟩,⟨(R (R (R Z1225 u8 8) u56 56) u152 152),(R (R Z2403 u48 48) u175 175),Z3299,(R (R Z5779 u36 36) u56 56)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7386,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1537,Z2686,(R Z4152 u36 36)⟩,⟨(R u91 Z541 91),Z1801,Z2856,(R Z4568 u36 36)⟩,⟨(R Z1013 u18 18),(R Z2164 u108 108),Z3155,(R Z5183 u56 56)⟩,⟨Z1249,Z2464,Z3339,Z6726⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u36 36) u132 132),(R (R Z7432 u16 16) u80 80),(R (R (R Z167 u8 8) u36 36) u132 132),(R (R (R Z167 u8 8) u36 36) u132 132)⟩,(R u27 Z1570 27),(R u37 Z2712 37),(R Z4287 u48 48)⟩,⟨(R Z666 u69 69),(R (R Z1870 u104 104) u108 108),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R Z4656 u48 48)⟩,⟨(R u21 Z1098 21),(R u37 Z2285 37),Z3198,(R Z5383 u48 48)⟩,⟨(R u27 Z1397 27),Z2558,Z3568,(R (R Z6797 u18 18) u82 82)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z7483 u16 16) u80 80),(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1631 u16 16),(R (R (R Z2779 u38 38) u56 56) u182 182),(R Z4384 u36 36)⟩,⟨(R u74 Z715 74),(R u101 Z1938 101),(R u57 Z2956 57),Z4728⟩,⟨(R Z1147 u82 82),(R (R (R Z2353 u38 38) u48 48) u174 174),Z3245,(R Z5492 u48 48)⟩,⟨(R u21 Z1455 21),Z2594,Z3763,(R (R Z6941 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z7031,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1512,(R (R (R Z2670 u36 36) u56 56) u180 180),Z3879⟩,⟨⟨(R u74 Z501 74),(R (R Z7533 u18 18) u82 82),(R u74 Z501 74),(R u74 Z501 74)⟩,(R (R (R Z1735 u36 36) u38 38) u162 162),(R (R Z2830 u56 56) u183 183),Z4524⟩,⟨(R u91 Z964 91),(R u121 Z2106 121),(R u57 Z3106 57),(R Z5134 u56 56)⟩,⟨(R u72 Z1233 72),Z2409,Z3304,(R (R Z5839 u48 48) u56 56)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R (R Z7401 u16 16) u18 18) u80 80) u82 82),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1542,Z2691,Z4180⟩,⟨(R u91 Z554 91),Z1814,Z2887,(R Z4584 u36 36)⟩,⟨(R Z1036 u82 82),Z2214,Z3173,Z5190⟩,⟨(R (R Z1355 u82 82) u89 89),(R (R (R Z2487 u80 80) u104 104) u108 108),Z3456,Z6773⟩⟩,⟨⟨⟨(R u72 Z185 72),(R (R Z7441 u16 16) u80 80),(R u72 Z185 72),(R u72 Z185 72)⟩,(R u91 Z1584 91),(R u101 Z2732 101),Z4304⟩,⟨Z679,(R u101 Z1890 101),(R u121 Z2939 121),(R Z4668 u48 48)⟩,⟨(R u21 Z1105 21),(R u101 Z2311 101),Z3203,(R Z5404 u56 56)⟩,⟨(R u27 Z1401 27),Z2570,Z3575,(R (R Z6804 u18 18) u82 82)⟩⟩,⟨⟨⟨(R u72 (R u71 Z380 71) 72),(R (R Z7503 u18 18) u82 82),(R u72 (R u71 Z380 71) 72),(R u72 (R u71 Z380 71) 72)⟩,Z1647,Z2790,Z4416⟩,⟨Z724,(R u40 (R u37 Z1959 37) 40),(R u121 Z2976 121),Z4988⟩,⟨(R u21 Z1152 21),Z2366,(R Z3259 u123 123),Z5596⟩,⟨(R (R Z1495 u85 85) u89 89),Z2621,Z3784,(R (R Z6947 u18 18) u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z6954 u18 18) u82 82),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1501,Z2639,Z3833⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z7511 u18 18) u82 82),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,(R Z1656 u80 80),Z2800,(R Z4456 u56 56)⟩,⟨(R u71 Z765 71),(R u37 Z1972 37),(R u121 Z2981 121),Z5091⟩,⟨(R u71 Z1194 71),Z2377,Z3265,(R (R Z5734 u48 48) u56 56)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z7297 u16 16) u80 80),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1518,Z2677,(R Z4084 u36 36)⟩,⟨⟨(R u74 Z509 74),(R (R Z7555 u18 18) u82 82),(R u74 Z509 74),(R u74 Z509 74)⟩,Z1761,Z2840,(R Z4540 u56 56)⟩,⟨(R u91 Z977 91),Z2148,(R u121 Z3137 121),(R (R Z5150 u36 36) u48 48)⟩,⟨(R u72 Z1241 72),Z2421,Z3309,(R Z5851 u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R Z7408 u16 16) u18 18) u80 80) u82 82),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u27 Z1554 27),Z2696,Z4208⟩,⟨(R u74 Z605 74),Z1854,Z2898,Z4616⟩,⟨(R u21 Z1051 21),(R Z2222 u123 123),Z3181,(R Z5359 u56 56)⟩,⟨(R u91 Z1387 91),(R u121 Z2525 121),Z3509,(R (R Z6783 u16 16) u80 80)⟩⟩,⟨⟨⟨(R (R (R (R Z269 u5 5) u8 8) u38 38) u134 134),(R (R Z7452 u16 16) u80 80),(R (R (R (R Z269 u5 5) u8 8) u38 38) u134 134),(R (R (R (R Z269 u5 5) u8 8) u38 38) u134 134)⟩,(R u91 Z1592 91),Z2753,(R Z4332 u36 36)⟩,⟨(R (R Z697 u10 10) u16 16),(R u101 Z1896 101),(R u57 Z2948 57),Z4700⟩,⟨Z1136,(R u101 Z2322 101),Z3210,(R Z5427 u56 56)⟩,⟨(R u91 Z1424 91),Z2584,Z3593,Z6880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6972,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1505,(R Z2645 u123 123),Z3858⟩,⟨⟨(R u74 Z489 74),(R (R Z7517 u18 18) u82 82),(R u74 Z489 74),(R u74 Z489 74)⟩,(R u37 (R u1 Z1672 1) 37),Z2804,(R Z4476 u36 36)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1998 101),(R Z3074 u59 59),Z5099⟩,⟨Z1206,Z2381,Z3292,(R Z5774 u36 36)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z7304 u16 16) u80 80),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1529,Z2681,Z4116⟩,⟨⟨(R u27 Z518 27),Z7835,(R u27 Z518 27),(R u27 Z518 27)⟩,(R (R Z1787 u36 36) u163 163),Z2853,(R Z4556 u36 36)⟩,⟨Z995,(R u74 Z2161 74),(R u121 Z3144 121),(R (R Z5174 u48 48) u56 56)⟩,⟨Z1245,Z2429,Z3314,(R (R Z6716 u16 16) u80 80)⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u36 36) u132 132),(R (R Z7428 u16 16) u80 80),(R (R (R Z163 u8 8) u36 36) u132 132),(R (R (R Z163 u8 8) u36 36) u132 132)⟩,(R u27 Z1564 27),Z2700,Z4252⟩,⟨(R (R Z640 u5 5) u141 141),(R Z1867 u104 104),(R Z2909 u104 104),Z4644⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u149 149),(R u44 Z2239 44),Z3192,(R Z5377 u36 36)⟩,⟨Z1394,Z2541,Z3563,(R (R Z6794 u18 18) u82 82)⟩⟩,⟨⟨⟨(R u72 Z285 72),(R (R Z7477 u16 16) u80 80),(R u72 Z285 72),(R u72 Z285 72)⟩,Z1621,(R (R (R Z2776 u38 38) u56 56) u182 182),Z4360⟩,⟨Z705,(R u101 (R Z1904 u69 69) 101),(R u57 Z2953 57),(R Z4716 u56 56)⟩,⟨(R (R Z1144 u82 82) u85 85),Z2348,(R Z3234 u59 59),(R (R Z5469 u36 36) u56 56)⟩,⟨(R u91 Z1429 91),(R Z2591 u82 82),Z3616,(R (R Z6935 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z7025,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1509,Z2651,Z3864⟩,⟨⟨(R u74 Z498 74),(R (R Z7522 u18 18) u82 82),(R u74 Z498 74),(R u74 Z498 74)⟩,(R u101 (R u65 Z1704 65) 101),Z2824,Z4512⟩,⟨(R u27 Z941 27),(R u57 Z2070 57),(R (R Z3102 u108 108) u123 123),Z5116⟩,⟨(R (R (R Z1227 u8 8) u56 56) u152 152),(R (R Z2404 u48 48) u175 175),Z3300,(R Z5780 u36 36)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z7392,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z1538,Z2687,Z4156⟩,⟨(R u91 Z544 91),Z1811,Z2857,(R Z4572 u36 36)⟩,⟨Z1021,Z2170,Z3158,(R Z5187 u56 56)⟩,⟨(R (R Z1330 u10 10) u25 25),(R (R (R Z2483 u80 80) u104 104) u108 108),Z3341,Z6728⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R Z7434 u16 16) u80 80),(R u72 Z172 72),(R u72 Z172 72)⟩,(R u27 Z1571 27),(R u37 Z2714 37),(R Z4288 u48 48)⟩,⟨(R Z669 u69 69),(R u37 Z1885 37),(R u121 Z2931 121),(R (R Z4659 u48 48) u56 56)⟩,⟨(R u21 Z1099 21),(R u101 Z2304 101),Z3200,(R (R Z5399 u48 48) u56 56)⟩,⟨(R u27 Z1398 27),(R Z2563 u18 18),Z3570,(R (R Z6800 u18 18) u82 82)⟩⟩,⟨⟨⟨(R u72 (R u71 Z334 71) 72),(R (R Z7484 u16 16) u80 80),(R u72 (R u71 Z334 71) 72),(R u72 (R u71 Z334 71) 72)⟩,Z1634,Z2781,(R Z4395 u48 48)⟩,⟨(R u74 Z716 74),(R u101 Z1939 101),(R u121 Z2973 121),Z4732⟩,⟨Z1148,(R (R Z2354 u38 38) u174 174),Z3246,Z5529⟩,⟨(R Z1470 u25 25),Z2600,Z3775,(R (R Z6942 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z7034,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1513,(R (R (R Z2673 u36 36) u56 56) u180 180),Z3880⟩,⟨⟨(R u74 Z504 74),(R (R Z7536 u18 18) u82 82),(R u74 Z504 74),(R u74 Z504 74)⟩,(R (R Z1737 u38 38) u162 162),(R (R Z2831 u56 56) u183 183),(R Z4527 u48 48)⟩,⟨(R u91 Z967 91),(R u121 Z2109 121),(R u57 Z3112 57),Z5135⟩,⟨Z1234,Z2414,Z3305,(R Z5841 u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R (R Z7402 u16 16) u18 18) u80 80) u82 82),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1544,Z2692,Z4184⟩,⟨(R u91 Z557 91),Z1815,Z2889,(R Z4588 u36 36)⟩,⟨(R Z1037 u82 82),(R (R Z2217 u108 108) u123 123),Z3174,(R Z5323 u56 56)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R u57 Z2490 57),Z3460,Z6774⟩⟩,⟨⟨⟨(R u72 Z186 72),(R (R Z7442 u16 16) u80 80),(R u72 Z186 72),(R u72 Z186 72)⟩,(R u91 Z1585 91),(R u101 Z2734 101),Z4308⟩,⟨Z680,(R u101 Z1891 101),(R u121 Z2940 121),(R Z4672 u48 48)⟩,⟨Z1109,(R u101 Z2313 101),Z3204,(R Z5408 u56 56)⟩,⟨(R u27 Z1403 27),Z2573,Z3577,(R (R Z6805 u18 18) u82 82)⟩⟩,⟨⟨⟨(R u72 (R u71 Z382 71) 72),(R (R Z7506 u18 18) u82 82),(R u72 (R u71 Z382 71) 72),(R u72 (R u71 Z382 71) 72)⟩,Z1650,Z2792,Z4424⟩,⟨(R Z747 u16 16),(R u40 (R u37 Z1960 37) 40),(R u121 Z2977 121),(R Z5081 u48 48)⟩,⟨(R Z1173 u7 7),Z2367,(R Z3260 u123 123),(R (R Z5634 u48 48) u56 56)⟩,⟨(R Z1496 u89 89),Z2623,Z3786,(R (R Z6948 u18 18) u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z6955 u18 18) u82 82),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1502,(R Z2641 u123 123),Z3835⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z7512 u18 18) u82 82),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,(R Z1657 u80 80),Z2801,Z4460⟩,⟨(R u71 Z768 71),(R u101 Z1995 101),(R u121 Z2982 121),(R Z5092 u36 36)⟩,⟨(R Z1196 u85 85),Z2378,Z3268,(R (R Z5754 u36 36) u48 48)⟩⟩,⟨⟨⟨Z35,(R (R Z7301 u16 16) u80 80),Z35,Z35⟩,Z1519,Z2678,(R Z4096 u48 48)⟩,⟨⟨(R u74 Z510 74),(R (R Z7561 u18 18) u82 82),(R u74 Z510 74),(R u74 Z510 74)⟩,Z1762,Z2841,Z4544⟩,⟨(R u91 Z979 91),(R u74 Z2150 74),(R u121 Z3138 121),(R Z5154 u36 36)⟩,⟨Z1242,Z2424,Z3310,(R Z5853 u56 56)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R (R Z7409 u16 16) u18 18) u80 80) u82 82),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u27 Z1558 27),Z2697,Z4212⟩,⟨(R (R Z616 u80 80) u108 108),Z1860,Z2903,(R Z4624 u48 48)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u149 149),(R u44 Z2226 44),Z3183,(R Z5366 u48 48)⟩,⟨(R u91 Z1388 91),(R u121 Z2529 121),Z3512,(R (R Z6788 u16 16) u80 80)⟩⟩,⟨⟨⟨(R (R (R (R Z270 u5 5) u8 8) u38 38) u134 134),(R (R Z7474 u16 16) u80 80),(R (R (R (R Z270 u5 5) u8 8) u38 38) u134 134),(R (R (R (R Z270 u5 5) u8 8) u38 38) u134 134)⟩,(R u91 Z1597 91),Z2758,(R Z4344 u48 48)⟩,⟨(R u74 Z702 74),(R u101 Z1898 101),(R u57 Z2950 57),Z4704⟩,⟨Z1137,Z2325,Z3211,Z5431⟩,⟨(R u91 Z1425 91),Z2588,Z3595,(R (R Z6917 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6973,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1506,(R Z2646 u123 123),Z3859⟩,⟨⟨(R u74 Z492 74),(R (R Z7519 u18 18) u82 82),(R u74 Z492 74),(R u74 Z492 74)⟩,(R u101 (R u65 Z1692 65) 101),Z2805,Z4492⟩,⟨(R u65 Z872 65),(R u101 (R u71 Z1999 71) 101),(R (R Z3099 u108 108) u123 123),Z5100⟩,⟨Z1212,Z2382,Z3297,(R (R Z5775 u36 36) u56 56)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z7305 u16 16) u80 80),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1532,Z2684,Z4120⟩,⟨⟨(R u27 Z522 27),Z7850,(R u27 Z522 27),(R u27 Z522 27)⟩,(R (R Z1788 u36 36) u163 163),Z2854,(R Z4560 u36 36)⟩,⟨Z1008,(R u74 Z2162 74),(R u121 Z3149 121),(R Z5177 u48 48)⟩,⟨(R u72 Z1246 72),Z2432,Z3315,(R (R Z6717 u18 18) u82 82)⟩⟩,⟨⟨⟨(R (R (R Z164 u8 8) u36 36) u132 132),(R (R Z7429 u16 16) u80 80),(R (R (R Z164 u8 8) u36 36) u132 132),(R (R (R Z164 u8 8) u36 36) u132 132)⟩,(R u27 Z1565 27),(R u37 Z2703 37),Z4272⟩,⟨(R (R Z643 u5 5) u141 141),(R Z1868 u108 108),(R Z2910 u104 104),Z4648⟩,⟨Z1095,Z2276,Z3194,(R (R Z5378 u36 36) u56 56)⟩,⟨(R u27 Z1395 27),Z2547,Z3564,(R (R Z6795 u18 18) u82 82)⟩⟩,⟨⟨⟨(R u72 Z287 72),(R (R Z7479 u16 16) u80 80),(R u72 Z287 72),(R u72 Z287 72)⟩,Z1628,(R (R (R Z2777 u38 38) u56 56) u182 182),Z4364⟩,⟨Z707,(R u101 Z1936 101),(R u57 Z2954 57),(R Z4720 u56 56)⟩,⟨(R Z1145 u85 85),(R (R (R Z2350 u38 38) u48 48) u174 174),(R Z3237 u59 59),(R Z5474 u48 48)⟩,⟨(R u91 Z1430 91),(R Z2592 u82 82),Z3619,(R (R Z6936 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z7028,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1510,Z2656,Z3874⟩,⟨⟨(R u74 Z499 74),(R (R Z7528 u18 18) u82 82),(R u74 Z499 74),(R u74 Z499 74)⟩,Z1712,(R (R Z2827 u56 56) u183 183),(R Z4516 u36 36)⟩,⟨(R u27 Z945 27),(R u121 Z2093 121),(R (R Z3103 u108 108) u123 123),Z5125⟩,⟨(R u72 Z1230 72),(R (R Z2406 u48 48) u175 175),Z3302,(R (R Z5783 u36 36) u56 56)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z7399 u16 16) u18 18) u80 80) u82 82),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1539,Z2688,Z4160⟩,⟨(R u91 Z546 91),Z1812,Z2858,(R (R Z4576 u36 36) u56 56)⟩,⟨Z1032,(R u44 Z2175 44),Z3160,(R Z5188 u56 56)⟩,⟨(R (R (R Z1331 u10 10) u18 18) u25 25),(R (R Z2485 u80 80) u104 104),Z3451,Z6729⟩⟩,⟨⟨⟨Z176,(R (R Z7438 u16 16) u80 80),Z176,Z176⟩,(R u27 Z1572 27),(R u37 (R u21 Z2716 21) 37),(R Z4299 u56 56)⟩,⟨(R Z670 u69 69),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u165 165),(R u121 Z2932 121),(R (R Z4660 u48 48) u56 56)⟩,⟨(R u21 Z1103 21),(R u101 Z2307 101),Z3201,(R Z5401 u48 48)⟩,⟨(R u27 Z1399 27),(R Z2565 u18 18),Z3572,(R (R Z6801 u18 18) u82 82)⟩⟩,⟨⟨⟨(R u72 (R u71 Z335 71) 72),(R (R Z7501 u18 18) u82 82),(R u72 (R u71 Z335 71) 72),(R u72 (R u71 Z335 71) 72)⟩,Z1636,Z2784,(R Z4396 u48 48)⟩,⟨Z717,(R u101 Z1940 101),(R u121 Z2974 121),(R Z4911 u36 36)⟩,⟨(R u21 Z1149 21),Z2356,Z3251,(R Z5538 u56 56)⟩,⟨Z1483,(R Z2616 u59 59),Z3776,(R (R Z6943 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z7293 u16 16) u18 18) u80 80) u82 82),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1514,Z2674,Z3881⟩,⟨⟨(R u74 Z506 74),(R (R Z7537 u18 18) u82 82),(R u74 Z506 74),(R u74 Z506 74)⟩,Z1749,Z2834,(R Z4528 u48 48)⟩,⟨(R u91 Z970 91),Z2112,(R u57 Z3117 57),Z5136⟩,⟨(R u72 Z1235 72),Z2415,Z3306,(R (R Z5847 u48 48) u56 56)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R (R Z7405 u16 16) u18 18) u80 80) u82 82),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1548,Z2693,Z4188⟩,⟨(R u91 Z558 91),Z1817,Z2890,(R Z4596 u48 48)⟩,⟨(R Z1038 u82 82),(R (R Z2219 u108 108) u123 123),Z3178,(R Z5348 u56 56)⟩,⟨(R u91 Z1379 91),(R u121 Z2516 121),Z3463,Z6776⟩⟩,⟨⟨⟨Z187,(R (R Z7447 u16 16) u80 80),Z187,Z187⟩,(R u91 Z1586 91),(R u101 Z2738 101),Z4312⟩,⟨Z681,(R u101 Z1892 101),(R u121 Z2942 121),(R Z4680 u56 56)⟩,⟨Z1110,(R u101 Z2316 101),Z3207,(R Z5412 u56 56)⟩,⟨(R u27 Z1404 27),Z2578,Z3578,Z6833⟩⟩,⟨⟨⟨(R u72 (R u71 Z385 71) 72),(R (R Z7507 u18 18) u82 82),(R u72 (R u71 Z385 71) 72),(R u72 (R u71 Z385 71) 72)⟩,(R Z1653 u80 80),Z2794,Z4428⟩,⟨(R (R Z749 u7 7) u16 16),(R u40 (R u37 Z1961 37) 40),(R u121 Z2978 121),(R Z5084 u56 56)⟩,⟨(R u71 Z1180 71),Z2368,(R Z3262 u123 123),(R Z5659 u56 56)⟩,⟨(R (R Z1498 u85 85) u89 89),Z2626,Z3789,(R (R Z6949 u18 18) u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z6956 u18 18) u82 82),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1503,(R Z2642 u123 123),Z3839⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z7513 u18 18) u82 82),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,(R Z1658 u80 80),Z2802,Z4464⟩,⟨(R u71 Z770 71),(R u101 Z1996 101),Z3052,(R Z5095 u48 48)⟩,⟨Z1201,Z2379,Z3271,(R (R (R Z5770 u36 36) u48 48) u56 56)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z7302 u16 16) u80 80),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1520,Z2679,(R Z4108 u56 56)⟩,⟨⟨(R u74 Z511 74),(R (R Z7564 u18 18) u82 82),(R u74 Z511 74),(R u74 Z511 74)⟩,Z1763,Z2845,Z4548⟩,⟨(R u91 Z980 91),(R u74 Z2152 74),(R u121 Z3142 121),(R Z5172 u48 48)⟩,⟨(R u72 Z1243 72),Z2427,Z3311,(R Z5857 u56 56)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R (R Z7410 u16 16) u18 18) u80 80) u82 82),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u27 Z1559 27),Z2698,(R Z4216 u36 36)⟩,⟨Z621,(R (R Z1865 u104 104) u108 108),(R Z2906 u104 104),(R Z4636 u56 56)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u149 149),(R u44 Z2227 44),Z3186,(R Z5369 u56 56)⟩,⟨(R u91 Z1390 91),(R u121 Z2532 121),Z3515,(R (R Z6790 u16 16) u80 80)⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u38 38) u134 134),(R (R Z7475 u16 16) u80 80),(R (R (R (R Z271 u5 5) u8 8) u38 38) u134 134),(R (R (R (R Z271 u5 5) u8 8) u38 38) u134 134)⟩,(R u91 Z1598 91),Z2762,Z4348⟩,⟨(R u74 Z703 74),(R u101 Z1899 101),(R u57 Z2951 57),Z4708⟩,⟨Z1141,Z2329,Z3219,Z5432⟩,⟨(R u91 Z1426 91),(R Z2589 u82 82),Z3614,(R (R (R (R Z6932 u16 16) u18 18) u80 80) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6979,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1507,Z2647,Z3860⟩,⟨⟨(R u74 Z495 74),(R (R Z7520 u18 18) u82 82),(R u74 Z495 74),(R u74 Z495 74)⟩,(R u101 (R u65 Z1698 65) 101),Z2806,Z4504⟩,⟨(R (R (R Z878 u82 82) u85 85) u89 89),(R u101 (R u71 Z2000 71) 101),(R Z3100 u123 123),(R Z5108 u48 48)⟩,⟨(R (R (R Z1224 u8 8) u56 56) u152 152),Z2401,Z3298,(R Z5776 u36 36)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z7306 u16 16) u80 80),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1533,Z2685,Z4148⟩,⟨(R u27 Z531 27),Z1799,Z2855,(R (R Z4564 u36 36) u48 48)⟩,⟨(R Z1011 u18 18),(R u74 Z2163 74),(R u121 Z3150 121),(R Z5179 u56 56)⟩,⟨(R u72 Z1247 72),Z2434,Z3316,Z6725⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u36 36) u132 132),(R (R Z7431 u16 16) u80 80),(R (R (R Z166 u8 8) u36 36) u132 132),(R (R (R Z166 u8 8) u36 36) u132 132)⟩,(R u27 Z1566 27),(R u37 (R u21 Z2710 21) 37),(R Z4276 u36 36)⟩,⟨(R Z665 u69 69),(R (R Z1869 u104 104) u108 108),(R Z2911 u104 104),(R Z4652 u48 48)⟩,⟨(R u21 Z1097 21),(R u37 Z2278 37),Z3195,(R Z5379 u36 36)⟩,⟨(R u27 Z1396 27),Z2553,Z3566,(R (R Z6796 u18 18) u82 82)⟩⟩,⟨⟨⟨(R u72 Z289 72),(R (R Z7481 u16 16) u80 80),(R u72 Z289 72),(R u72 Z289 72)⟩,(R Z1629 u16 16),(R (R Z2778 u38 38) u182 182),Z4380⟩,⟨(R u74 Z714 74),(R u101 Z1937 101),(R u57 Z2955 57),Z4724⟩,⟨(R (R Z1146 u82 82) u85 85),(R (R (R Z2351 u38 38) u48 48) u174 174),Z3240,(R (R Z5490 u48 48) u56 56)⟩,⟨Z1447,(R Z2593 u82 82),Z3620,(R (R Z6940 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7029,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1511,Z2662,Z3875⟩,⟨⟨(R u74 Z500 74),(R (R Z7529 u18 18) u82 82),(R u74 Z500 74),(R u74 Z500 74)⟩,(R (R (R Z1734 u36 36) u38 38) u162 162),(R (R Z2829 u56 56) u183 183),Z4520⟩,⟨(R u27 Z954 27),(R u121 Z2102 121),Z3105,Z5127⟩,⟨Z1231,(R (R Z2407 u48 48) u175 175),Z3303,(R Z5796 u48 48)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R (R (R Z7400 u16 16) u18 18) u80 80) u82 82),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1540,Z2690,(R Z4163 u48 48)⟩,⟨(R u91 Z548 91),Z1813,Z2886,(R Z4580 u36 36)⟩,⟨Z1035,Z2207,Z3172,(R Z5189 u56 56)⟩,⟨(R u74 Z1352 74),(R (R (R Z2486 u80 80) u104 104) u108 108),Z3452,(R (R Z6765 u18 18) u82 82)⟩⟩,⟨⟨⟨(R u72 Z184 72),(R (R Z7440 u16 16) u80 80),(R u72 Z184 72),(R u72 Z184 72)⟩,(R u91 Z1580 91),(R u101 Z2729 101),(R Z4300 u56 56)⟩,⟨Z671,(R u101 Z1889 101),(R u121 Z2933 121),(R Z4664 u48 48)⟩,⟨(R u21 Z1104 21),(R u101 Z2310 101),Z3202,(R Z5402 u48 48)⟩,⟨(R u27 Z1400 27),Z2568,Z3574,(R (R Z6803 u18 18) u82 82)⟩⟩,⟨⟨⟨(R u71 (R Z352 u69 69) 71),(R (R Z7502 u18 18) u82 82),(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,Z1641,Z2788,Z4412⟩,⟨(R Z721 u80 80),(R u101 Z1941 101),(R u121 Z2975 121),(R Z4948 u56 56)⟩,⟨(R u21 Z1150 21),Z2361,(R Z3258 u123 123),Z5587⟩,⟨(R (R Z1494 u85 85) u89 89),(R Z2618 u59 59),Z3780,(R (R Z6944 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z7295 u16 16) u80 80),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1516,Z2675,Z3882⟩,⟨⟨(R u74 Z507 74),(R (R Z7538 u18 18) u82 82),(R u74 Z507 74),(R u74 Z507 74)⟩,Z1752,Z2837,Z4532⟩,⟨(R u91 Z971 91),Z2117,(R u121 Z3132 121),(R Z5144 u56 56)⟩,⟨Z1236,Z2418,Z3307,(R (R Z5848 u48 48) u56 56)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R (R Z7406 u16 16) u18 18) u80 80) u82 82),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1549,Z2694,Z4196⟩,⟨Z565,Z1847,Z2892,(R Z4608 u56 56)⟩,⟨(R Z1041 u82 82),(R (R Z2220 u108 108) u123 123),Z3179,Z5352⟩,⟨(R u91 Z1380 91),(R u121 Z2519 121),Z3465,(R (R (R (R Z6779 u16 16) u18 18) u80 80) u82 82)⟩⟩,⟨⟨⟨Z191,(R (R Z7448 u16 16) u80 80),Z191,Z191⟩,(R u91 Z1590 91),(R u101 Z2740 101),Z4320⟩,⟨Z691,(R u101 Z1894 101),(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4688⟩,⟨Z1111,(R u101 Z2317 101),Z3208,(R Z5413 u56 56)⟩,⟨(R u91 Z1421 91),Z2579,Z3579,Z6837⟩⟩,⟨⟨⟨(R (R (R u72 Z405 72) u80 80) u104 104),(R (R Z7509 u18 18) u82 82),(R (R (R u72 Z405 72) u80 80) u104 104),(R (R (R u72 Z405 72) u80 80) u104 104)⟩,Z1654,Z2795,(R Z4432 u36 36)⟩,⟨(R u71 Z761 71),(R u37 Z1969 37),(R u121 Z2979 121),Z5089⟩,⟨(R u71 Z1182 71),Z2371,(R Z3263 u123 123),Z5661⟩,⟨(R (R Z1499 u85 85) u89 89),Z2630,Z3792,(R (R Z6950 u18 18) u82 82)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15549 ok15549)
