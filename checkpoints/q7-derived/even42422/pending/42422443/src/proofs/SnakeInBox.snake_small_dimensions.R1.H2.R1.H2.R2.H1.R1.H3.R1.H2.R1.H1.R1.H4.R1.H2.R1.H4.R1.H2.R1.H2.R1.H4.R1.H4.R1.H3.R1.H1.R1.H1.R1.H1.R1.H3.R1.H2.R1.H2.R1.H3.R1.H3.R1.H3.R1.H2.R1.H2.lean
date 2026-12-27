import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s32091 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117659019165736) (lf 57349) (lf 57349)) (node (lf 11879702695) (lf 9371900858127027437632) (lf 11879702695) (lf 11879702695)) (node (lf 1794259) (lf 6936768482219049484300) (lf 1794259) (lf 1794259)) (lf 70926889558125)) (node (node (lf 11544002701) (lf 109962438311976) (lf 11544002701) (lf 11544002701)) (node (lf 2023575) (lf 990890333439754248) (lf 2023575) (lf 2023575)) (node (lf 7852630117) (lf 8117360116132747804708) (lf 7852630117) (lf 7852630117)) (lf 141304358969585)) (node (node (lf 499741) (lf 864785696924631068) (lf 499741) (lf 499741)) (node (lf 12953575611) (lf 1071955128611618852) (lf 12953575611) (lf 12953575611)) (node (lf 139104396091621) (lf 8781641079862801956934) (lf 139104396091621) (lf 139104396091621)) (lf 3326251)) (node (node (lf 1368103) (lf 1080973873006903336) (lf 1368103) (lf 1368103)) (node (lf 876611) (lf 8117197971152999383048) (lf 876611) (lf 876611)) (lf 1153054011597390000) (lf 3178861))) (node (node (node (lf 89070240841860) (lf 16644407416) (lf 89070240841860) (lf 89070240841860)) (node (lf 106114751783085) (lf 1117018065336205412) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709890928797) (lf 8781541968785162420236) (lf 123709890928797) (lf 123709890928797)) (lf 141304224653533)) (node (node (lf 1243022086335774724) (lf 136350985814136) (lf 1243022086335774724) (lf 1243022086335774724)) (node (lf 16711622809) (lf 1112492471449255948) (lf 16711622809) (lf 16711622809)) (node (lf 61029808136231) (lf 8707800041680603316260) (lf 61029808136231) (lf 61029808136231)) (lf 3227907)) (node (node (lf 990895282651873420) (lf 8264979100320919928860) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362543153) (lf 1112519961656279088) (lf 4362543153) (lf 4362543153)) (lf 140203907735787) (lf 3359035)) (node (node (lf 3825541157) (lf 9371972902526925963304) (lf 3825541157) (lf 3825541157)) (node (lf 132506252353737) (lf 7674584199774221926408) (lf 132506252353737) (lf 132506252353737)) (lf 1728691) (lf 3424627))) (node (node (node (lf 2617319431) (lf 123158187999296) (lf 2617319431) (lf 2617319431)) (node (lf 417827) (lf 8855473108646722584676) (lf 417827) (lf 417827)) (node (lf 123159933796510) (lf 8117306067439661121562) (lf 123159933796510) (lf 123159933796510)) (lf 14093889002893577470014)) (node (node (lf 12349284502) (lf 125357748584548) (lf 12349284502) (lf 12349284502)) (node (lf 68723839311931) (lf 1112518859728715788) (lf 68723839311931) (lf 68723839311931)) (node (lf 7584129065) (lf 8781541988576371720240) (lf 7584129065) (lf 7584129065)) (lf 3293453)) (node (node (lf 158336117375004) (lf 9150620974244193681436) (lf 158336117375004) (lf 158336117375004)) (node (lf 680003) (lf 936857579513495603) (lf 680003) (lf 680003)) (lf 62129856946225) (lf 3162443)) (node (node (lf 828759099802173576) (lf 1026926279700283456) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 6241820755) (lf 8781496930589865377800) (lf 6241820755) (lf 6241820755)) (lf 2023543) (lf 10470227996))) (node (node (node (lf 145138219294726) (lf 136354743648356) (lf 145138219294726) (lf 145138219294726)) (node (lf 1098979476296319140) (lf 1112473779482869768) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 17248821469) (lf 7674737332057157451802) (lf 17248821469) (lf 17248821469)) (lf 70927023808609)) (node (node (lf 981871590655615122) (lf 1035953268822163556) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 139101174472877) (lf 1071955127940530202) (lf 139101174472877) (lf 139101174472877)) (node (lf 16846266603) (lf 9445624781828193304636) (lf 16846266603) (lf 16846266603)) (lf 3211553)) (node (node (lf 10773348927599102173188) (lf 6862999535715749363752) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 127008023060679) (lf 1071971068510322768) (lf 127008023060679) (lf 127008023060679)) (lf 111225898279995991998988336) (lf 3342681)) (node (node (lf 130304812884133) (lf 1117024660526923888) (lf 130304812884133) (lf 130304812884133)) (node (lf 8120967253) (lf 9445804897225986129928) (lf 8120967253) (lf 8120967253)) (lf 8389615723) (lf 16912679036)))) (node (node (node (node (lf 286727) (lf 131952670539816) (lf 286727) (lf 286727)) (node (lf 16040583343) (lf 9150593972437638709312) (lf 16040583343) (lf 16040583343)) (node (lf 16846119067) (lf 8707655913298387664908) (lf 16846119067) (lf 16846119067)) (lf 68727329366109)) (node (node (lf 1425542) (lf 1026913084218572840) (lf 1425542) (lf 1425542)) (node (lf 3825639465) (lf 1071955126732570632) (lf 3825639465) (lf 3825639465)) (node (lf 15906676963) (lf 7305757420083579682852) (lf 15906676963) (lf 15906676963)) (lf 141304224686273)) (node (node (lf 6241624093) (lf 1116987276057837596) (lf 6241624093) (lf 6241624093)) (node (lf 12819325103) (lf 1112492473865175088) (lf 12819325103) (lf 12819325103)) (node (lf 1135039063399416036) (lf 9445804931310846591046) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3211569)) (node (node (lf 11745435815) (lf 8265096200508301541416) (lf 11745435815) (lf 11745435815)) (node (lf 1917146) (lf 6051225685288554807304) (lf 1917146) (lf 1917146)) (lf 2056437) (lf 3309933))) (node (node (node (lf 2483101701) (lf 102266661453876) (lf 2483101701) (lf 2483101701)) (node (lf 106114751766697) (lf 1117024662405972080) (lf 106114751766697) (lf 106114751766697)) (node (lf 1008927827197329564) (lf 8781587004781436207116) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 139104664527037)) (node (node (lf 10182981059645553131524) (lf 864790094702706740) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 8254890043) (lf 1112497969007476748) (lf 8254890043) (lf 8254890043)) (node (lf 1108016365720846534) (lf 8781641061171104284708) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3547567)) (node (node (lf 2080595991) (lf 7896071240443822080028) (lf 2080595991) (lf 2080595991)) (node (lf 141300197744829) (lf 1112497972228702268) (lf 141300197744829) (lf 141300197744829)) (lf 140203773485287) (lf 3277117)) (node (node (lf 3825541129) (lf 9371981909726180720680) (lf 3825541129) (lf 3825541129)) (node (lf 16107962577) (lf 9445471630853560107016) (lf 16107962577) (lf 16107962577)) (lf 8389566517) (lf 3449251))) (node (node (node (lf 1122439) (lf 139650862661696) (lf 1122439) (lf 1122439)) (node (lf 1466531) (lf 9298240003512342544486) (lf 1466531) (lf 1466531)) (node (lf 1843297) (lf 7305703371390492999706) (lf 1843297) (lf 1843297)) (lf 17249067247)) (node (node (lf 1269787) (lf 963886878691082324) (lf 1269787) (lf 1269787)) (node (lf 35738221977629) (lf 1112519959240359948) (lf 35738221977629) (lf 35738221977629)) (node (lf 1621357445350457384) (lf 8781587024572645507120) (lf 1621357445350457384) (lf 1621357445350457384)) (lf 3227925)) (node (node (lf 811043) (lf 864785697729937448) (lf 811043) (lf 811043)) (node (lf 15369576581) (lf 990900781685899334) (lf 15369576581) (lf 15369576581)) (lf 70926084202545) (lf 3293515)) (node (node (lf 163831125229602) (lf 1135012670757371968) (lf 163831125229602) (lf 163831125229602)) (node (lf 14832804051) (lf 8707754990291166740488) (lf 14832804051) (lf 14832804051)) (lf 974935) (lf 11678187566))) (node (node (node (lf 756688309476966532) (lf 139654083887216) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1564857) (lf 806241099449761800) (lf 1564857) (lf 1564857)) (node (lf 106993846205060452603936802) (lf 9445624763136495632410) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 70926889590897)) (node (node (lf 1286173) (lf 1117024659184746608) (lf 1286173) (lf 1286173)) (node (lf 139100905906333) (lf 846775147242684452) (lf 139100905906333) (lf 139100905906333)) (node (lf 1941613) (lf 9445669817824467091516) (lf 1941613) (lf 1941613)) (lf 3326241)) (node (node (lf 125905692565667) (lf 9297969753449839362088) (lf 125905692565667) (lf 125905692565667)) (node (lf 126457260597382) (lf 1071977669606621276) (lf 126457260597382) (lf 126457260597382)) (lf 141303419363537) (lf 3195229)) (node (node (lf 1062952877965025444) (lf 900822192135553076) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 189124053827668) (lf 7305604284502109274124) (lf 189124053827668) (lf 189124053827668)) (lf 8255135803) (lf 98966515908636)))) (node (node (node (node (lf 548899) (lf 12081004596) (lf 548899) (lf 548899)) (node (lf 62125695688745) (lf 9150620994035402981440) (lf 62125695688745) (lf 62125695688745)) (node (lf 12839492374438441861148) (lf 7674692288364302270476) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 114852675792889672658288700)) (node (node (lf 188435) (lf 95669055586350) (lf 188435) (lf 188435)) (node (lf 12416622761) (lf 1153057303420731400) (lf 12416622761) (lf 12416622761)) (node (lf 134706081079461) (lf 8781496945983028166692) (lf 134706081079461) (lf 134706081079461)) (lf 141303419248833)) (node (node (lf 51131384569869) (lf 8855220867485170778140) (lf 51131384569869) (lf 51131384569869)) (node (lf 17114325167) (lf 936847140595564592) (lf 17114325167) (lf 17114325167)) (node (lf 1135039063399366828) (lf 8781713142954398154832) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3375413)) (node (node (lf 11745419399) (lf 9150548923247225389096) (lf 11745419399) (lf 11745419399)) (node (lf 1712209) (lf 7674539163777948139528) (lf 1712209) (lf 1712209)) (lf 2023651) (lf 3244399))) (node (node (node (lf 9463472261) (lf 136351522422836) (lf 9463472261) (lf 9463472261)) (node (lf 864788446912544936) (lf 9372026969911710318676) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 15101288607) (lf 9445723834631716569100) (lf 15101288607) (lf 15101288607)) (lf 9445872513900345131196)) (node (node (lf 10268893319) (lf 864793393237590074) (lf 10268893319) (lf 10268893319)) (node (lf 855787295844221082) (lf 1112503466565697548) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9076870067985174806694) (lf 7674692308155511570480) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227913)) (node (node (lf 1302683) (lf 1035937875927810076) (lf 1302683) (lf 1302683)) (node (lf 141300197728433) (lf 1112503469786923068) (lf 141300197728433) (lf 141300197728433)) (lf 1080995317913796782) (lf 3375425)) (node (node (lf 101716705222821) (lf 9372080988917983051816) (lf 101716705222821) (lf 101716705222821)) (node (lf 14430150867) (lf 8117360100739585015816) (lf 14430150867) (lf 14430150867)) (lf 16712114389) (lf 3391869))) (node (node (node (lf 1630343) (lf 16107765872) (lf 1630343) (lf 1630343)) (node (lf 3825639461) (lf 135803645329459) (lf 3825639461) (lf 3825639461)) (node (lf 70925010313297) (lf 8781442897289941483546) (lf 70925010313297) (lf 70925010313297)) (lf 17114718399)) (node (node (lf 10404224882845128286226) (lf 1117009266021957716) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11658900736126696767516) (lf 806241100657721370) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1925227) (lf 9445723854422925869104) (lf 1925227) (lf 1925227)) (lf 3162395)) (node (node (lf 1017911383462019235) (lf 1035922483570327592) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 125358554284164) (lf 1071965574978715718) (lf 125358554284164) (lf 125358554284164)) (lf 7584194609) (lf 3244369)) (node (node (lf 1342130966965370914) (lf 1117015864433901664) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 5839151175) (lf 8707800026287440527368) (lf 5839151175) (lf 5839151175)) (lf 2023639) (lf 1638552))) (node (node (node (lf 147336437276676) (lf 94568470216732) (lf 147336437276676) (lf 147336437276676)) (node (lf 1564851) (lf 846775145363636232) (lf 1564851) (lf 1564851)) (node (lf 15772475619) (lf 9445669799132769419290) (lf 15772475619) (lf 15772475619)) (lf 70926889525313)) (node (node (lf 6241361947) (lf 6420223628153316507676) (lf 6241361947) (lf 6241361947)) (node (lf 9298023808194401632412) (lf 936838887815667748) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1639378441399517284) (lf 8781713131959281877052) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3260709)) (node (node (lf 125905424130181) (lf 9297996775047603634216) (lf 125905424130181) (lf 125905424130181)) (node (lf 13490512009) (lf 1153051258992459884) (lf 13490512009) (lf 13490512009)) (lf 141303419347121) (lf 3342685)) (node (node (lf 1433647) (lf 1135017069340753972) (lf 1433647) (lf 1433647)) (node (lf 6241869851) (lf 8781343810401557757964) (lf 6241869851) (lf 6241869851)) (lf 16980598971) (lf 123155772080156)))) (node (node (node (node (lf 1335429) (lf 14362706006) (lf 1335429) (lf 1335429)) (node (lf 1369155862660497448) (lf 9298276011418640646208) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 123709890977949) (lf 9445579719443640451084) (lf 123709890977949) (lf 123709890977949)) (lf 139105067180221)) (node (node (lf 10403111059) (lf 116559776514132) (lf 10403111059) (lf 10403111059)) (node (lf 12953526425) (lf 1112479277309526028) (lf 12953526425) (lf 12953526425)) (node (lf 1892455) (lf 8707755005684329529380) (lf 1892455) (lf 1892455)) (lf 9482770506746634698944)) (node (node (lf 121508719730829) (lf 8855247889082935050268) (lf 121508719730829) (lf 121508719730829)) (node (lf 8657575999) (lf 1112510066051481648) (lf 8657575999) (lf 8657575999)) (node (lf 110621361578709332567834702) (lf 9445804943405474496604) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3359031)) (node (node (lf 1384489) (lf 9298167911833444024360) (lf 1384489) (lf 1384489)) (node (lf 184725470322766) (lf 9445426594857286320136) (lf 184725470322766) (lf 184725470322766)) (lf 2056403) (lf 3408241))) (node (node (node (lf 1155205) (lf 126456320278586) (lf 1155205) (lf 1155205)) (node (lf 1080969475564880040) (lf 9150666047623862812768) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14698602655) (lf 6493992588950267789338) (lf 14698602655) (lf 14698602655)) (lf 9445872510601273245884)) (node (node (lf 14429708439) (lf 1080969473886650432) (lf 14429708439) (lf 14429708439)) (node (lf 1126004372998078618) (lf 1112510063635562508) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8121098343) (lf 9445579739234849751088) (lf 8121098343) (lf 8121098343)) (lf 3178765)) (node (node (lf 158336117096476) (lf 8486529180390187106332) (lf 158336117096476) (lf 158336117096476)) (node (lf 1153027620231151792) (lf 1112518862949941308) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 1974385) (lf 3211591)) (node (node (lf 6789194545579406164104) (lf 864793394579767354) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 981902380739747986) (lf 7305757404690416893960) (lf 981902380739747986) (lf 981902380739747986)) (lf 16980549813) (lf 3383707))) (node (node (node (lf 1188972292462395396) (lf 131956428636256) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 103916265447589) (lf 1112466082901360648) (lf 103916265447589) (lf 103916265447589)) (node (lf 794705) (lf 8117414153830718210074) (lf 794705) (lf 794705)) (lf 70927023841393)) (node (node (lf 87421711769747) (lf 1026943870544150624) (lf 87421711769747) (lf 87421711769747)) (node (lf 103916399599773) (lf 936847139119169562) (lf 103916399599773) (lf 103916399599773)) (node (lf 909419) (lf 7674737350748855124028) (lf 909419) (lf 909419)) (lf 3293467)) (node (node (lf 10773132748219717271556) (lf 1144008874627416104) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12027736550504854511682) (lf 1062963873282097232) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 8657969233) (lf 3195219)) (node (node (lf 103915728511117) (lf 1144039661221429348) (lf 103915728511117) (lf 103915728511117)) (node (lf 1108003719927611542) (lf 8781641045777941495816) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1153058410315284664) (lf 15302066276))) (node (node (node (lf 95118293049477) (lf 954848893110747164) (lf 95118293049477) (lf 95118293049477)) (node (lf 1564823) (lf 936823494652878856) (lf 1564823) (lf 1564823)) (node (lf 1876069) (lf 8781713113267584204826) (lf 1876069) (lf 1876069)) (lf 70926084087873)) (node (node (lf 33537051025421) (lf 8855193845887406506012) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362592303) (lf 990890335318802468) (lf 4362592303) (lf 4362592303)) (node (lf 132507057873069) (lf 8707800060372300988486) (lf 132507057873069) (lf 132507057873069)) (lf 3195179)) (node (node (lf 8412490009117514285188) (lf 9150449844055423057960) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 647235) (lf 6493884492663606050824) (lf 647235) (lf 647235)) (lf 1153054011731837104) (lf 3195235)) (node (node (lf 61026184060967) (lf 1080973874617516096) (lf 61026184060967) (lf 61026184060967)) (node (lf 1810651) (lf 8117306059743079727116) (lf 1810651) (lf 1810651)) (lf 16846250171) (lf 102265856147496))))) (node (node (node (node (node (lf 155653) (lf 123156577386536) (lf 155653) (lf 155653)) (node (lf 12819243183) (lf 8855401031261475225664) (lf 12819243183) (lf 12819243183)) (node (lf 2056411) (lf 7305703363693911605260) (lf 2056411) (lf 2056411)) (lf 70926889492573)) (node (node (lf 11745353863) (lf 954855490180513832) (lf 11745353863) (lf 11745353863)) (node (lf 9076653869361316282518) (lf 1112510063367127048) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 7315693605) (lf 8707655926492527198244) (lf 7315693605) (lf 7315693605)) (lf 141304358904001)) (node (node (lf 761885) (lf 954857689472204828) (lf 761885) (lf 761885)) (node (lf 12953575599) (lf 1153019921904435236) (lf 12953575599) (lf 12953575599)) (node (lf 132507057823917) (lf 9445723866517553774662) (lf 132507057823917) (lf 132507057823917)) (lf 3440943)) (node (node (lf 3154452519) (lf 1117002670025932840) (lf 3154452519) (lf 3154452519)) (node (lf 876635) (lf 8707493781512778776584) (lf 876635) (lf 876635)) (lf 1007733) (lf 3195245))) (node (node (node (lf 1089541) (lf 123156980039726) (lf 1089541) (lf 1089541)) (node (lf 132503030849709) (lf 1080990367828803686) (lf 132503030849709) (lf 132503030849709)) (node (lf 139103322218653) (lf 9445624755439914237964) (lf 139103322218653) (lf 139103322218653)) (lf 141304224653501)) (node (node (lf 1243039678521819140) (lf 139649520697470) (lf 1243039678521819140) (lf 1243039678521819140)) (node (lf 9150449853405299277976) (lf 891789696731340812) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 131407143526599) (lf 8781587017975575740452) (lf 131407143526599) (lf 131407143526599)) (lf 3293443)) (node (node (lf 990895282651873420) (lf 9297996768450533867548) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8657575993) (lf 1153019922709741616) (lf 8657575993) (lf 8657575993)) (lf 132507192090799) (lf 3522875)) (node (node (lf 2751766537) (lf 8855473075661373751336) (lf 2751766537) (lf 2751766537)) (node (lf 131956429430984) (lf 8117306057544056471560) (lf 131956429430984) (lf 131956429430984)) (lf 9224480056518695862450) (lf 3506547))) (node (node (node (lf 4764803079) (lf 131954281152576) (lf 4764803079) (lf 4764803079)) (node (lf 417811) (lf 9150621013826612281444) (lf 417811) (lf 417811)) (node (lf 139653010899102) (lf 8707601877799440515098) (lf 139653010899102) (lf 139653010899102)) (lf 14093889002893308969022)) (node (node (lf 101165338640520) (lf 126457260212326) (lf 101165338640520) (lf 101165338640520)) (node (lf 33539064504349) (lf 1071933684510515212) (lf 33539064504349) (lf 33539064504349)) (node (lf 8120999977) (lf 9445624775231123537968) (lf 8120999977) (lf 8120999977)) (lf 3326221)) (node (node (lf 1335331) (lf 9150666010240467468316) (lf 1335331) (lf 1335331)) (node (lf 811075) (lf 936857586157355078) (lf 811075) (lf 811075)) (lf 8657969263) (lf 3195211)) (node (node (lf 828759099802157192) (lf 1035933478955040832) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 761941) (lf 9445579717244617195528) (lf 761941) (lf 761941)) (lf 991351) (lf 10604445726))) (node (node (node (lf 145138219294724) (lf 131956831289446) (lf 145138219294724) (lf 145138219294724)) (node (lf 1098981675319574692) (lf 806234502379896840) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 17248821457) (lf 8117459189826991996954) (lf 17248821457) (lf 17248821457)) (lf 70927023808577)) (node (node (lf 981886983952629915) (lf 1080989265095950436) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 139101174472861) (lf 1112519960179884058) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040943843) (lf 8117504244514963456060) (lf 16040943843) (lf 16040943843)) (lf 3244321)) (node (node (lf 95119098552483) (lf 7084360464600666636328) (lf 95119098552483) (lf 95119098552483)) (node (lf 118210990497927) (lf 1112519963803762768) (lf 118210990497927) (lf 118210990497927)) (lf 141303419363565) (lf 3490139)) (node (node (lf 130303739076749) (lf 1144050656337707128) (lf 130303739076749) (lf 130303739076749)) (node (lf 189122443133012) (lf 6051225687487578062860) (lf 189122443133012) (lf 189122443133012)) (lf 8389615707) (lf 17046896766)))) (node (node (node (node (lf 548871) (lf 136350717116456) (lf 548871) (lf 548871)) (node (lf 1071961176731410598) (lf 9298167925027583557696) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1810525) (lf 8781442889593360089100) (lf 1810525) (lf 1810525)) (lf 68727329366077)) (node (node (lf 1425566) (lf 1035920283473330216) (lf 1425566) (lf 1425566)) (node (lf 8120639541) (lf 1071931486091722760) (lf 8120639541) (lf 8120639541)) (node (lf 130307497681061) (lf 7674692301558441803812) (lf 130307497681061) (lf 130307497681061)) (lf 141303956250849)) (node (node (lf 4093878285) (lf 1135001674567352348) (lf 4093878285) (lf 4093878285)) (node (lf 12819325087) (lf 891811144321777712) (lf 12819325087) (lf 12819325087)) (node (lf 1080994218402152620) (lf 8707854109065387671632) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3244337)) (node (node (lf 15503532199) (lf 9150539916047970631720) (lf 15503532199) (lf 15503532199)) (node (lf 5436465223) (lf 6493947543058389352456) (lf 5436465223) (lf 5436465223)) (lf 2007267) (lf 3342701))) (node (node (node (lf 106501) (lf 105565196386356) (lf 106501) (lf 106501)) (node (lf 132503030833321) (lf 1135043458961997944) (lf 132503030833321) (lf 132503030833321)) (node (lf 1135030266232520860) (lf 9445669791436188024844) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 139104664395965)) (node (node (lf 1243039680132513796) (lf 109963243618356) (lf 1243039680132513796) (lf 1243039680132513796)) (node (lf 4228341787) (lf 936825693676134412) (lf 4228341787) (lf 4228341787)) (node (lf 1108016365720846502) (lf 8781713118765142343716) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3383707)) (node (node (lf 4228112411) (lf 8486367050803601473564) (lf 4228112411) (lf 4228112411)) (node (lf 141300197744817) (lf 936852081955274803) (lf 141300197744817) (lf 141300197744817)) (lf 131407411994799) (lf 3309885)) (node (node (lf 97318121824421) (lf 9150666016837537234984) (lf 97318121824421) (lf 97318121824421)) (node (lf 6107603027) (lf 6936768480020026228744) (lf 6107603027) (lf 6107603027)) (lf 7852433461) (lf 3187075))) (node (node (node (lf 13355786375) (lf 15034024032) (lf 13355786375) (lf 13355786375)) (node (lf 1466515) (lf 9298276037806919712880) (lf 1466515) (lf 1466515)) (node (lf 6510321745) (lf 7674638252865355120666) (lf 6510321745) (lf 6510321745)) (lf 141304358887615)) (node (node (lf 32437539397651) (lf 1008922874964869204) (lf 32437539397651) (lf 32437539397651)) (node (lf 68723839311925) (lf 1153019920293822476) (lf 68723839311925) (lf 68723839311925)) (node (lf 1621361843396968488) (lf 9445669811227397324848) (lf 1621361843396968488) (lf 1621361843396968488)) (lf 3277077)) (node (node (lf 11208532131) (lf 109962706878504) (lf 11208532131) (lf 11208532131)) (node (lf 15302557896) (lf 1112510067527876678) (lf 15302557896) (lf 15302557896)) (lf 62129856716849) (lf 3342667)) (node (node (lf 163834346455074) (lf 125357748748388) (lf 163834346455074) (lf 163834346455074)) (node (lf 16443482325) (lf 8781541966586139164680) (lf 16443482325) (lf 16443482325)) (lf 2040055) (lf 12080840756))) (node (node (node (lf 900803497552822404) (lf 139654620758136) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1515687) (lf 792708309194244104) (lf 1515687) (lf 1515687)) (node (lf 15504023779) (lf 8117504225823265783834) (lf 15504023779) (lf 15504023779)) (lf 70926889590881)) (node (node (lf 237595) (lf 1135039057694261360) (lf 237595) (lf 237595)) (node (lf 7084401006900703232156) (lf 1112492473059868708) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 13429788193594314408036) (lf 8707854098070271393852) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3178789)) (node (node (lf 99517413531813) (lf 7084387486198430908456) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035945575462789254) (lf 1153042462899437660) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 141303419363505) (lf 3244381)) (node (node (lf 1062946280693858444) (lf 8486340042399976734772) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1794139) (lf 7674539165976971395084) (lf 1794139) (lf 1794139)) (lf 17114833147) (lf 102265050841116)))) (node (node (node (node (lf 9518817198302440767492) (lf 12483657786) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 62126769446959) (lf 9298194946625347829824) (lf 62126769446959) (lf 62126769446959)) (node (lf 12839492372788973043740) (lf 8117414146134136815628) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 114852675792889672121417788)) (node (node (lf 221203) (lf 98967590469684) (lf 221203) (lf 221203)) (node (lf 12416622745) (lf 806229005090111500) (lf 12416622745) (lf 12416622745)) (node (lf 15906676901) (lf 9445579732637779984420) (lf 15906676901) (lf 15906676901)) (lf 9482770506747171700960)) (node (node (lf 103914386186381) (lf 6862999529118679597084) (lf 103914386186381) (lf 103914386186381)) (node (lf 17114325151) (lf 936845487502917680) (lf 17114325151) (lf 17114325151)) (node (lf 1957999) (lf 9445795929609149972560) (lf 1957999) (lf 1957999)) (lf 3391797)) (node (node (lf 15503581351) (lf 8486511172588747358248) (lf 15503581351) (lf 15503581351)) (node (lf 62128917192783) (lf 8117261021547782684680) (lf 62128917192783) (lf 62128917192783)) (lf 2023635) (lf 3285391))) (node (node (node (lf 11074084997) (lf 138550545711156) (lf 11074084997) (lf 11074084997)) (node (lf 8855301943827497320616) (lf 9372081013107238862932) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 15101255839) (lf 8781713105571002810380) (lf 15101255839) (lf 15101255839)) (lf 9445872513900345000124)) (node (node (lf 14429659287) (lf 1008908581313708090) (lf 14429659287) (lf 14429659287)) (node (lf 1126004373065261234) (lf 990868890009886732) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 7584145509) (lf 8117414165925346115632) (lf 7584145509) (lf 7584145509)) (lf 3260681)) (node (node (lf 1302679) (lf 1135017067730141212) (lf 1302679) (lf 1302679)) (node (lf 141300197695665) (lf 990895284127760444) (lf 141300197695665) (lf 141300197695665)) (lf 1144046262788374702) (lf 3522881)) (node (node (lf 97318121808009) (lf 837768498280611892) (lf 97318121808009) (lf 97318121808009)) (node (lf 14698586323) (lf 8707655911099364409352) (lf 14698586323) (lf 14698586323)) (lf 16712114357) (lf 3416479))) (node (node (node (lf 13355901063) (lf 16644636792) (lf 13355901063) (lf 13355901063)) (node (lf 4094074917) (lf 630578718045208584) (lf 4094074917) (lf 4094074917)) (node (lf 6510321745) (lf 9445525683944693301274) (lf 6510321745) (lf 6510321745)) (lf 9445881521099734106302)) (node (node (lf 10404368998033204142098) (lf 1144030863786229844) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11658900736126696718364) (lf 1112485875318915098) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 7449976939) (lf 8781713125362212110384) (lf 7449976939) (lf 7449976939)) (lf 3195163)) (node (node (lf 1351717) (lf 1080958479844114472) (lf 1351717) (lf 1351717)) (node (lf 15302557828) (lf 1112519963132674118) (lf 15302557828) (lf 15302557828)) (lf 70926084186193) (lf 3260753)) (node (node (lf 103915728511141) (lf 1035953270164340836) (lf 103915728511141) (lf 103915728511141)) (node (lf 5839052823) (lf 8781587002582412951560) (lf 5839052823) (lf 5839052823)) (lf 2039929) (lf 14228324436))) (node (node (node (lf 17985282052) (lf 810733705034629148) (lf 17985282052) (lf 17985282052)) (node (lf 1466535) (lf 846751504722788360) (lf 1466535) (lf 1466535)) (node (lf 15504007331) (lf 8707854079378573721626) (lf 15504007331) (lf 15504007331)) (lf 70926889394241)) (node (node (lf 1946378253) (lf 7084306414808068325404) (lf 1946378253) (lf 1946378253)) (node (lf 9298010295745849426076) (lf 936847139790258212) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1639378441600868452) (lf 9445795918614033694780) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3309861)) (node (node (lf 99517413499013) (lf 8265006128515753967656) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912455614601) (lf 1153052358504087662) (lf 114912455614601) (lf 114912455614601)) (lf 132507057660081) (lf 3318163)) (node (node (lf 3288719399) (lf 8855301948771138011194) (lf 3288719399) (lf 3288719399)) (node (lf 6107586587) (lf 6493992581253686394892) (lf 6107586587) (lf 6107586587)) (lf 17114816747) (lf 131951865233436)))) (node (node (node (node (lf 1204359) (lf 15033794656) (lf 1204359) (lf 1204359)) (node (lf 1369155863667154990) (lf 1080987069293920352) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 121510733455517) (lf 7674737324360576057356) (lf 121510733455517) (lf 121510733455517)) (lf 139105067049149)) (node (node (lf 14161240211) (lf 117659288141910) (lf 14161240211) (lf 14161240211)) (node (lf 16711688377) (lf 806241099718197260) (lf 16711688377) (lf 16711688377)) (node (lf 6913024071) (lf 8781541981979301953572) (lf 6913024071) (lf 6913024071)) (lf 9482770504547611443392)) (node (node (lf 103364630364300) (lf 9297969746852769595420) (lf 103364630364300) (lf 103364630364300)) (node (lf 4362575921) (lf 1062947930162167856) (lf 4362575921) (lf 4362575921)) (node (lf 110620845065368920025317422) (lf 9445804952201567518828) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3408183)) (node (node (lf 2751782949) (lf 8486529186987256873000) (lf 2751782949) (lf 2751782949)) (node (lf 1513271053890756686) (lf 6493992579054663139336) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2056371) (lf 3482023))) (node (node (node (lf 1351813) (lf 131953878499386) (lf 1351813) (lf 1351813)) (node (lf 1080969475564863656) (lf 9298276029010826690656) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 17114554527) (lf 6936714446720102334490) (lf 17114554527) (lf 17114554527)) (lf 2089087)) (node (node (lf 14429642887) (lf 1135012669415194688) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 1062926485121556492) (lf 1548349) (lf 1548349)) (node (lf 7584145449) (lf 7674737344151785357360) (lf 7584145449) (lf 7584145449)) (lf 3195149)) (node (node (lf 1297089473536049180) (lf 8855464061865049227292) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 1153027620231119024) (lf 1071960077420576828) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 7584211053) (lf 3227975)) (node (node (lf 828759099802173604) (lf 1080966176693944378) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1744981) (lf 7674692286165279014920) (lf 1744981) (lf 1744981)) (lf 16443547861) (lf 3408255))) (node (node (node (lf 145136138895364) (lf 136354475212896) (lf 145136138895364) (lf 145136138895364)) (node (lf 846777897163571364) (lf 693629112828510216) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1056865) (lf 8707709964190497603610) (lf 1056865) (lf 1056865)) (lf 70927023841377)) (node (node (lf 102815008792731) (lf 1035951069798908000) (lf 102815008792731) (lf 102815008792731)) (node (lf 139100906021021) (lf 936833392875012122) (lf 139100906021021) (lf 139100906021021)) (node (lf 1007723) (lf 8117459208518689669180) (lf 1007723) (lf 1007723)) (lf 3326235)) (node (node (lf 10773348927599102173218) (lf 8412499016312405999656) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 12027664488512300269574) (lf 1112518864292118608) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 8657969201) (lf 3227987)) (node (node (lf 130304812916909) (lf 1080990365949755494) (lf 130304812916909) (lf 130304812916909)) (node (lf 6510272597) (lf 9445723832432693313544) (lf 6510272597) (lf 6510272597)) (lf 136905708437688) (lf 15436284006))) (node (node (node (lf 94568470126724) (lf 1008892088639291420) (lf 94568470126724) (lf 94568470126724)) (node (lf 2023615) (lf 936847137911209992) (lf 2023615) (lf 2023615)) (node (lf 7315693667) (lf 9445795899922336022554) (lf 7315693667) (lf 7315693667)) (lf 141304359002361)) (node (node (lf 51129237069837) (lf 9150341751067296202780) (lf 51129237069837) (lf 51129237069837)) (node (lf 4362592287) (lf 990882085961695268) (lf 4362592287) (lf 4362592287)) (node (lf 139104127639781) (lf 8781587036667273412678) (lf 139104127639781) (lf 139104127639781)) (lf 3244331)) (node (node (lf 8412526037914533249156) (lf 9371810772940340330536) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 745551) (lf 6936606350433440595976) (lf 745551) (lf 745551)) (lf 1085498367919390896) (lf 3228003)) (node (node (lf 61027123601455) (lf 1135017070146060352) (lf 61027123601455) (lf 61027123601455)) (node (lf 14832853203) (lf 8707601870102859120652) (lf 14832853203) (lf 14832853203)) (lf 16846119099) (lf 105564391079976))))) (node (node (node (node (node (lf 286725) (lf 125355600674856) (lf 286725) (lf 286725)) (node (lf 16040468655) (lf 9298122889031309770816) (lf 16040468655) (lf 16040468655)) (node (lf 1794203) (lf 7674638245168773726220) (lf 1794203) (lf 1794203)) (lf 70926889492541)) (node (node (lf 11678236806) (lf 963862689435271208) (lf 11678236806) (lf 11678236806)) (node (lf 1515577) (lf 1062947927477813256) (lf 1515577) (lf 1515577)) (node (lf 7852564517) (lf 8781442902787499622436) (lf 7852564517) (lf 7852564517)) (lf 141304358772929)) (node (node (lf 4093878285) (lf 963864888726962204) (lf 4093878285) (lf 4093878285)) (node (lf 12953575583) (lf 846775148047990832) (lf 12953575583) (lf 12953575583)) (node (lf 139104396091565) (lf 8781713137456840015942) (lf 139104396091565) (lf 139104396091565)) (lf 3457327)) (node (node (lf 6912548903) (lf 1135017068535447592) (lf 6912548903) (lf 6912548903)) (node (lf 1486246157188972610) (lf 8781280757807751200776) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 111830139851395718072385586) (lf 3244397))) (node (node (node (lf 872488965) (lf 126455514972206) (lf 872488965) (lf 872488965)) (node (lf 132503030849705) (lf 1117019164847833190) (lf 132503030849705) (lf 132503030849705)) (node (lf 139103053717661) (lf 8117504218126684389388) (lf 139103053717661) (lf 139103053717661)) (lf 141304224522429)) (node (node (lf 1243039680132513810) (lf 837765198403551278) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 1531963) (lf 891811141905858572) (lf 1531963) (lf 1531963)) (node (lf 127008828350631) (lf 9445669804630327558180) (lf 127008828350631) (lf 127008828350631)) (lf 3318163)) (node (node (lf 120958896808076) (lf 900825489059872796) (lf 120958896808076) (lf 120958896808076)) (node (lf 8657575985) (lf 1153057306105086000) (lf 8657575985) (lf 8657575985)) (lf 132507192058031) (lf 3178813)) (node (node (lf 3825606697) (lf 9150620980841263448104) (lf 3825606697) (lf 3825606697)) (node (lf 15034097864) (lf 8707601867903835865096) (lf 15034097864) (lf 15034097864)) (lf 8121131061) (lf 3539315))) (node (node (node (lf 4764917767) (lf 136352327729216) (lf 4764917767) (lf 4764917767)) (node (lf 1482931) (lf 9150666049822886068324) (lf 1482931) (lf 1482931)) (node (lf 139653010866334) (lf 8781388854094412939290) (lf 139653010866334) (lf 139653010866334)) (lf 141304358985967)) (node (node (lf 101165338640520) (lf 131954818351216) (lf 101165338640520) (lf 101165338640520)) (node (lf 68723570860085) (lf 1071955127001006092) (lf 68723570860085) (lf 68723570860085)) (node (lf 8121098281) (lf 8117504237917893689392) (lf 8121098281) (lf 8121098281)) (lf 3178773)) (node (node (lf 303139) (lf 783720904437121064) (lf 303139) (lf 303139)) (node (lf 15369674953) (lf 936857582130823238) (lf 15369674953) (lf 15369674953)) (lf 7584211025) (lf 3244363)) (node (node (lf 3959808035) (lf 1080969475228827712) (lf 3959808035) (lf 3959808035)) (node (lf 958549) (lf 7674737322161552801800) (lf 958549) (lf 958549)) (lf 1040503) (lf 11275534376))) (node (node (node (lf 110512261111943) (lf 136354877866086) (lf 110512261111943) (lf 110512261111943)) (node (lf 93696104730989123072213014) (lf 1112479277041090568) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 141302345474257) (lf 8707755000186771390490) (lf 141302345474257) (lf 141302345474257)) (lf 70927023743041)) (node (node (lf 981886983818403986) (lf 1080990364607578214) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103915996946589) (lf 806241101328810020) (lf 103915996946589) (lf 103915996946589)) (node (lf 16846282987) (lf 8707800054874742849596) (lf 16846282987) (lf 16846282987)) (lf 3277089)) (node (node (lf 125905424130211) (lf 900818892795314216) (lf 125905424130211) (lf 125905424130211)) (node (lf 126458200129735) (lf 1153035865829670992) (lf 126458200129735) (lf 126458200129735)) (lf 132507192107217) (lf 3539291)) (node (node (lf 130304812884109) (lf 8486529190285791756334) (lf 130304812884109) (lf 130304812884109)) (node (lf 189124053745748) (lf 6493947545257412608012) (lf 189124053745748) (lf 189124053745748)) (lf 8389615675) (lf 92369446043676)))) (node (node (node (node (lf 286739) (lf 138549740404776) (lf 286739) (lf 286739)) (node (lf 1450033) (lf 9371954901322555981888) (lf 1450033) (lf 1450033)) (node (lf 68725718605853) (lf 9445525676248111906828) (lf 68725718605853) (lf 68725718605853)) (lf 68726792364093)) (node (node (lf 11678236806) (lf 1080956279747117096) (lf 11678236806) (lf 11678236806)) (node (lf 8120705081) (lf 1112519958971924488) (lf 8120705081) (lf 8120705081)) (node (lf 15369789605) (lf 8117414159328276348964) (lf 15369789605) (lf 15369789605)) (lf 141303956250817)) (node (node (lf 6241361933) (lf 1144008873822109724) (lf 6241361933) (lf 6241361933)) (node (lf 17114325179) (lf 1112497971423395888) (lf 17114325179) (lf 17114325179)) (node (lf 1135039063399415980) (lf 8781641085360360095824) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3260721)) (node (node (lf 11745419427) (lf 8265105207707556298792) (lf 11745419427) (lf 11745419427)) (node (lf 7449747535) (lf 6936669400828223897608) (lf 7449747535) (lf 7449747535)) (lf 2007251) (lf 3162479))) (node (node (node (lf 2483134469) (lf 123157382692916) (lf 2483134469) (lf 2483134469)) (node (lf 132504104607917) (lf 8855446078252865290324) (lf 132504104607917) (lf 132504104607917)) (node (lf 1135028616763703452) (lf 8707854071681992327180) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 139104127525053)) (node (node (lf 10268893331) (lf 1080962876816883764) (lf 10268893331) (lf 10268893331)) (node (lf 8254873627) (lf 936847138179645452) (lf 8254873627) (lf 8254873627)) (node (lf 1108012517094375590) (lf 9445795905419894161444) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3178761)) (node (node (lf 1288063580369010710) (lf 8855301932278463594524) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 106115557171377) (lf 936852088599216188) (lf 106115557171377) (lf 106115557171377)) (lf 140203773485231) (lf 3326269)) (node (node (lf 92919941079177) (lf 9298275998224501112872) (lf 92919941079177) (lf 92919941079177)) (node (lf 6107619411) (lf 7305703361494888349704) (lf 6107619411) (lf 6107619411)) (lf 16980582645) (lf 3219847))) (node (node (node (lf 1237127) (lf 15302459492) (lf 1237127) (lf 1237127)) (node (lf 1482805) (lf 9372063014101892137072) (lf 1482805) (lf 1482805)) (node (lf 8657838173) (lf 8117360110635189665818) (lf 8657838173) (lf 8657838173)) (lf 17249067199)) (node (node (lf 32437673615379) (lf 1035944472729141332) (lf 32437673615379) (lf 32437673615379)) (node (lf 68723570810909) (lf 1153057303689166860) (lf 68723570810909) (lf 68723570810909)) (node (lf 1621361844068073512) (lf 8707854091473201627184) (lf 1621361844068073512) (lf 1621361844068073512)) (lf 3293461)) (node (node (lf 15235063971) (lf 1008900885806055464) (lf 15235063971) (lf 15235063971)) (node (lf 14228717700) (lf 1062958375723958342) (lf 14228717700) (lf 14228717700)) (lf 8657969261) (lf 3178833)) (node (node (lf 163834346553390) (lf 126457260376166) (lf 163834346553390) (lf 163834346553390)) (node (lf 134155184283858) (lf 9445624753240890982408) (lf 134155184283858) (lf 134155184283858)) (lf 2089207) (lf 12483493946))) (node (node (node (lf 900812293645844612) (lf 139654889193596) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1515671) (lf 1112485874110955528) (lf 1515671) (lf 1515671)) (node (lf 15772459235) (lf 8707800036183045177370) (lf 15772459235) (lf 15772459235)) (lf 70926889590849)) (node (node (lf 1946378253) (lf 1144046256949018736) (lf 1946378253) (lf 1946378253)) (node (lf 9298023808194401697964) (lf 891811143516471332) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1639371844329750628) (lf 8781641074365243818044) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3195173)) (node (node (lf 95119098552453) (lf 900822191330246696) (lf 95119098552453) (lf 95119098552453)) (node (lf 126458200121478) (lf 1071986465699643500) (lf 126458200121478) (lf 126458200121478)) (lf 132507191877809) (lf 3277149)) (node (node (lf 1062952877965025420) (lf 8855274923874838855732) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6241869907) (lf 8117261023746805940236) (lf 6241869907) (lf 6241869907)) (lf 16980599019) (lf 105563585773596)))) (node (node (node (node (lf 1106053) (lf 12886310976) (lf 1106053) (lf 1106053)) (node (lf 62126769446953) (lf 9150666030031676768320) (lf 62126769446953) (lf 62126769446953)) (node (lf 12839492374438441811996) (lf 8707709956493916209164) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 114852565098911132447113276)) (node (node (lf 679955) (lf 105564660236352) (lf 679955) (lf 679955)) (node (lf 16711622837) (lf 1112473779751305228) (lf 16711622837) (lf 16711622837)) (node (lf 16443547813) (lf 7674737337554715590692) (lf 16443547813) (lf 16443547813)) (lf 9482770506747171700928)) (node (node (lf 121506572230797) (lf 7084360458003596869660) (lf 121506572230797) (lf 121506572230797)) (node (lf 1581121) (lf 1112503468981616688) (lf 1581121) (lf 1581121)) (node (lf 69826572574767) (lf 9445804936808404729936) (lf 69826572574767) (lf 69826572574767)) (lf 3424565)) (node (node (lf 15503515783) (lf 8855446054063609479208) (lf 15503515783) (lf 15503515783)) (node (lf 1513271053890756686) (lf 8707556831907562078216) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2023603) (lf 3309935))) (node (node (node (lf 1122437) (lf 105565599039546) (lf 1122437) (lf 1122437)) (node (lf 1080961229026328744) (lf 8486529217773582450784) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 17114603679) (lf 9445795892225754628108) (lf 17114603679) (lf 17114603679)) (lf 9445872513899808129212)) (node (node (lf 10671546515) (lf 1080966175351767098) (lf 10671546515) (lf 10671546515)) (node (lf 9224227824150620029082) (lf 990890333708189708) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8121016421) (lf 8707709976285125509168) (lf 8121016421) (lf 8121016421)) (lf 3293449)) (node (node (lf 1564831) (lf 8486511165991677591580) (lf 1564831) (lf 1564831)) (node (lf 869299194305118384) (lf 1112510066856788028) (lf 869299194305118384) (lf 869299194305118384)) (lf 1144046262788341934) (lf 3547567)) (node (node (lf 101716168319113) (lf 864790096044884020) (lf 101716168319113) (lf 101716168319113)) (node (lf 14295916691) (lf 8781442887394336833544) (lf 14295916691) (lf 14295916691)) (lf 16980549861) (lf 3539325))) (node (node (node (lf 13356032135) (lf 123159530176596) (lf 13356032135) (lf 13356032135)) (node (lf 7852171301) (lf 806221308240166920) (lf 7852171301) (lf 7852171301)) (node (lf 8657838173) (lf 7305757414586021543962) (lf 8657838173) (lf 8657838173)) (lf 2105473)) (node (node (lf 10404369013426501156891) (lf 1008923974476496982) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 106115557187741) (lf 891811142845382682) (lf 106115557187741) (lf 106115557187741)) (node (lf 8255283307) (lf 9445795912016963928112) (lf 8255283307) (lf 8255283307)) (lf 3244315)) (node (node (lf 55528894275619) (lf 1116987276863143976) (lf 55528894275619) (lf 55528894275619)) (node (lf 1630279) (lf 1153030368271532102) (lf 1630279) (lf 1630279)) (lf 70926084186161) (lf 3293521)) (node (node (lf 97318390243469) (lf 1080989266438127716) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134471) (lf 9445669789237164769288) (lf 14430134471) (lf 14430134471)) (lf 1056889) (lf 14362542166))) (node (node (node (lf 17985404941) (lf 837755302798901276) (lf 17985404941) (lf 17985404941)) (node (lf 1466519) (lf 891811141637423112) (lf 1466519) (lf 1466519)) (node (lf 15772442787) (lf 8781641055673546145818) (lf 15772442787) (lf 15772442787)) (lf 70926621089857)) (node (node (lf 4093878299) (lf 8412471988117571960860) (lf 4093878299) (lf 4093878299)) (node (lf 9298023808193998979228) (lf 936838890433151012) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 132507057873125) (lf 9445804925813288452156) (lf 132507057873125) (lf 132507057873125)) (lf 3326245)) (node (node (lf 6641602578041397330052) (lf 8412580081105698816040) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14027399305) (lf 5682227753418909384712) (lf 14027399305) (lf 14027399305)) (lf 141303419117745) (lf 3514795)) (node (node (lf 4228259887) (lf 1135017069743407162) (lf 4228259887) (lf 4228259887)) (node (lf 8255135771) (lf 7305649320498383061004) (lf 8255135771) (lf 8255135771)) (lf 17114816731) (lf 11544100904)))) (node (node (node (node (lf 1335431) (lf 15436447846) (lf 1335431) (lf 1335431)) (node (lf 1369155863667154984) (lf 1035953272043389028) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 139103053766813) (lf 8117459182130410602508) (lf 139103053766813) (lf 139103053766813)) (lf 141304224719085)) (node (node (lf 945853788618670227) (lf 123156846280800) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12416524441) (lf 1112485874379390988) (lf 12416524441) (lf 12416524441)) (node (lf 7449927751) (lf 9445624768634053771300) (lf 7449927751) (lf 7449927751)) (lf 3162371)) (node (node (lf 120956816408716) (lf 7084387479601361141788) (lf 120956816408716) (lf 120956816408716)) (node (lf 70922862567473) (lf 1112518862144634928) (lf 70922862567473) (lf 70922862567473)) (lf 110621361578709332567638062) (lf 3424567)) (node (node (lf 26940786647049) (lf 8855464068462118993960) (lf 26940786647049) (lf 26940786647049)) (node (lf 1513271053890756686) (lf 6936714436824497684488) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 1859795) (lf 3359091))) (node (node (node (lf 1105927) (lf 138550948364346) (lf 1105927) (lf 1105927)) (node (lf 434227) (lf 9372063005305799114848) (lf 434227) (lf 434227)) (node (lf 17114521759) (lf 7305649328194964455450) (lf 17114521759) (lf 17114521759)) (lf 14093889002893577470062)) (node (node (lf 101165338640520) (lf 117661167190102) (lf 101165338640520) (lf 101165338640520)) (node (lf 35738222026805) (lf 1062947927746248716) (lf 35738222026805) (lf 35738222026805)) (node (lf 8121016361) (lf 8117459201921619902512) (lf 8121016361) (lf 8121016361)) (lf 3244301)) (node (node (lf 1297089473536049180) (lf 9150611967044938924060) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 1153027620096901296) (lf 1153024870713393212) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 70926084202605) (lf 3293511)) (node (node (lf 792726454291169416) (lf 1135009372222488634) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6241820755) (lf 8117414143935113560072) (lf 6241820755) (lf 6241820755)) (lf 16443547829) (lf 3441023))) (node (node (node (lf 1188972292462395396) (lf 138553498501216) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 9002857885867424759972) (lf 806229004821676040) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8657838161) (lf 8781496940485470027802) (lf 8657838161) (lf 8657838161)) (lf 70927023841345)) (node (node (lf 120407194837147) (lf 1080987066072694880) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115557138605) (lf 1112503467505221658) (lf 106115557138605) (lf 106115557138605)) (node (lf 16040960235) (lf 8707755018878469062716) (lf 16040960235) (lf 16040960235)) (lf 3440927)) (node (node (lf 10773348921001831055364) (lf 8486285992607378423848) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12027736546106338197510) (lf 1071971067906097203) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 7583965233) (lf 3227993)) (node (node (lf 130304007577741) (lf 1117019162968784998) (lf 130304007577741) (lf 130304007577741)) (node (lf 8120885333) (lf 8781713103371979554824) (lf 8120885333) (lf 8120885333)) (lf 140754200477880) (lf 16107372656))) (node (node (node (lf 10470137988) (lf 1080949682677350428) (lf 10470137988) (lf 10470137988)) (node (lf 1368215) (lf 936823497270362120) (lf 1368215) (lf 1368215)) (node (lf 6778806309) (lf 7305703376888051138596) (lf 6778806309) (lf 6778806309)) (lf 141304359002353)) (node (node (lf 51131384569883) (lf 810742501396086812) (lf 51131384569883) (lf 51131384569883)) (node (lf 4228341807) (lf 1112510065246175268) (lf 4228341807) (lf 4228341807)) (node (lf 130307900350637) (lf 9445669823322025230406) (lf 130307900350637) (lf 130307900350637)) (lf 3260715)) (node (node (lf 8412526040113556504708) (lf 1026930677478359080) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 876623) (lf 7305541231908302716936) (lf 876623) (lf 876623)) (lf 9445818464107209818288) (lf 3228009)) (node (node (lf 7449600047) (lf 8855392024062220468288) (lf 7449600047) (lf 7449600047)) (node (lf 16846135515) (lf 8781388846397831544844) (lf 16846135515) (lf 16846135515)) (lf 2072701) (lf 13423149096))))) (node (node (node (node (node (lf 155655) (lf 126455112319016) (lf 155655) (lf 155655)) (node (lf 16040452263) (lf 8855446067257749012544) (lf 16040452263) (lf 16040452263)) (node (lf 14698569883) (lf 8117360102938608271372) (lf 14698569883) (lf 14698569883)) (lf 70926889361469)) (node (node (lf 1294470) (lf 1008898685709058088) (lf 1294470) (lf 1294470)) (node (lf 4362543157) (lf 1071931485487259656) (lf 4362543157) (lf 4362543157)) (node (lf 64328745918501) (lf 9445525689442251440164) (lf 64328745918501) (lf 64328745918501)) (lf 141304224751857)) (node (node (lf 6241361933) (lf 1080958479038808092) (lf 6241361933) (lf 6241361933)) (node (lf 17114341567) (lf 846773494955343920) (lf 17114341567) (lf 17114341567)) (node (lf 139104127590573) (lf 9445795924111591833670) (lf 139104127590573) (lf 139104127590573)) (lf 3178801)) (node (node (lf 3154436131) (lf 7896161319033439420456) (lf 3154436131) (lf 3154436131)) (node (lf 1925339) (lf 9445363544462503018504) (lf 1925339) (lf 1925339)) (lf 2023669) (lf 3260781))) (node (node (node (lf 73733) (lf 131953073193006) (lf 73733) (lf 73733)) (node (lf 132504104607919) (lf 1135033563357347942) (lf 132504104607919) (lf 132504104607919)) (node (lf 1135030266232520916) (lf 8707800028486463782924) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 139104664527069)) (node (node (lf 1243039680132431876) (lf 954858788715397166) (lf 1243039680132431876) (lf 1243039680132431876)) (node (lf 4094124059) (lf 891789700019830796) (lf 4094124059) (lf 4094124059)) (node (lf 131407143297191) (lf 8707854084876131860516) (lf 131407143297191) (lf 131407143297191)) (lf 3350935)) (node (node (lf 1302559) (lf 7822284264148849655836) (lf 1302559) (lf 1302559)) (node (lf 96718788228421268288241712) (lf 891816092325429308) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 140203907735727) (lf 3195197)) (node (node (lf 3288670217) (lf 9298194933431208296488) (lf 3288670217) (lf 3288670217)) (node (lf 16107839688) (lf 8781388844198808289288) (lf 16107839688) (lf 16107839688)) (lf 8389566565) (lf 3252619))) (node (node (node (lf 4765048839) (lf 138551351017536) (lf 4765048839) (lf 4765048839)) (node (lf 1532083) (lf 9150666050922397696102) (lf 1532083) (lf 1532083)) (node (lf 139652608213150) (lf 6936768489915630878746) (lf 139652608213150) (lf 139652608213150)) (lf 17249067259)) (node (node (lf 12349284488) (lf 136352864862328) (lf 12349284488) (lf 12349284488)) (node (lf 68723570860061) (lf 1071933685114978316) (lf 68723570860061) (lf 68723570860061)) (node (lf 1621361844068073572) (lf 8707800048277673082928) (lf 1621361844068073572) (lf 1621361844068073572)) (lf 3195157)) (node (node (lf 319523) (lf 837764099965665320) (lf 319523) (lf 319523)) (node (lf 14295834757) (lf 1112503470458011718) (lf 14295834757) (lf 14295834757)) (lf 7584210993) (lf 3260747)) (node (node (lf 7181131823) (lf 1116998272247857216) (lf 7181131823) (lf 7181131823)) (node (lf 7852499029) (lf 8117459179931387346952) (lf 7852499029) (lf 7852499029)) (lf 974951) (lf 1409176))) (node (node (node (lf 110512261243017) (lf 136355548954736) (lf 110512261243017) (lf 110512261243017)) (node (lf 1515699) (lf 792708304630841352) (lf 1515699) (lf 1515699)) (node (lf 140752589652176) (lf 8781541976481743814682) (lf 140752589652176) (lf 140752589652176)) (lf 70927023611969)) (node (node (lf 981886983952621714) (lf 1117019161626607718) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 139100905971885) (lf 1112485875990003748) (lf 139100905971885) (lf 139100905971885)) (node (lf 1126030764565946594) (lf 8781587031169715273788) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3293473)) (node (node (lf 99517413499043) (lf 8855247895680004816936) (lf 99517413499043) (lf 99517413499043)) (node (lf 117661167575174) (lf 1153057308252569680) (lf 117661167575174) (lf 117661167575174)) (lf 132507192107185) (lf 3178845)) (node (node (lf 846773498580074636) (lf 9150611976940543574062) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 189124053827670) (lf 6936669403027247153164) (lf 189124053827670) (lf 189124053827670)) (lf 8523833435) (lf 11544002588)))) (node (node (node (node (lf 548883) (lf 11678351406) (lf 548883) (lf 548883)) (node (lf 35737416622121) (lf 8855473088855513284672) (lf 35737416622121) (lf 35737416622121)) (node (lf 12839366271999406669852) (lf 7305757406889440149516) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 114852675792889672658419772)) (node (node (lf 1204243) (lf 1116985076766146600) (lf 1204243) (lf 1204243)) (node (lf 12953526453) (lf 1153019920025387016) (lf 12953526453) (lf 12953526453)) (node (lf 16443613413) (lf 8707709969688055742500) (lf 16443613413) (lf 16443613413)) (lf 141303956119745)) (node (node (lf 6241624093) (lf 7084333436405832597532) (lf 6241624093) (lf 6241624093)) (node (lf 12819226783) (lf 936845484885434416) (lf 12819226783) (lf 12819226783)) (node (lf 1135037413930598572) (lf 9445723872015111913552) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3309873)) (node (node (lf 15503515811) (lf 8486466136592473571368) (lf 15503515811) (lf 15503515811)) (node (lf 7449731143) (lf 7305604282303086018568) (lf 7449731143) (lf 7449731143)) (lf 2007219) (lf 3211631))) (node (node (node (lf 303109) (lf 125356405981236) (lf 303109) (lf 303109)) (node (lf 132504104607913) (lf 9298239993616737894484) (lf 132504104607913) (lf 132504104607913)) (node (lf 17114603739) (lf 8781641047976964751372) (lf 17114603739) (lf 17114603739)) (lf 9445872513900345131228)) (node (node (lf 10671562903) (lf 1135006072345428020) (lf 10671562903) (lf 10671562903)) (node (lf 94905178124558541550665754) (lf 936825696293617676) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1108016365720617126) (lf 7305757426680649449520) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3211529)) (node (node (lf 12819095707) (lf 9298023790048298139676) (lf 12819095707) (lf 12819095707)) (node (lf 141300197728441) (lf 936852084572684348) (lf 141300197728441) (lf 141300197728441)) (lf 1144046262788374758) (lf 3350935)) (node (node (lf 97318121824393) (lf 9372062974519473537064) (lf 97318121824393) (lf 97318121824393)) (node (lf 102157552558725185994768402) (lf 7674638242969750470664) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16712114405) (lf 3375485))) (node (node (node (lf 1368199) (lf 15436677222) (lf 1368199) (lf 1368199)) (node (lf 4094107701) (lf 9372081028500401651824) (lf 4094107701) (lf 4094107701)) (node (lf 794717) (lf 8707655920994969059354) (lf 794717) (lf 794717)) (lf 17114816751)) (node (node (lf 50031738740763) (lf 1080980469002928212) (lf 50031738740763) (lf 50031738740763)) (node (lf 11658630518499585720348) (lf 806234503587856410) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1621361844068057128) (lf 8781641067768174051376) (lf 1621361844068057128) (lf 1621361844068057128)) (lf 3326229)) (node (node (lf 15235080355) (lf 1026915284315570216) (lf 15235080355) (lf 15235080355)) (node (lf 15302459524) (lf 1112518863621029958) (lf 15302459524) (lf 15302459524)) (lf 7584194641) (lf 3211601)) (node (node (lf 163834346553378) (lf 1035951071141085280) (lf 163834346553378) (lf 163834346553378)) (node (lf 1761367) (lf 8117504215927661133832) (lf 1761367) (lf 1761367)) (lf 2023655) (lf 12886147136))) (node (node (node (lf 1155085) (lf 756690509506084892) (lf 1155085) (lf 1155085)) (node (lf 2023609) (lf 846751500763291656) (lf 2023609) (lf 2023609)) (node (lf 15369789603) (lf 8781587012478017601562) (lf 15369789603) (lf 15369789603)) (lf 70926889525345)) (node (node (lf 4093878299) (lf 774711505353768988) (lf 4093878299) (lf 4093878299)) (node (lf 9298023808194401697948) (lf 1112497970618089508) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1639378441600868458) (lf 9445723861019995635772) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3227941)) (node (node (lf 125905692598437) (lf 8855274917277769089064) (lf 125905692598437) (lf 125905692598437)) (node (lf 14027399367) (lf 1112519965682810988) (lf 14027399367) (lf 14027399367)) (lf 141303419347153) (lf 3293533)) (node (node (lf 1062952877763625100) (lf 1035937877538422836) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8255152219) (lf 8707556834106585333772) (lf 8255152219) (lf 8255152219)) (lf 16980599003) (lf 13423050780)))) (node (node (node (node (lf 1204357) (lf 1638572) (lf 1204357) (lf 1204357)) (node (lf 11216124835161333678120) (lf 9298239982621621616704) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 123709890978005) (lf 8781496932788888633356) (lf 123709890978005) (lf 123709890978005)) (lf 114852675792886373586534460)) (node (node (lf 5570256915) (lf 13423181976) (lf 5570256915) (lf 5570256915)) (node (lf 12953526441) (lf 806234502648332300) (lf 12953526441) (lf 12953526441)) (node (lf 1099008066820260004) (lf 8117459195324550135844) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 9482770506747171569856)) (node (node (lf 121508719730843) (lf 900818891990007836) (lf 121508719730843) (lf 121508719730843)) (node (lf 4362592305) (lf 990890336124108848) (lf 4362592305) (lf 4362592305)) (node (lf 69826438291503) (lf 8781713149551467921500) (lf 69826438291503) (lf 69826438291503)) (lf 3522869)) (node (node (lf 8486285992611741450374) (lf 9150593959243499175976) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 184724396580942) (lf 8781343808202534502408) (lf 184724396580942) (lf 184724396580942)) (lf 2056419) (lf 3342703))) (node (node (node (lf 11074117765) (lf 123157785346106) (lf 11074117765) (lf 11074117765)) (node (lf 1080969475564880044) (lf 9150621011627589025888) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 17114554583) (lf 9445804899425009385484) (lf 17114554583) (lf 17114554583)) (lf 9335178535360133824700)) (node (node (lf 14429642899) (lf 1008911879848591424) (lf 14429642899) (lf 14429642899)) (node (lf 1126003273486450842) (lf 990868891822161932) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6913040425) (lf 8781496952580097933360) (lf 6913040425) (lf 6913040425)) (lf 3326217)) (node (node (lf 158333969612828) (lf 8855446047466539712540) (lf 158333969612828) (lf 158333969612828)) (node (lf 9445602264933595545776) (lf 1062952878165819452) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1144045712696983726) (lf 3162439)) (node (node (lf 101716705222793) (lf 1135006073687605300) (lf 101716705222793) (lf 101716705222793)) (node (lf 14430134419) (lf 9445525674049088651272) (lf 14430134419) (lf 14430134419)) (lf 16980549845) (lf 3359103))) (node (node (node (lf 1122313) (lf 125359358771296) (lf 1122313) (lf 1122313)) (node (lf 93091568025198314593337380) (lf 630578722608611336) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8657838161) (lf 7674692296060883664922) (lf 8657838161) (lf 8657838161)) (lf 70927023841401)) (node (node (lf 10404369013426366930962) (lf 1117010365533585494) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 103916399665309) (lf 1112497969947000858) (lf 103916399665309) (lf 103916399665309)) (node (lf 893035) (lf 9445804919216218685488) (lf 893035) (lf 893035)) (lf 3277083)) (node (node (lf 55528894308389) (lf 1135001675372658728) (lf 55528894308389) (lf 55528894308389)) (node (lf 56630687948871) (lf 990906279244038224) (lf 56630687948871) (lf 56630687948871)) (lf 62129722499121) (lf 3342673)) (node (node (lf 130304007577765) (lf 1117018063457157220) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430036119) (lf 8707854069482969071624) (lf 14430036119) (lf 14430036119)) (lf 140754200477940) (lf 15033630816))) (node (node (node (lf 147336437276676) (lf 864776900563173404) (lf 147336437276676) (lf 147336437276676)) (node (lf 1564839) (lf 1112497968739041288) (lf 1564839) (lf 1564839)) (node (lf 1053968771944571042) (lf 9445723842328297963546) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 70926620958785)) (node (node (lf 6241361947) (lf 8486258964412544385052) (lf 6241361947) (lf 6241361947)) (node (lf 4362592315) (lf 1112503468176310308) (lf 4362592315) (lf 4362592315)) (node (lf 139104396091627) (lf 8117504250012521594950) (lf 139104396091627) (lf 139104396091627)) (lf 3162411)) (node (node (lf 8412526040113757855906) (lf 8855301938875533361192) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 114362699792520) (lf 6051162634893771505672) (lf 114362699792520) (lf 114362699792520)) (lf 1153054011731837136) (lf 3162467)) (node (node (lf 7449485359) (lf 8855473085556978401338) (lf 7449485359) (lf 7449485359)) (node (lf 12765696388745191374874) (lf 7674584201973245181964) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 17114816699) (lf 98967321215016)))) (node (node (node (node (lf 1335443) (lf 16107536496) (lf 1335443) (lf 1335443)) (node (lf 97318524526761) (lf 1080989268317175908) (lf 97318524526761) (lf 97318524526761)) (node (lf 139103322218709) (lf 8707754992490189996044) (lf 139103322218709) (lf 139103322218709)) (lf 141304224719069)) (node (node (lf 3557007379) (lf 131952939303024) (lf 3557007379) (lf 3557007379)) (node (lf 16711622825) (lf 846775145632071692) (lf 16711622825) (lf 16711622825)) (node (lf 61029808365639) (lf 8117504231320823922724) (lf 61029808365639) (lf 61029808365639)) (lf 3195139)) (node (node (lf 120958896808090) (lf 900822190524940316) (lf 120958896808090) (lf 120958896808090)) (node (lf 8657575997) (lf 1071955129416925232) (lf 8657575997) (lf 8657575997)) (lf 132507192090855) (lf 3522871)) (node (node (lf 3288670245) (lf 9150611973642008690728) (lf 3288670245) (lf 3288670245)) (node (lf 184725470445649) (lf 7305649318299359805448) (lf 184725470445649) (lf 184725470445649)) (lf 1859763) (lf 3391859))) (node (node (node (lf 1543577607) (lf 13423345728) (lf 1543577607) (lf 1543577607)) (node (lf 483379) (lf 9372081019704308629600) (lf 483379) (lf 483379)) (node (lf 139653010899158) (lf 7674584209669826576410) (lf 139653010899158) (lf 139653010899158)) (lf 115457138711704186634747966)) (node (node (lf 10268885128) (lf 123158725328992) (lf 10268885128) (lf 10268885128)) (node (lf 35738222026781) (lf 1062926485860220940) (lf 35738222026781) (lf 35738222026781)) (node (lf 8121098341) (lf 8707755012281399296048) (lf 8121098341) (lf 8121098341)) (lf 3260685)) (node (node (lf 158336117375006) (lf 8855473069064303984668) (lf 158336117375006) (lf 158336117375006)) (node (lf 581699) (lf 1153057306910392380) (lf 581699) (lf 581699)) (lf 62129856946257) (lf 3342663)) (node (node (lf 828755251310133384) (lf 1008911881190768704) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 696403) (lf 8707709954294892953608) (lf 696403) (lf 696403)) (lf 16443416757) (lf 3473791))) (node (node (node (lf 1188972292462395396) (lf 131956697071716) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1098981675520925874) (lf 693629117391912968) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 15101305041) (lf 9445579727140221845530) (lf 15101305041) (lf 15101305041)) (lf 70927023808625)) (node (node (lf 102814874558611) (lf 1117015863091724384) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115557073053) (lf 1062947928685772826) (lf 106115557073053) (lf 106115557073053)) (node (lf 15906726115) (lf 8781541995173441486908) (lf 15906726115) (lf 15906726115)) (lf 3178785)) (node (node (lf 10773348927598900822020) (lf 9150368779262130241576) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12027736550504384708614) (lf 1071971072536854608) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 70926083956785) (lf 3277145)) (node (node (lf 103915460010125) (lf 1144040760733057126) (lf 103915460010125) (lf 103915460010125)) (node (lf 8120967255) (lf 9445795890026731372552) (lf 8120967255) (lf 8120967255)) (lf 8523849851) (lf 16644243576))) (node (node (node (lf 11543879812) (lf 1116978479696379932) (lf 11543879812) (lf 11543879812)) (node (lf 2023591) (lf 1112503466297262088) (lf 2023591) (lf 2023591)) (node (lf 59930162520101) (lf 7674638258362913259556) (lf 59930162520101) (lf 59930162520101)) (lf 141304359002305)) (node (node (lf 237581) (lf 837764099160358940) (lf 237581) (lf 237581)) (node (lf 8523341871) (lf 1062947929356861476) (lf 8523341871) (lf 8523341871)) (node (lf 139104127639725) (lf 8707854103567829532742) (lf 139104127639725) (lf 139104127639725)) (lf 3309867)) (node (node (lf 8412526040113757855876) (lf 1035937876733116456) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 745539) (lf 7674476113383164837896) (lf 745539) (lf 745539)) (lf 1153054011731607728) (lf 3309929)) (node (node (lf 11142328850567662002214) (lf 9298113881832055013440) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14832853147) (lf 9445471633052583362572) (lf 14832853147) (lf 14832853147)) (lf 68727732019293) (lf 116559507521576))))))
set_option maxRecDepth 524288 in
private def p32091 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38fe1be8c65171e13bc024878301121eb40f88e3d8e12086a718c31b06fa38c42778bc90092022470ec1f11c3a086c71dc6f70f561c1a718c31b1c6138e63d687689c6b1db4098812706fa0dec71a84ef18ca0c6c0778e230e121eb43698d8e9c6f0a9c41d4e35824e1e0c3d686e11c670c6c08081369c631e0c3d686e11c03116409e4def88f20d4a3b6c38d1bde0df47008ce119ba337c2778e0f0f0e336c3c9876d06f6114c717c103082138b602683d89ab707c46ad4e2b8ba20f62714c1a700b9389600a80869c030e346f7837d06f637f47008bc91c2613bc7148bc69c4311641cf4e019c420df47008e2509dd380667f84531c01389618d8e249c03380467f4e2988a60424713c7871aae1042710c31b071a37bc106837d07f2389c6848d07067213bc3c187ad0e121d3c10d81f1011a006c1c484e51c422d543288dab056627cc07382a718d1389e18d837d1c22192468284ef1c4b1e0c3d687091c47069c10e4e218886387e224839e9c3b0df40f88e1b854e073270cc3f90885385e3d687091c2b086c0f8808a9c272f2c5e68e0f87f219247074e1187f2383e23084429c1b04242084def86fa37bc27787830f5a1d3c7034de5804a37926f7ccdd063a37bc32a820d0672382e22e88409c1333741068c1f1be61eb4384821b043a07c40cc808d0036005400e8049179200940ce807319321b043b9872b1c1203a408880f919fe18e46324e0985a609340f681749c0f115c1cf4df39be637f602480869bdf337432a820d0892380467f8dfd06721e246f78773183e1b04702c10500e9380666e810f1c01380e20280e09c030dec2088dff8eda1e4c3a9839e9bfb11241be84ef19ba195410683391bde307c0828dfb80ea37e63618df78e5e1d5c1cf4def863a0df46fa807d006200dc6f74df58846211a6f9c6bb0f060df42778bc9183e37c601280729bdf0c9422e855f1bce1eb43c184ef179232640ce8ded873e37ae10e8de99b7e1d526f3c74f073d37961be8dce9bc717442e684469bc317442e6843e9bbf09cc2cf84aa9bbb01c435c86bb0f561eb436886af01a6001c02e4ddb840a02226ecc24d02f5375e012805c9b2303b46c88dba8daf1e4c36b4dd58d721eac3688dd3854e03526e8c19f1ac1373e6e280729b9b13bc6e5cd2700e937266d8876e9b8f092c12480209b8b349c2774dc38ee61e242774d5f804a069c6af4dc18bfa13ba6dfc7730e1d36f63ab8771072e0dec2074dbb805603fc0384db980da01ac14e80c09b6f00d41a74db588a60e7a6d9c02b00ee349c2764db18ee61e221a8c03b06a136be14e80c49b5b0e1c2204dab8a420e2228ac5df0b8a196428a863e9b530914149825e8563091c1584da78ad20ea26d2c1451a49368e0398da18d761eb4357805a8e971d2c1c24d9f872e3676361872f0ead0ac618582b09b371e9c358498d8b9626322eec5cb0bb936661dd84269b2f1eb43c14d95860e1a0c19d4d93815e03023dcc10718990abe11f82ae8f6f1ee43db4d918d721eac3688d8f8126034a6c6cd290d71362e1d883d89b1300ac03847338e661cd43da47158f521c52390c7b90e4117662e585d89b0f157c2aa85491a21361618885309aff16d46bf471d84ca1c7436e4717821e2fb2354c6a90e2d35e62e78d789b07141431a4263848a098a6c0c50302f535fe28086309afb1aec6bdc7ad0dc11e762e585b3052a1762355c6ab0f3a16126bcc46b09591c4e3d987128e331aac38c82649aef064c29284ae9aeb16f4130425d848a0972130c24504c135ce26b84ee9ae317ac3294d6f91420f8444c41978296065a6b6c7930d9518e61ff80e084b7091412d46358c72162431a4d6b8b9616bc46b4d698b2e125a4c4c24705610a7e2e5829e92f716dc31b49798b96262219ec5cf031e11cc25540c78b1216641e640bf818e09b405f4339867a09a419c497392f625cc3308978853f0a7c2d885da949b2854525865d14991dfe01c807c86670a740e0432b86660cac14146a58d4a1dfa6b3c1e3132300dc03f498d85361772381c039069d07fe0ff82650e061c763d4871c8f37172c3cd47bf807201fa3cdc29f0bb91c160ea807e8c87171417f864303fe1efc3cd87048387062c25741bd837a09ac0e148d7853e176a464c8c911a2235c1ed88de93170a842ee49898542176a4c3c8d51322265c1ed898a91ab23544c683dd131123561ef83e1130d232646488d507ba232a464c3df07c223226b2c19308d612aa6b1c5af0bad35860168d5f80e608646aec6bb0f5a1c2215ac087011201b403580b9061e0a7415a473f8f561bda353c6a70e7d356e0d382189ab31afc6abc7930ed935561d985a29aa700a40d1805c9aa31a9437f4d4f89ba0e226a6c57307511bce3b986f29a9710042d14d498aca13742854d478f5a1be26a2c405071134960168d2500e5350e021805c9a8313640fb81ca9a7f0a740dd4d3d8f661e7a39bc7ab0e6d34ee3768d398f5a1aba69bc54109d934d626b84ec9a67099438887b90e3134c60d9806c9a5f1bdc3d586b89a5b15941d34d2b893a2732694c7ab0da1349e3c487730d8134960ae86bd0ddf1e9c3774d23890613b215ac5cf03160a0a0b8c30d0bee0ad20b2c16502e20082690c2990181347e68f8a470982269268fc4b3096e26aa68ec18b095505b614382bd064d058e0b1816d0041) (ReplayFast.packedGroup 6 0x86c38487ad0d763812326c76d0c9a39f43658ea51a06118c6834d038d961db43268ea51cfa18342318d029d570a6419a827901853a963b6864d0d960e9475283751d362f22754c0a31d4f1abc363c7ad0d8d3a9630683751d362f1a031c31b00c53a8e3d386b11bed3a8609881209d3f0dd46db4e9d84f20cd274dc31b034e018e01380631d33087474bc6b10f4e1c2a74ac3cb07923a02749c6bf1c6a0502748c0770d7a366c0314e8f80760d4a745c127011539fe21383cb1ceb0f2474346479bc611041ec80b70c8d39c621f85d101720f62323cde30882110c1ec864704ea02ec2d1838908ea0082364c7a70d9138b604980d6915322a456bc2c511611936365845f07f21db42fe84270c9a22dc093842b022a03a456b8c6518d30c6c6844ad78d96117c1fc876d0bfa109c32683a5116e04cc09383a908560454074820d0c0a31a4289831b07920dd405f85791a122b5c3e783d90d0610fa70ec189041537de0138062916f378c22088b7010d19363b685fd0d96117c1fc8427085603a43268c1f063601d436087730e1e086c0f88e6d169e0fe422f8441011a22de1d88e2c8c9b1db42fe86cb08be0fe42158e6d0eda1814365845f0bfa0fe421580e9084e08341be844108860c6c6fe864d18462f3403a86c10ee61e2438784ed0436087423c81f1033206740468e75193919361fc8de3041a383c32688b69697006c07382b3848e0aca45bc3b107b209f4026820b01191b2e3b685fd1ce21b2c67c8e7b0c0a22da36fc7ab0dbd22de67e846107f210ac18d811518c203a421383bb116e2d2c0938d0896970454630809301d237f45e2802701461b243d3870b1ccd22de67e846107f210ac08a8cfb1c1e049c0998c688d971db436588b7024e04c45a58cff18ca0c6c22981091c3a39dc71f86e717921dcc3878e229697183463180ef08b237da45bc76d0d9639f445b8cff0636114c0848e7f1b6922de1c6860d1a02340c324831b116e318c202844302023a2a45bc31b071a3404324820d01de3a2c221844508022d2c1ec845904da09e40598335116d3a36024803100d937de73b8df70dd13a2e2248e89873e39fe0a08e798eae374e39786e88d970e343b685fd06f61b2c0938131026631a43028c6508ba03bc73b86e10f5a1b4c6e94c699cfe3a1473c8c689d0f3a041c44e8587f2118432484271d0710fc6c5c5d11b153a0627284e30b4539fe6338e798636384e0778d099c821b443d586df026d1b2e1fc8e710d960454070801700f91b2e3b685fd1ce21b2c302831d1a123192365c3f9041a1b2c707833906360404709811501c224b400d83890a460232709cc691a13387404546cb871a37f470983f91a12118418d842b084e03a408a83bb18ce024c01380a30d921b2c3d387930e161acc10d81f1011a00f402d4e718eda39c473c8e7a9cfb18143038cfe9cf733e43068cf69cf31db47388e7906f60c6c0828e050d821ae435d87730f561eb438786d10dc2086c0f8808b024e04c473b84531ba6318a73ccc1f0c1a307273bc31b027939d600a801d03da05e2739c1f1039939c67388c1b1c0a041418d86c10d761dcc3d6870f0dc2086c0f8808b024e04da738c20d071a04047398c1f1a0a0c6c70286bb0f5a1b847388e6f08ba049c09e4e738eda1814738c101071a1db42fe8e710636381436086bb0ee61eb438786e1043607c4700808a9ce30fe46118c2108c2383c736842a9cdf383c19c81ed102939b6098811a9cd70ce40f689009cd307b44e24e6783ee086a732c0271cc7024c0504e6186ea0e9272fc5230711397632485329cb715a472cc1ed120d395e20e83889cab16b431b45f18be20aca4b8c03100f91c9e3d6872692d325c415e89689ca7009c02f4e1b85320cd237bc2a71c360b4437b87ab0e4939461bd87810f121eac3b986d10d82034c00180769c370df470d4e4f8e7e1e02726ce410db613bc397878a9c97009c02d4dc383da207a6adc07d010200dc0f4476d9b861db40748d5b00fa00540758087026231526f9c0ef18c1356e080876d9be633741be84ef0f021eac37b876d18aa04c420280870116006c0f880e7054a07323b6c37d1be6337427787830f5a1c243c087ab0dee1b443b68cd906f6356c6708325043607c404581271b1d356e1bd8463075215a466f8d5b024e034c70bc00d1a81356e6fe808b1ab62ee26f9c37d1c2e049c09a81310636392c6f98c649c970c6c1068989054e20d441d883d0d120ce2724c3bb0825385e18d837d1c92385c2778b4d18ca1014043808b0036039c1c483090bf20aca724c08b03e2086c38487ad0e4e391270bce170f05382623183a89b87370c08080ff181d370e1be8dc319ba37346074dc386fa0c6c6e181271c12307c6f9c4ef1be61e0a704c31b00ea1aec6f9c7ad0dc204da6e1c31b06fa37cc72487ad0e12086c0f8808d0036370c5f48c1f080a039c27782a50f0e0b443c987289b8737cc3d68709043607c4046804906fa01d470486c11b862f22724c37d1be61eb4384831b043607c404680491c922df46e68bc89c930df47048c1f09de1e1c3c98e478e52391615382d09c1337947044e318e5e1b0a700c1271c011db63b681271c6233740988c5506fa13bc3c087ab0da2390e0758e4186f6363a71fc049011138d63c986e49c6338d43b6812702620c6c71f80ef1c61)) (q (ReplayFast.packedGroup 6 0xf643d5843f0d8a1a0c0b88ad70149393602181a71ca5385622f83f9024e0e3c0988e151866391e66d8c789c2b0e3c1be8e290bfa13bc70a878717e21e4c18d8e469c53046c2154d718c9a35c41c78dfd011607c47148e9b17b93466302860d1a3138a6712837d09de1e0c3d687091c4f0c6c10d4e258c1a3a6c5ec4d7180c219f61fc8de308be110c1d4808b116e0c44213867d1ae138561be8dcc8def1aec3d686af1c511ac637b8ad886af0ec42d140618c9a0e2c1ab838f19ca0df4030810319c61ac42fe84ef0f061eb43848e2519ce383c67483251c291ac61c5838f19ce39f467483250d6238960988e248d630e2c0748dfd1776010c358808d003618e4712c0eb18ad18f60e58097800a016a030c0970c9a0d5c31e81311c4a0e2c6718ce500c22eec018879f823e01f2030c043034e018435780390f5a1e7a712c3570c9a0e2c31e813118ae049c672837d1c4a17f47264e258c9a0e2c1ab863d0262315c0998127071e339c7428ce90dff0c94684463d8c9a0e2c1ab8ce50c7a1bfc6714e139c4e13ba486c1a71a851bfe1c58dfd17761bfc04580430d630df40f8821b0e121c2c3d687a70df21ac40e580051c511bfe1c58dfd1776010c37f81f1041e023400a879f0f5a1abc030479f889e3aca37fc38b1bfa2eec02181a704321c2c3d386b100c118f61c58dfd1776010c1c78ce707f2383c67483251d5a112476340978c9a0e2c1ab8c1101fe19341c58357182233941c78ce716562cbc106837d06f601d436086b90ee61eac3c486d109de13b42d386ff024e04c462b80d301aa025c2f2879f19c604843018ce90c9207b4486863d0f761ecc23d870e8f3f0df403a86c10ee61e2427785fd0d761eb43708b31165a0fe473e8ce9064a04f42248e7e8e1f1e7c2c246ff86fa33943c484ed08f21bfc387820d011607c410c81ed0332072c0a18145191638940bc4a1386f63b0a1abc64d0716284c1ab8ed3026231b418d8d0b02120a9c1c58e131c7e2f440d38ece9da70e2c6fe8e9b17a13b3e1be837b043a1c243d686d30df23b3676780d69c270df40f8821b0e12351c0e64a1386ae1934509838b0262384c711c0ef021231aa709ca130262049c1c5837d1c4613bc3c187ad0dc2384a765c2a71721388e18d837b0c1a31ac50280d50da21eac383821b043a07c40d38e3f179d284e080831b06fa284c2028e2309de1e0c3c387ad0f261c24394821b05a23b260f882a51d17023400d80e6942737f418d838b06fa284c711cdfd0716183474d8bce942713bc3c187870f5a1e4c384872914260b4262ac2a718e1284e18d82a71c462e42502c2a718d524a600e817886af193462a844906360d5c080838b1d922f446fe812702623b2c63643578202193462a8ecd041a0ce418d83f9071e0e2c7458ed3024e04c42198a05125a24a41c483570a3e24aa502c4490716108c76a8605142e28141c483570a3e284a76acecb18e13b4e10683391bfa0c6c768c0bf0f9d3b3e00681ce9d9b118462a4ecb9c821b7e36886df02753b260218ec782821b943c986b31c953b160778bea9d1734542be8605125a108c50b4e3383e23a2a62ac64d18aa38cc18d838b071e34441fc837b1d5a049c0988c6d01de3afc2fe82a71d870b4406a8d290e493afe1c5838f1a222d6c5ac8e7e9d5b110c722c08b0a5a0e22719c3f906fa0c6c5b384ef0f061eb437087091c6638525b3c38f071617f43028b671a2a2d9473f4c558c9a0e3c1c58c551a22383c18d8127026231b40778e7d0bfa375672086d10f561c947224cdb81de0dec6ea8e0498ab193462a837d09de1e0c3d687090dc20e3c1c58cdb1c1e38ce0938e329c270c6c09b4cdb8636086c0f8808b024e04c47098c6e98ab31542fe8cdb0c9939b623c84ec99b70e3c1c583f91cfa10ac21380e9022a0c6c323cc6f07f23424093803907960f243234c558c9a17f41c7838b07f210ac73e8c290636381436087730e1e086c0f88e6d011526fe3248eac8edb1e4c359464d937e193466e876d18aa336c3018ce11d7e303c66d846302060e9401c83751772069c69cc44f1bee34e47594ec18786103a75fc37d020e01d436087730f1213b4361872f0ee211e41bd8483191200ec1a983bb089e103a6dcc0af1b713af61928ebb90860e8441f4c558c9a1db42fe8cdd18aa26fa75bc1a71bed315622f83f90856109c0748eb7022a0e9462a88b70126049c72086d10f561b141dd83751772009c0514eb788be0fe421580e906fa303c03a86c10d761dcc3d687890dc213b475b8ce11d730c9422d81409d6f117c1fc842708560f2c1e4811b090604c4644803b0c8d3ad62078e0b9c721d3a4dfce0b0c9a336466e89bf19b6114c01c81031d661eb43a78db49d670df41bd87830ed213b42078eb188f20eec1a94eaf8f061eb43a74ead8d321a4c14d8335026a082422183870a65382e3268cd9137e303c66d8dfb88a6041c6fd49bf8c9a33641c68cdf19ba1db42fe820d06fa0fe44df8e0b089211846708339064a210c01c8dab1c0e1d3c3a887570f5a1e9c39787830eba1ba4276813f08f2049c1a9844707763a961e783e29c17083473e8ce106720c9470549bf8c9a08344df846119c20ce419285811cd126fe3268cd9071a337c3b685fd1cfa338466c820d06720c9422e81ed137d39f670781331d09340e2318da68d97) (ReplayFast.packedGroup 6 0xde404685330a6a00f41c38499088e0f3c0a0835f0d4e1ba231ec38b06fa1be4306863d17a11be61c5837d179e18f602181410dc21b943d687930df21acc31e4cdb8dca1db402d4c5d86f6113c59a47699af61da259ac411166a1da23c1cc5d0aaa1e0a62ecc7118aa284a5f3cd871a29191e1c7838b08c20fe4213842b022a191a59ac7ad16671b840a047839baa31b2326cc610636375214ec29d19f2157c683429d8aaa155c67e4217842e33e41c68d04842f15042ab8cfa82e30a74074817100c219341c7820d1ab603a44fd8783042e271a4fdc40502623aca10bc3f908be10a4681842b075216dc4e186310266085a3c1c0e9182e1e0c07683f908be10a462e8131116d271e4e38be701e2304a4e3c0ed020e31623c1cc17020e33b238bc6af1d6d1b46357867d8f5a1aea14ec0610e2e19340b8867d0da2340c10683390f06271c1d0829d19e60c9441f429d8f060e84368820d1a060ce431a89fb009237f40188e3f00da01ac09a8133040e0a745998b35064a180c7124b35967a2cfc1414b3396662cd414149fb99b634e45e183250c0627ea69cc20d034e205c3fe87031a3305bc0de4cdb9d7a33ba4e3c0610c9a05c438b867d0da208346ad8d71138304c408f4783841a1b4468183390c6a1e0c679832510851e0e1d3820d067227041ba87829383015c39447839786271c5de4729817e1f72368c38f19da33c410686d108c60ce467a86350dff0c9430188468da30e941ba8bc1034e00e469c467d80c21c5c0b8864d041a0fe422f83a90cfa356c68189c3022a049c0998dab087e362c21385fd0e521b4467986ff18b51b461be84ef0f021e0c3d587ad0da21abc7268e41171919f6030845f074a05c4326838f0cfa049c0988c5d1c821b443d586ad0f120dd45e047898086392a38bc9c102e20184326820d0e2e1e246098c151a320ce431a8c19064a180c66d4d1988c634624e3c3250c06285a3c4c64d00c205c44e08717041a1e246758dc30ad20ce4679832508aa3aec42047898c9a01840b889c10e2e340c4e38dc307420df403a86c10d761dcc3d687890d5e13b423c84831b9a36dc1a7803b1739271e1d2837d00ea1b0435d87730f5a1e2435784ef1b9a0dd44e34d199cb63a8468c4e5380760d3a6e6c0251219271e5e1860317791c5e1c7837d19e2305c67680750d821aec3b987ad0f121abc277860319ea118c38b49c182e20184326820d08be3b1c681833913823734679832508b621024e0c3f900c2117c1d489c102660834681833902e22a8460c83251cbe36ac044843f009e362c4e384270c6216b46844dcd87f2018422f864d02e23b1c1d489c102620df472985fd1b993b1e1c78c1700ea1aec3d686af0e2f1c5c7308bc08e2f010c38b4ec387f210a2759c0e11d5b006c0434ddd8c1a13ba6e1c20d1b8526c60398d5d043926b60128ddc933326b44cc866113613a6e1e180a29d0b110c188820a9d07357410d4e6b88f205ea325c64b041214ca70ac31b1c29396602186f7804a1bdc0394717804a016a0b8c10102e1193e08280ef0e2d085e3278e8282e301840b8820d1a060ce472c82169c270df41bd860d1c25396618d8eba842f085c03081711a06083419c8d71026a04c472c831b1a0618d44c48e6b108e181c70a8c729cd70c6c70a8c7a9cb308340308171042e35c46818635067204c409a831b1a06262472c8605108d396618d8e591cd318344234e59863631dc70ac2a7106935c61d4808b1382021c2938401009a38ac22249c78b2e13942568536842f018422f83f902e208341d485690672270409381310266085c18d83891b56139421f8d8b084e18c42d689c71a13212442086611089271e6848c7a842f05c410b83f900c2117c1d489c1026608342b4837d0636397c0448015003a01fc1c48dab09ca10fc0f48d8b084e17f43188d7f09de16e40bd878303321eb4384821c9383022c2938442924b11542084217938205c418d8061041a085c09881211cb639aa10bc20d1ae20ce410b89251cd2270e72f808a842f083410b4925880a048449683a11249085e68c8339042e101409087ec842f085c22149c19c2a018422f83f9063605c410681311c8e0ce47348e5303da0e24272851f0c6235fc4e185ad138212d44e34e5387f238a2723c45f1b4d3856030845f07f20c6c0b8820d1c1e110c19c82169ae3118c68cc6490ad2110c20281211cb1336e0f689c88e53012472f8088842f07b46d589c482e30184326838f1ae2049c0b887290262085a394c38f19b6083418d8d19026238543944d19871e118c19c86351a32389650b83a113f51ca618d837d074a389427787870f261ca41688375054e2e5a712c3a506ea389270ac0571c4a0df427787830f5a1c2471381f1011200543cf4cdb824e336c61981311c8d336e093813106fa336c30684ef0f021e243d587730da21b0403a8e4117e1336e6178cdb18e905c63268d71024e0e3c0988171042f31a463c417180c219346b88e15026604c409a8127071e08341be831b1d3605c427787810f061eac3d686d10e12394c02480311c7e07c410b819900d20304135820a9ca739045cb41718c9a0e3c0308d71024e04c422f83a91d3604cc106857908be0ea41fc85fd084e0c6c1d2837502e12b5e36880a30f561b120b8c3bb07f22a245468b97017e390404983c90da2))) (q (q (ReplayFast.packedGroup 6 0x3c22786c489091e0d141c9842d1e1713ec1c44f099bee1ad46df8f0783ee0862782c4070b453c0e36880729e03189c77fc39307113bf60218efb804a04343724edb89ba075c76d4a0580762812759c0351d653be60fb838f09b2151c24e851b0f1e1e446a3873b1a823bde004835c9deb18842844ef386e2124c6db4ef1805a051403b8d2f1a813bbe1488eed8b7e097a775c1dd0f7d3ba601d849306a53b9e2f785a29dcb19ec3194ee383e20862770c1bd0fe93b7e75186bc9dbb137476dc5670a153b66018807e9b5316fc6d44a058926281276bc3f101ad3b5671880709da71a8436a80d09d9f123c28785b706a53b1e2db86329d8b0eec0514ebf8e6e1ab275ec3b501393ace1b8804b00d53ac638980a3014216ac12b4e858c9210fa73dcdb10d4539be0498e5f81ee034a72dc5fd09e139560cc82189c9b05140e5409f813e0562720c69d0d5a0172712c5bb092d37d601781611d6202a26f9c04b0041377e04e80209bab180c2aa84ee9b871d743b5472f8e5e072a3dec0e90efd1cbe380874a8c83190439787bc9b430e1c2974d8780a207c40464d7b829600826bbc4ef1ae30e0c2084d65891a12542d14d638b5e11ac24b4c5d806a012c62e4d5b821a01d24f0c3f11c591ece24e835c8f630d743d6c51b0f2a1cf23d5c033036601a23d4c02500e11e9e0288dda8f4b081404547a18b021e82399c7330c211e8e028808c8f4317544f047938cfa36ea3c6c5f7061a0aca3bec1ed0fcd1dee0938e0e835f06bc0db82828ef301440434775807605e23adc00903950ad602482b48e6b0e2c1cc46418b8a190231fc5c50c7d0d6619f835886bf0cfc1af435d867e0d7212bc23d04ad0d6e19f835a82db0bdc0b645f1848e17c2391c7350e451cbe3d4875a8e5b1cbc39647018e5e1c0237ac72f0de91b6e39786da8d9f1cbc36744698f5a11a21d7c7ad075d1d063d6874080271eb400946ed8f5a1bb23a3c7750e8d1c3e3d9870e8ee71ecc3d8472b8ee61caa3afc7930ebd1d663d387588e8b1e9c3a246a18f4e1a823bbc7a70ef91d763d3875c8e771e9c39d47498f561d2234fc7ab0d3d1a763d5869c8ecb1eac3c645858f4a16123b1c7a30b091d6e3d0858488d31de423447598ef611a23a4c77708d10fde3b283f68e8f1d8c1fb43af8eb20eba3a2c75b075d0e163a383848e871d141c247418e860e1238dc74907091a7e3a0838484cb1c6c13240138d3e004a351c6a300251a8635080128d3b1a74009468d8d1a263228ac2ff0a2934f62e78d769317172c4c54d398b96358a46bc5cb11ad34762e78d648387173c0e142b9848e0ae215bc247056d194e2e686528bb7172c2ed45d78b96175a04ec24b0139097e122825e895b173c25644b18b9e12c2254c5cf095133b62e78d1c8957173c25544af8b9e12ba0a8c24902a1336e2ca8dde98d30eec2144c5d86e201b25f3c5d5099d2d9e01d83cb169712541a9439387fa0e4a59ac5d510cd284e10082828f2b1dcc3ca4a0586ee0d3a4dfc4790f07135c6d946bb8f5a1aec03946f98d7201da263c49d098d1ade39786b68d871b0c397875707311ba62128e7e8dcb368403846df88ca0ea2358c0431bad085e227814082ff010c02d4171842e05fc0b8855119c91a9e13285851a7a1c6a0bfc1710716155c66e417783da00660bf801902ed1936027820701110e4e1fd85a286f3003406b429d8012016210bc10102e2085c14e838b071e2f9c18d820d06720e4c1bc83d90636083419c864d026227ec08a8e6e8c9b0c6c1fc87ed1bea110c093878286f30e2c1c78be70636083419c837907b318d4423437986360de409381310f050e4e0b88217053a0e2c1c78be7041a0ce437c86e907f20e4c32681310116021c2238de3041201341ec8599169519361c5838f17ce1be437483f9063621241c4865909ca2d9462a82b710690e4e1c586f90dd20fe41c78be706f210d42fe8b671d7d0de61fc8e44842f0e4c358821701d227ec71142178d620e4c1bd8379024e04c410b844906361a9c372864c8d4f0c6c1bd86a7054e1b7c06a46a798d61834636421787261ac410b8379024e04c410681710a7226fc2fe831b0c9a113c08f87f08c9b31ac5028a1286f319340b882170c921ac41c98b35089237f429c831b18ba0de43534c5d9cf6317467b4b35810e00543248443080a1e7a326c393041a193210bc6b1072605c410b838f1a1a3444306831b02123172358c55d02e119360f681250fcd0e4e08083928c8f041476243938726191c7078127041a05c429c8461137e17f409886490c9a04d4676831b07f210fc2e88133166a07a401b8c69009238fc0f882070d620a0c0da806905320a8434d4c6998d22e44021802719b604da683c1cd1aa21b62676c20d03da0c6c59ac815066a0a643e346478c9a0e3c1c9864701d203bc4fd8c6e8c8f0e3c18d8b35024e04c46378dd5071e2cd40988c6f024e0c6c2fe8647071e0dec6c88c288e3f099439a871e966b11841fc820d0116021c0278e848c9b0e4c23081710a72083410b8e0f137e049c09885fd1be619321c9c46102e20e2c2ab8393042e383c09a81311312319415388368edb1a6472a869a8df3181c3068d128dd3342c2aa8d0e8dcb04f43b484108da71eb436946a786f62cd41c58bcf0df208440a08df70c7b1db4372437986360de40f8863c86f3) (ReplayFast.packedGroup 6 0x18842134f5189263d427e0c6af0d5a1bb439b815d09660d727ddc14502b93ec61c580251f621aec7dd4fbf8e761d4278bc4dd0ace08143268f170a153eee02186af0e723eea7dece0b08293eee1ae84bb0d613ee626b8fb789da3abc39a4fb5804a3ece2768d2700e53ec601287351f5f36740394fad87e21d02799c0271e653eae1cc87938f261d3a7d4c46b06d13e9e230842a9f4b351c6a04c1189ba14ca0b8cc110f7a05c27cfc1a31f3d3e8e0f88f5c9f430ddc3814f9183ee3e427cfc02909063cdc7cecd3b02b93e4626b874b0db61c047c84f9b85fa07fa7ccca131f2f04cc0434f9588d6168a7c9c6d31a8e3e467ab80d29f1f100c2008ce49f1b06340a847438e761d0a7c5c4d70e813e0e09a8dfc9ed7135c0e54f698062081a7abc00d039536e630184550829339e13e820a99c73dac31c4cd998ae028a658c42b085216dc2f685a298af001c02d4bbb8bf23dfa2fbc5f7061a194a103c11500f905c66088039040e05c403e8b2f9eee047a595c1dd00fd1c7609381388dfb0ec41e6417182e201445dd8027040e338c6088039017e0f0c22786fd196236e40d3811f1bee1abc35986c70ebe028c09883e3011e02341e78021031a0db423984ab0a56351231ec63d0271128606384e682e305c45dd44078812101c672428d82621014043808b0712006c1018f6901cd05c666c8043004e081c6718b2b165e016c35786ad0d661b1c39b8e350ebe05c4673838f06b60d7425083c3089e085c1f483d3014604e417d828d01261c740964171804e3364021805b040e338c62b813102e13396244848f0b4505c63d28cb10d5a1cdc3578d9719b210146a284d109ba33940b88dd506b633a4762c3cf0c92111a62bc02700b61abc363820719c6315c0498e9a9663010c01387b31d7e016a596cd570709081e6088039165a081c59882b580960ad2598cc111ef22cc26dcccb1182200e403d8bbb004e069c6fb886f0d5e06f4363816302de023c76283529663315c0498bbb004e081c05f80510dfa32c40d38df70d5e1ad436386a501462cc4645c1bd0f892cc6608803907760d4c23c849319ca154426784c90baa0f8424c8ce906da11841ea83d7110e02740b246fd982200e4382807f0112322c0ee8205043e088c0d18ce519ce14ec446420798223e0c7c58cd90dfa081a3accdb900d5081e608803900fe37f471f830f00fa01246588b2d16620fe409983891df2339c26e82070a5a148c67281e9050615445b381b51d0201a41e489791a420d4c0b48021076e10fc211846119d2175452646fd81260cfc608803916562cbc382807f191607740178ce5028a135c6fe8e3f024e08147ab8ce70df61bf436486a10dae028c0508047008a03441e283bf04a23cc4241849d0eb13e2e6088f83177633640138c110072024c0bf86af0d8e028c1dd8f8786ee0d327c1cc571ef304543bf4f5b8e761b52786c0390e090ad61b88367056a0da2608cc1101fe3c327a2c4791a4934de2698d369e1b3de462b811b1e1a3d6c01a809318223d14016834d0776028c36486bd1f0d3c360498c111e8a00b47868f8319c53e267c0840e9e1b3c347c3cdbb18213c367ad8035012630447a2802d02a62cb459886bd0d92028c1dd83f906a610b41c48f0d08da3e162da84969d4b3a941b64a13810e284c0444f8387e20f0c227840f01463e0636787709eff0c241594f7d8d721cdc3608d510f6600246a04f459e8a322a3d5c0490f553dee09981350505284e1878a129a6300cc0248d309ee70edc7154f6f824e021a7a2cc1100563dbc6088ce3020e01c435f8d571c6a1af4364844f0786103c09c83eb07e2049c7a28c569edf304407f8c1100563dcc7b78f799eb63dde0248f758262021a7b9c07118213dc60f880889edf1af43648c571eb62d9c019811b0126028c1dd83f9085210b41a9838908c217b424986309b1319f46c44f5b98222eec0128f5b19c6041c22780710d7a1afc6cd8e3502fe04e466c8f6d824e1de27b5c12f071203947b4c5f905653d9e1fc84269eb7304407f8bbb18223d6c7b2c1a31bee3d8e357867d0f513d76093808c9eb730446458f5b19b22eec7ae83ff07120ffc6458b670076009407f87a90d821af46d88d9b0d92016c00380a307760d4c7b1809b07730f541dc4f6389a2124c6728479165a2cc47408ce71ec314ec2764f5d9822315c0768bbb004a024c08d8f5d1ebf0eec05186c90d7a1ea27aecb6700762cb45988353092612341c98389085210b423085ed0c613d6e5dd8f59804a3cd679a817e8e470abc39185849eaf07c41028ce71eab13640e54f53809a013c14147b3871e1eca7a8c1d700313d3e79183889e8b30446718107024a3d127a6c01d02f53d2e26b81cf1a5e01d27a4c44708823d1e32484669e8b03840478e9a9e8701541414f418126028a79fc0bf0fa13cf604780e69e7713746a245f1885a039418585f09e73124c76d4f378346350a79ac7930d5d3cce6cd805a9e630aac15686a69e5f078c01b807a9e5b01c4795cd6d0d7d3ca636486d49b4b067c6d24f278932132277fcf23029a3bfa792c38f093a0d62791c4e11e43137c2d14f1f8b7a098a78ec3ff07113c6e0868ef09e330e4c2d184e107113c5e6bc85309e2b1374789c3f907113c460de87fc9e1f124c7294dd7852a097a368cdf10da2375a784c1a70a8e)) (q (ReplayFast.packedGroup 6 0x3b54836801506d2353c1c48ced09fa252a1cec3c91dd2324c0d183fb1a9e0e2467a838d0a8a438427d8427089241341ce50e1a0a23eac60c50df806a0dc41a650dd86de0e8a86dcd3b02b143661dd9022a1af0dbc3d98ce09ec3134c7b04d25828a349286ac54f0e69434e2b68375074d35ee02a8d7a938f1794308464f8c9e271a868c6f30d45433e2d282569cf7135c0a28e7b09d9420e2d685d68e270c2415c43798e26095a0e4c73f1a5207340e4838306f136361f890831b1a01d24d9c56713650a562d982950bb5097614a85b304b9433631081eca1973abc27750c9861226221b1c62d0a1902ee05d83631b15431e2a5839ea18b2104346885aa18708746ae8074a1830b7c19c50bf806609640da8174a17b046485450bb828a3502315c62b0b4542d61fc90b4a17303b40384719807e1c6285bc051004142d622f8442a15300dc85450b39d023c4a858c453073542be18a82eca15b00dc0ef807e81af0fc415380d7001a0352855c31b0212085a854c1df00f5429e0818138a00b136480250a59b361d447104f3380863ccc39a425b8526096a851c459213142860a282190e1236fc6a3875503960df41cc509f89b2051428d8797039542761028e3ea137024c36380a09c17382c20850998f260e7a4bfc49d12fd425e3ae8750a12b214c4c587d0925300544945093803a0cf41b44f3780523cda848c38f20d11eb61c787ad20d1423e22d885a942328443338a368f2f1c043cb508d86e6012c1b4508b8742216a844c46b0951421e02f8ea701413ebe7d783989e673f1402e4d438e6a1b66799875085f30be40ff438180860dfe6a18ebf0f65003e1bf800f0702035c15386d9210b35440e740d7854e03f406b4e77821239da841c0fb01a542062088d5900e91246248848b0b45404e8098d5aa0ff0a4c061507d871a14fc1cd507b8aba0e7a83cc38d073141de26b82a7070a1c6c36b8d5101ae00348085075863608723acc0490eb237f272fc3f11cbd0356694873f01aa38cc0e4507389ea13f44a950718aae135c837c39b1d5e13b2836c36f069541ae1c384f7085941a6021835ca0cf117c1d24ed586de0d323b8c4111daa1dc2832c4630ade0e8a831c1bd129541862db83cca0bf1164826839ea0bb023415281f103a1416e3118510a0b30cb40d8823a9f870fe42308fc29e8715746af405380a63d0a82bc02b00e2367439a50558262039a829c559073d24861538920a0a300e41a9471980821c623a9ce350ea60e5a6cfcd9f00e1413e07f8101182921ce1298872a09b3f146fb504980a20d9a7a6cebf1bed385600a8f4c995b0e342a5839898f70e2c418c459072d007e00f817a905f16e42da8c7b0b5a32b43fb8831098620ba656c61f0c4e18ac679825316ce32b263dc62b0c4e187c2dc85b70b6a16248248c7b00620d4a63dcbdf004e33cc0808e150d5e19f43638c7aa09318ac30f8627186a41245ef802519e6042c03886bd2097366c70a50498b6e16d4823c03506a540ce18d88769c2b06646fb4c7b99e601c461a903304a632b4786803719aa01f408a833918f60adc70a50338fd2028408a809318f527260858076883f107c2db862e936b046403d42c99aca3a3a15fc2c9057e23f415e8900857f0b2415f82c3136926e68198983097225fa4d9c1d71ff91eee049802b0f76035a164c8ff13660b244dc49bd84a62b924dbd047139226dc15e89bca08f411c4dc82c51369411e16082cb136502c60d381a315cd02b605880ad004141162928368a0871b5c3a94821833e094c0b048198ac63ff23ddc6d70d7e01da130c5bf04c118fe40d881907be20822efc5df0c7e18443b987ba917b22f445f83df118d4106354858493eb099c2ed42cd859a0b0c4fa503f834e067c5d2503d870e40ee2b18508a0731aa43da5037897a24fa81ac7210f5d40ce26284bb144928861c38a1f8b9e1734297497d92fa288450f84c31451288626084c5144125f64c08983097e25f2818c55d0e6940be2b483a2a05b0f0c811502b89a60e3434f50298aae0e6a813c54109dd409607d83f101a5408e08690219ab63564207501f8e9e0e6280ec30f0415406e076807480d701ac03681891a7d406671a8138a02f00c45955015823207640404dc59b8a01da15ac035056939be1f88e6ea02736741cd501189ae073a807c04306b54036292900b832612aa804c40501c517be0108dc7031a0a0a2f6c5ed0bde0e22803c015003a05f2802c1f70399235e34d86990b5a235a7d9c02d09063eca801c051011118fe2ef863ea00336ac3294a1d943a260c4bf84b512f9287680084c3097a2872800ca25096e28827ffc5570e693ff626e850c9ff700b40394ff98ace14c27fbc38d0a8a0e62692c4831a493f2619f8fc89feb12747f64ff38c9214d27f8c0431fdf1ecc2a28fbe9fdb1324352873c9f7f3efc39a4feb8bfa109a7f4cdad087e0c4c32945f18be203827f3c3f908813f961c3850a9fc70e1c2144fe188c23a127eac4591faa016a7efce311b793f760128fdb820e01c27eccd9b02fd3f5e013838b08b205fc7eacfc5072d3c86288850b0bda3c826eccdd9014d3f4e27084df07960f242d14fd1828a004a7e7c453072d3f362a78fcb89ae120c2768fbb0deb1bd43c54fc78a9e3f1a7e4c7b309a61d0a7e3c0291e6e1cd47e2c6b70ead368e0128da29f87) (ReplayFast.packedGroup 6 0x49c09f518389a20e228c0c31b1ccd39de0cc817a9b0f361c73b517f81de05027aec03d1eb93e9e1fc8fa6a2fb3544726517b89a613ba8bcc461084d35de30681091aed339e13c8ce69a0f341c0685177864a117409f5175848a09240bd5173823207a28b8c39922df37a410c455f8abe44428b6c27d04d603020dac49d228d06b60da81ad050507ce0f981f504c945ae23c8d34a2d3135c72651678a9e38828b2c74f1b2e34d283bc3f101fa41da8b1c3090415451e26c91469b0f086c0938d86a2c304d410487a2a2bf0c441818696a2bb36c426b915d1a693ab60988ead01cd363e0758d8ea2bb35443798fbb042239328acc3f122b1456e26b8fbb0dea13c23b4c1410ed2105228ec1f70a391cb6396878aa29b4534279515981e2103a8abc209026a023204cc09901cd455608a83ff0859454e08981e8a2a304040a0514f9c9e39328a6c21d1b2e1c228a5c3ff01c545266588388a03b1de480e9002a28f07dc28d5145824e1e8a8a1c3250439450602480331b8d08de101808b060a08da89fc245049205f2430c4b910c13e5e0268f96a27b0fc407d84109d1704c47454a13809e284a89dc203011544e62e785d100a20db2835c51120d6143a89bc38d07162f2a89ac5cf06d90d8e0ed83629eab05147aa51338a120e1c2135131871a15141ca512f8ae20814896c4dd1cb944ae00c9007044a022288fc0430f653e660d8911e9e0b01247cc40e58496091c072440988123c12894c3870a1d449e2ea83e8a24b401c891c5b904bd448624e87aca23f096400c511d8f263fda887c36d219f174405c82829b1b0bb406d82f499eb08d411b8297037d03ce07980d0865b0cb411d49c98a8633d2410c02f104122de3bc88b68f7703ec6c6474981e61eea007c011001d1b7e01289c888d315d436f434386861d221d7c34308d10d061a083ae8e8b0d043a2447588ea443a145c28b219d446e2d885da93c303dc4f0511980720d32130c29304c102ce0598d8aa22f08fc120911589b2073a436c86b109219b4436511386e60e9a888c3250435443e2fc84e69daf090c11f8ed69b0b3614297510d88d633b2885c54f073144263678756a20f114c2074cef86e236da674c3fd19c932e61c5906898bf0ffc08b842c9833079403f4bc3997233a41af8bc306ea317c1d2845f19de306409287ee9833317c0868c188eb30dd401a8758a20b117c1d45101a162418e6ce8d5a99eb12744314cb998be30643c99063197244047fb8cf4a2030d7c84e8bc2a0c7317c60c8f0788b21e4c83d4c5fa0c60d7c5e18c5f06ea33a262fcf0718be0d7c5e19101071a33d46fe909d024e32e422c907b0e9e1b4c721510190621d5c6e9835f178625c407491012207116409c510186be2f0c87fc1271bf943ee22c907aa0c70d7c5e180310eb13e7e08f877e9e9b07a43df4f2788ce212a783c35f1eee2f0a679c3cf07cd338e35587af0c21324e08a83ff00fa005c6714b3d83c6143a382cdbd0d6e1b3c66c439d81d63d021afcf2706be05c401c839d19e62cf43828c9319c300a48314b3d86be05c41ce8cf30a9e3c9c3df8057197216040d38809037a05bc3cd885f10ce12d4431818b06661f723ecc05706ed0d7e793835f19721efc3ec8ce121d2088c80147d99e4e0d7c65c80390e0a324c0a2839d1f3e33ca1afcf2700ae083487d81a71e0e193459e870320a20dbc6708b3f1e9a0ccc3ef835f0fae0e843ee435f86be1f627a6c809100a202c1d0835f10052cfe2d885d686bf010c25a83df1e9a0d7a59ecf270f7e069c87d820d0072015c59e834d1a72346440487ff10160e841f08802967b11e479387bf007201f40748f07034e43ec1ce8cf3167e2cf41dd83450b760e9422490f919de43fc3578709043207c4044803d21ae1ff40b78c92a1ff38e46cb840f070613b286bc02900b13c1e0d390fb19ea435c3838f06a1af08341ce857919ea1cdc1d3836f21ae010c67050fd8dde1c2a87dc39d0aa233ca87cc3c9082e3a1a87bc4791ca543c61c6853f07313c9e60c8f2702e243c47d88ce0a1e305c41ce8cf3004a153c8788cb90f4e33d4879c38d1f5d43c62a790ef9abe40360f890029e4f3c9c60c4f35802a0222793cf35004a43bc6498e5308f240341d390f10a7232e40d380731cb21b0467086a51e4e43d2806cf3521de324c729848d21e6403487ac05106d140361d3900d200543ce67a8ce10952213e24e884ea1e315b41d34f35804a0dbc79a8ce09e073c0c6e650ef873a33cc692c1a31a4943ae359805ea1cf10d429a506383463f321cec39d18323bac1ce8c191972069c02b8d67209b06f477ec0bf0f890e7677e8cef004a0e7467083f9209a324c0d183811a9e33d2826c3f9167e2cf42498b671d1e0f247a74efd873a3bf4670439da1ce30641ce8cef20c605c422590eb1dd2324c0d18eeb1972413483d50eb873a33bc831817108960eec8758dbd0d6e1b3c876c02719b143ae87387bd1831439e1ce8cef20c605c4870c44b1ab604341e18fdea0c70dbc1d390e10ae632e41b78f0f1926067402b9062a1c30dbc78790e721c243a61b783a6a1cf15cc1d350e18a061c0c0f3439da1c20e7459f8b3d079643967918f12a1c33ba46498029034643848288c1921c73c0c6fb50e1873a2cfc59e848f20db122478c439d8b3a0f241fd8ee91926068c1ce8ce906de)))) (q (q (q (ReplayFast.packedGroup 6 0x32ac15a8c9b1842405c68284d70a9e120c27687810e7e3dc48b44cfb99f606dc0d78049213a0ad464d802d010e03fc093901899f706dc0d78caba13a311615a875919f506de3ac8d93009206bc84e81b719462ff41c590170efe1efc22c8f75195603a40ec8e3f188a153c64881f1072a0a9c0e4874c836f3ddc8be838b213a06dc80b877f0f7e03a40ec904320de33c404982a71c7e48c40f8914ea08711644f641b7806a012484e8bf108b203ac0498f05010e09a40db812700d20a6414989ed186648140ed832d247214e4152839520860342902cbf101d6305c08d898904a60a9c489510988b20e548849230a2fb42746148c6f0f7e024c07581d91c7e05c40f882a72462453e0e486c4a0df2fc480b8c789b2706bc84e8d9318f6328a6c9c1af1b2540660388fab8d7e116480c4d9381fe364c63dcdbb0cfa1d3c63d4d93805a012484e8f751c7e021c63781f1024e01dc6c886c1070645f24fbc4791f7527b626b84830a9e41ba0d7c049035e22de01a8dc6840700b403b41af8eb206bc1018031202e012484e88b7194215143df82b503b23264647849d1eea3e0c6fe8e3f188626246c98223054e27da45bc53b09a606bc10180310efe1efc15a80e903b227b47d58c89071a11641ca874f1b2e1b4c6a384ed23a611e43068353192e106c2108f69187a47dc09388b693db14ec269838f093a38fc0f89204835f1d6410181af0062405c024914f0f7e0ad40ec8cf919ba15141298f971eea3e0c71f89ed18c927ae3c084ec835f080c0189017009242741aa838f0f7e076424e92411f2e3dd47c18dfd1c7e06bc4c48d9303e201a412d909f0a8a05c46368253054e27aa920c49d0f7e07643bf83550062405c024909d0a76120c7ba8dfd1c7e047c6c9822307f20e24520881d88da139c2c484968403427410084af103927b60d7898904460a9c034825b13d948fe0499230a47b12bc43142038eb2080a91dc2b5183548e617682eb0c5a04727d5c2b5192936763a78ff69a5f36747fb420380920ad4101838d1a5e3eac5fa8545011212740f884d9240b48ec28d4fab8406012404481f109b2393422c8d510eaa44c2697d11d040508c62a28faa840734bc0248bf70462309c04482b5183612741c781f10406136472686fb1a8e1b2439d878f0f66146c003854324623e5c6158171035e4812697c049011234bc15a8c95246f03fc01581f100ee136436086b91aa21cdc91b4d2f9a5e38fa6c9c1c3095e01a41358d929a5f07c4697481d90c6088c40e51a789820562118c759234d02be03480af0461469e15a8049229e48e48fa8bf50112127429d84d303e2469c91dc78f0f22351c39d9237a46e072a91ccbf7192a00ac07f80770d821e5429d84d3071e12747b8851aa46f00243d9514f809202240f884830a76134c8a784ec9277120c4e94919927623e40ab8918a46b1664318523389064872918c02f0202094c050522f828a4452916c25302bd482e33e920a865b076c196522b8f2620c2757ceaf23a148a626492278eee1d42912ca9515260a0a911c49d0baa150c523522183e23d524e9c9d3129e12f44eb4b6f96da2dbc1414e6b828639aa902c1db240903ce04980f2a0af03fc2a29056a40b15c4902521f8c5a472a90ec4d30a7636ca697cdbb1a5e3d52315c6252395186e30d862aa437162c27344fb89f6109a057c0af1a4148662318d4c9453041c57c49b9937228a451184bd1301485e18f82d0a24f115c8935215889a449a909c1b3003209340555211836206ac14141918bde0644141520f854e0dec1be8ecca41b117c6a6520b8e9e20c2761c45f1d854826316850ea40f2e8c07d8b88a0d718b483542a185420302183c3070a652d4e84e8b531e094816198823aa40709141248174a40304140838bbca3ff068c7dd51fd8c4a046a7f3c4611fcd47ee07691f9827235f66be8070a3ef0a9c808800d01a108ce1988232a3eb1e4c87851f38c0a0c7c1694d098aa6381a333c63b1a12198c333885aa3e3139c1c451218a7644828f7c5fd05d947b6302917a9f33074c7cc51eba34e1e548f4c75521e12b8e5708ae30505479e301917aa3cb074c11951e39aae104a029c05307ae0db28f0c4d30a7613aa8efc5cd0a6947761d08576a3b7091412382eaa3b314f426991d78c0a373a8bdc53d22f547566d88d72a3a7134c29f84eea3a3134c29f84ec8df30a9c07c81c90df1473e13580c2a39b041c492c603124917162e285c70a31472e1ff811708553d9e22f8f66a39314fc87951c7833a471676f8ffa9bb300340a18dd8a3870a9c0e44e8b880a3a2a8e0c143039546fe08691bd8c0637128ddc1a7070146e61928140a36f053401051118aaa44428dac4c3127546ce0c984aea3630ffc07351af84b20a8a8d3c38d234d1d1e04a80930e8d46b602883692006064c80e51ab81ee028a8d4c2a50bfa0bba8d3c4d30a3546967578394a347183427951a183ee13640a2872ea33f1274264519d9d5e13ca8cdc3030415398e07782531cc5399e2a08e66a3330404051519789a60e3c34f519589a60e3c3a051939b7e399a8c8c31b22a11c3671a870ca31f0fc47c54dc183e23daa3b1c11507fe370421647478e8e1d8a6d0c6491b4103f630f90b281af03f406b4da19b423a128c6c389231717e415b518983e239328c3c25302b146160a68476827f) (ReplayFast.packedGroup 6 0x427c8e881a1033607f43c087850e7e1cdc3b2869f06861bbc88a91170f663c942e2815f0bd201141d6871f04aa3cc41fb48ab915614fc04283f5093a1dfc80a811501d22e745c4820101260a9c0f88089011600f409387b31eb60342455c53f0d4d225e7758ba4902307643df46a78086350a142c285008e0fd63bf87bf03b20a3408f42858c02011c0428811008e40540b88601004e1dfc08a8285004e010c080833f15ea2bc461f911f054e1ce43698e2d07e60fd43534811974236a43bf46019e1a011e0428601008e2cc45bf46a7854e024c36386d32136004c8cc80d10b56093c0a38149025604a4353474782e22fac08d82a7231621d2023c601008e3d6404280ff06aa28143058bd108f24872387c1310119182e1bb8e528883101409884408c03011c1aa8513010a12742a28a05017e0ddc22c88bf118623140e190890aee1a2c44088c10986231a2c8cb6700760d4c23c848d09d60e4c7f543198c4244ca023c085008e0c645d08f5917ed0c661c780851fe248ac5bb42a987f633a2132ce4b1f8a43c2023cd31008d07461fc917882ab0404129860503a1011e1548155008e0d5404280bf04ca2e0422983770a8a22fc462857108cd09961c7859082ab0aa40aa8085008e0d5428980bf14f2021405f804706aa2dec12983771155055682b82a8808f0214023815517062e0422981030a7e00bc1c783c3072a1d3c3a686c70e6e094605180070f650556042860121c22f5a023c08520ae2e0c3058085071e14fc22c83950e9e351c52b8a530816011c5ba83ff1d91011e1c7853f08b20e543a78d9723a2121c23f91d30eae374c363874d005e0cfc0758093205602842f183f304a20554671870f0d3a011c022831904c9182e52b8a53081614fc1c7833f08b244241ca874f1b2e46548e991d10bc6182c23f87468c0300b41c7853f1f5d0aa60428b7f0c020aa4042860117a20d540428b7f179e00b405f83c31022076c1bb8896855302145e8808506aa144c05f82a914f3076c1bb849d1186422425484df24110aa6042840b14f229f41548170893f0a940938f3c8553136412980ff005a0e3c19f82030d821ae435e8d510e6e1a7c364922f015648c415483c5000e0d7424f8746915722ac131848f0b7e0d2a300c08516fe03fc0168a7914fa0cfc2698dbb0d821ae435e86bf1b62465c3648e3507d63bdc2058f0502e2377c5ea853d22f6116c6d985fd0c02178c23f87470142028c128815507760efc34e8c5f0b0a011c0228b910e3e0c6618c812b02753c166dd86bd0d921ae439b802d071e47645ea9231000e024c1ad8b91079e04c47f34ef787d602145bf8dbb0d8235445e783f117223b260988eb1828a45a476490109bbf1894230842723960eec7a08b909b53405408a81711722024c153922f0df61b24918481196fe03fc0b8812504a6080c35e86c90152023c0498b9101c3101409880e084b7204412d87c69a6300a41424cfb8aea0ea2655c2a7245d31161f880f112492d4e02187ab871e3f223c8c605242d1cee24e853b0346120c396cfed21211be60ec811301010a1602181a306fd07468f9872d09e506ce087860d082906be23684e6815f17cc2734085850a02140d78d3103661eac024909d015e07441b888b71a0a3d441498b5283a307440578085035e34c484e83711e1a3084155c54f2145074605780850092427445b8c44815f02140d781b30f56012484e80af116e3c340e88cfb186507460e88049010e049c65541d1815e02140d781b30f56012484e88b70eb233ec68840af815e0e2c042909d009206bc78682ab0a9e11641ca874f1a8e1b4c6cb84d7116e1eac0d980331eea3c1471f808717e20a6414981f1024e024c07580d1054e305c0e981d0855731ec057c085035e012484e88b70eb23c3461484d71eea3c1471f8c6f03e203fc0574085810a0a161378281035e03043d5420189a60e3c28d878f0f22351c39d8ef71ed502160d78f0d1a62012445b83710df206cc3d58085040233ec60f4201835e34c41b88285009202242a2849d040102160d78d3106e23c3437c82ab00920a140d980330f5642746d48085035e1eac1428049116e1164898874f036600cc0f88f050526377a0e8c1750032050c23c81d109d60a948f74da988b244c43a8875d0e9e365c0d9803303a6474c8e88c0f0c1a11e40808c1d208e0eec6d483e902f612d4261833d1326108447b42ab835e34c41b88285093a0124044853f04010a1637c81af03661eac0248285116e1d647868cfb184d0a1637c81af009222dc3ac8f0d2476012437c88b70eb206bc786853b09a612741c78aaf155606bc0a980491eea3c1471f808717d60a140f88127012603ac28d878f0f221b1c369873b01a21ecc15582a70002011c0228eb104c939ae0f88e3e9bbf365c6a391d11cd63daa6c9cf2324111be688e86f8995703fc7d58dba8df306bc0d987ab1a62012437c8371116e1d646558cf919f7075c249801905263c12655c1af0eb214ec26c802b01fe1e0c6dd8dc508f21b0435e90471aa21b241dd9213014602ac0e9800d02e20b1488a40af805602ba37cd2371c7d02be03b86f90d8205c46a881d3238242fa042c0af010916469058ffa899b1a9426641b787be13320d7c035009206bc2c9859104fe0a047ba81511bbd06be02488b7035e012484e81b719f6)) (q (ReplayFast.packedGroup 6 0x144010803b115222ac8708a969157021413a82670492092c3a38051004202f446048a9810a09d4133824904961d1c0288021017a00ec45488ab118300ec1398267037e21da455ca9715f20fe407f84591a9e18f41c68b0091530924125874700a20084042827504ce02f401d8273037e21dc54b82ab15fd21de0d187c490bb03fc7b247478492092c42e8747154a36ec6d186bd007a366c0108df70076068c576474790ba0e4402280431f622b1472582050d5a366c39b87510e8e32e439a8553093214e47f98aca90bb021452a8c7b14e920b624b8352819f05b40678205200602141338275017a20b241bc60d0fc120b61c887e986ee1f42067c247087a092412580cf024e1fa4028803900411fae6948e6e8fd302141c8826704ea091c3f4804515aa02f43e682a710222c9a3f4c39104e609c4133827515c61fa45a88043010a099c13a8247017a392c3e686af054e1b4c59d8e6f202a20b2067c085072209cc138826704ea091c3bc87e9106e2b8c5a8833f0716010c043801516562dbc26b80bd0fd6392c3e686af019e1d0241bc77907220114043808b002a2cac5a6853f010a099c13a80bd0fba088c3e3482d96d201145a447eb810a099c13a80bd0f851fa60428a89008a29d23a3c391154a2af40228cb9158a1264399c20509ba3fe2390c02b23f118f60158d9e8bd309241258df28b57045407242c38716010c36c8fce82db05b4161443d880a3ab2161cb170b1e099c2d08275079a03041e187d28363012445b416d82da09c4133846106762c8c0d8816d04ce09d406082c287af24bc162891c85871124123824505862c141eb82ef02322a6c2ac909887af1124211862d1636154c84c877f15350b0e1238245063e22a445888bb0586108c43b4361822e03920d8c26704ea091406087ca82db06c40b6845906c10ebe2d489c686c32a6c1b080e9062a3a4c6dd43618fe2041c0768b1701ca2b420b6c1b115360d8458283af07ae2c5c22981070fe205b442e82e9103505b6122882d048e20dc17b8a9b162e041c3f8858f04ce16ac21e816c8b5717943988721055e032408e43d786c20ebc5828247048a102c22c8837105a0f5c2f285a90b561ccc0b645ab8b1e099c21ec6550cda176442d43d790ba18943168b231636154c1eb874f1a110f5e6cb8d72875f116442043618362091c12282bb06c220d44158841058a11742298815108e2c8c8668b1686c311641238245106e0af441641b183622c141388267066a091c1228361162e114c41b882d057a21021b0c26703622c141248275048e09141258361105226f401b87cd0042012405e436184e2099c0d88335160a04041b08115054e2b421b0c247048a1fac3f482bd0fd906c6133827503620464072897115a202f407587c083632c5c22981b104cb09241258039009200820d8c26704ea02f43eb407b83ca01ea072c3ff01c906ae0d18df6826711e472d842681c718f46fb40af80a244e40d581b11ef6021a005c045010a02bc099800b23ea2df2005c133015e0e3402291f5004e11641328397001200f4003800b0e9e1d343a8902b1b2e1b1c6a38d9b07d637dc269808506c203a40758be90262417407143618142028c14283bb17ea0a2601d8f86826702bc09991f506c211641444361810a03ac3bc813116e904ce05791f502661164144810301d61de40988bec826747d402884e90a260fe41c4845920fa0a243a880e901d61de46cd875d026204cc6fb81a317c600ec1b0836d067a11c401088ab01390d861fc83cf086631a41f14331893212f4679836c851341f43ab8dd307ed02be0228513010a02bc5bf8bc5005603fc0288dbb24661b0435e86bf174236c4364875d1c6a00ec05f8289179e0f0c22780a3011e008419e8ea48513021401d853b14f629fc26984e90a261de409381311722024c05183bb0b220d4c2248461086a11e409d8bd50aee23b432e91e0847736ec35f8e3501fe1c72057c4d3008a02bc60d853b1f66325429d80ff010a26fc30540af804e02bc11d8c2502060f0c3bc812702622fac0498ad71cdd08ee05780ff0ef2021405f8131030304743e040af84761de40988beb01d608ec28984e90a760fe41c4877902622fac0498127155e2aac028802709a60cc41b68499067a11c445f8ced030202bc09c86e10dce1b8c36386d30f2a366c05180a11b1e0344721851b1bee392c2d583bf049a0a242f482fd0346002401f8bf70e3e00ec0bd858508f20eba057c05106da11c41fc8449015e10fa198c3d507ae0fe41c48085017e01440988433087a02741b083690e8e0cc42bb8c2b08b62372198c38900a2189419884270d2e1a648018347052a088c010847505d90d8619e836108e20084676803b1102068c5fb423b81fe36ec35f8e3504760fda45fc471095508ee224877907f2144c27480ff1b761afc71a86bd0d92366c0138127026204dc18a8df719b206641dd84270852046c31282e90aee08ea455c59909cd18068fe842687ef3db409c43438e9e442a142c15723a1095609381fd857a04da0e1cd590829066e01291c882bf070c844833d02f1011e23c8fa0808b18041428047008a2cc40af80850efe1efc07481dd03b2066c1468b9483372efc129802f213636720afc085112d011602382850c0222ac1fa8145081600bc29f84d3071e0cfc24e84831f9a) (ReplayFast.packedGroup 6 0x3a5609884429033100420183870c92158c40c850b0a5e18747ca4e93a2323a2674a8f129cbb114c2ab90b10e9e38e46cb8d769cb7079431188189c87356c36086bf1b62355c6ea8383239938ee231902e9c5f41141d34e118aae0e7a700ccef1c4a437a6f9c36f1bd31de41d28ddf886641226d4c5650751367e07d87a89b3b07943df4d95856e17ec8c64d8f822642a26b8c0490119356615381c91a871c941674473831e11cc2564d3b80ea1b0435f8db11aae33ce6b884f08dfb16c437e4ce98bae17742c5826b095511de26f847699b309f48e74cb9816a036475e4b6b81120c3c0434af1885e0e223bac4930ee92b863108818959f03ec0384aaf88aa46e21dbc3b7016e027236dc6db0e023b3254fcfbf197128a62a7802d1f660df47d74975995a152c3a78faf1a8e22de0028d408f27068c3c947318492092c85b47198e321cc2411c27304ce22a42ca81d7038120560cf87fc8f27067c534459584920914249817a8abf07c4358439b8c46079a0abcd4103ee039671d8218819f09cc1338275019e0834072839b03622a140ab8dc700762bfc0dc897482af03941cd81b1150a055c0288fb116990e6e0ab8793019e0d862ab8e2086bf07ac3fa415782ae039455e80cf0aae0d7c8018089154a01243538a5486bf055c0728abd09ae033c2ab820d048e09140f8835f06c22a5c0f58e4d0e7e1e043838d731c4e086c2fe90af153d0d860ab80cf01ca2af413882670b2a09d4125803b0bde3ffc0288aa486bf135c12482450e9e1d546cb8d471b7e13b48b4821908f22a5c0cc803b02f50396411867d0e9e2bc440a80e5116e0d7c0678aaf0abe28a41b08acf073611740fb8b72959f0dec1c6838b16a22b84549d1451b2128a65578a928abf033c106827104ce0cec411867d0e9e1b046a88dbf15e220541af8247048a157c5b9838d1eaa28a4581862d03c20bb2557c8230cfa1d3c3608dbf102a22dc1af80cf048e09143118735155e086c10c831505da07848018cd8955f2abc40a88230cfa1d3c57880cf1b6a31a2557c82316d60d7c31186bf1c6a033c1068267048e09147d380e9155e0bb418a8d951c023842557c82316d613e4789482381ca0d7c067820d00ea3fec41180e901da0d8455781e1159d2dae5788815116e033c33e874f104e2dac63490b1071a0e2c8018b5098d307dc5b44b6b88c2205422c885895e322dc26e8af115f3158c72e4af19e2a2a4e40a88230cfa1d3c0678a931b6a2daa549c67d0e9e117483d4a29873642c422e8b6a904703941af8a29019d0396067855d019e055c4118acb064a11740728e889047208c0ab88b7019e209c0fb912d1589208e1af8157019e158c562838d03ee208c55a90b10e9e351c7aa8af89047055c0678563158a07dc45b845908c2208a072c15701d22bc407280eb15252bc60ab8103156922de1af8157019e07c440a88b70bfa18b4578845d0abe1c246df8e390eaa31a455a90b106f638ba634c0cf03e22bc42af87090cfa0d7c45b862d1453083403a8ffb01d228a40f08aae95e30d7c45b862d0c4617f440a815715962dac22981071ab61afc33e8d570e9e10441bd90b0916f09cc1af80cf041a09c410581f102ae099c1238245116e158c19d82ed03c22bc458186b115952bc6067881503e231a245bc8b7102a033c1af815715e20834139826703762a5c0cf8808916f0d7c1238245116e01d47fd80e901da0bcc0f08a2901ca2b3a45bc81506be033c0f88247048a1b0433e8dbf0e9e086c10c831505da078439a8cd900a207c40cf8d5f116e298a66cc19f15d931a622e855f1bd20e7a358c55d1ba10d7e06786b1063608341af827104ce0cd441a8505108620562ae80ce8d6306c453888150d622c9a40ac1571f622a7a358c157019e08341af81e700a200ec6e3435f82ae31a454f80cf18d208341388267066a09cc0d88a71102a37c419286bd0cfa0d7c6cd874f0d622c9c80e85630aba207a358c735042a1ac2634c0cf041a09c413383350636205257ccaf1152d2bd6311850895e300ec0f088a895af00c460c4ad1833a1fd2557c27104ce091c12282eb05e6188c19d415782ae42b452b804914ae055c3df81e5155e2b4256ac1190efd25d605e897495a3033c57f8a630aae01443538aec955f09d413380bd019e09cc10681b9033e1f124bac19d0f890996013855d034e3cca0abca570092099452b815700a22c9a0abc0cf041a055c3df81e904ca29c459b84d70aae00e412482451f6e3ffc23c8751209605ea132c0cf041a09c4133833504ea0c6c13280bd0f9d20d61238245105720ac41a82c5108d055e067820d04e2099c19a815704ca29c453e8ae90052067452b8051164e15747994157819e295c18d81570092033c18d8a7d041a09cc13381b914c6069c3fd4157819e29f4106827304ce09140dd89750ff6055c41549758aba067c4bb89490a0625d2555c05d1a763eea53ec03903c622a253cc80b096a201a52bc0391b8d294e039867d0e9e459a4dfc0250a9e3eba4dec12722050d0e6ad867d068524be1dd847920a124760a288ed805e48b2460c1d9023d22ae075910291530924122849302f91d1e241816d8a9e13b2067c16d010a092412580cf0e8e0144010803b1152295453180ff1b761b0435f84591aa238d409c81270f4607c41028f55151122a6124824b0e8e))) (q (q (ReplayFast.packedGroup 6 0xd46db834d0b760f2488e90b319ad21563628c0d1b7619f43a78855176e11641b883970716330a42ac6c5181a36ec35f8e3501fe3d6466189bd0ef1212e30b8cd10d8a30348338f0506de33745db48379fba1af43648d9b01fe0f0c876461787861b1460680ff0c2e332c6dd84531fbd185e3628c0d01fe1d6430b8bb68d8b212c3bf80e910aa2edc05f885721d2330c021910519a20f0c3628c53022620dc6b388ca906f2f0c6688cd50c6a20da465cbc3004e321c1298c5b01551b164258855176e215c8748cc3220a33441e18043067e009c3bf80c901260e7408f86c5215a1a740a28c8690bf233c44184c511a1215e42a80bf176e212c01c8857069a0d4c1d0885f11b2334422783c3119523663df85030efe2c8c592811903d22d9c2468393071239fc2728d7e90af21545db884b16462c9442b83c90796419c859885e90af21545db884b0f7e031c42b885f0e0616ec28183cd0b3a22061d991f090bf335c1b78cc30af234c465a485799a2113c1dd8855176e009c05f884b0f7e159459f8cd510ae1c0c1b783a11986237c46c80430986120c02f8c870d5e42b471c81b31785215e1a285bb1a32231c1e68881076612f41c4851f118521563ac884b9996212c66b857f0a8a2154668845308ce0f0c46e8a1b145a02fc033898b068a265451c84c310bd21567898ccb0072081c629877f02322f0c4258cd70a8a15fc75e484b99961dfc01c884b040e04646298bc31e263c548c58cd50b02153c71b484b8efe03a46658cd108a61c141e18467176e215442587d7068a2cfc033885710b6130c4014da19d5e41f2678c1030e0933ae22f83a299bb3d646614cb59ace321a30bcfdd0d7a184e6cd86c921d90abe81a82ae8b07184c2c18616852309141488282996344c465b4c15867e010c72044cd899a1cf25dfc1a7033e2e72505c6631415208e01d8822875f0b141d74b5983a6416259cc48b2031165601d8594915300ec45442b583620ad205bc0b71ee528c60678b58940308fc798475f8202426a3a1c027210d1a6e1c38cb08be713643a1911e8ba717cc1c444cb8d4a1ad21bfd00321ea28c41d3413f9ffe04fc79f41d5834e3a8a09fc1d502e20dfc6758a01196a3ffc5df81a706de337460a844f1bee1ad435686b30d4a1cdc71a875f223e33c459c83cf027e0fa41dd905108f2133c26585390ab612645e184631b4104fe2e985d51786118c2b486490d36111418a813e96733ffc5df81d502e20dbc66e8a01196a069c6fb86ad0e6e447c67886b30ebe0dfc675844f07ce175459bcd0317850dfe0ea8171182a0dfc1e590510b6a3d9a1bfcfff177e07540b8836f19ba0fe41c48a01196a069c0218b39166e40841e48e81004e0dfc67850219ffe2efc0ea817106de33747b385ed166218c46818cf0982b3ffc5df8a01196a305401281a721c53ffe0ea875902e1323e227902094033ffc66e81d502e2413c5df804320de30547868c8f034600a4698814500be33c435786b30ada1bb43af83a902ba112423c90511a060eec500506f83aa05c4012817f0d5e1ab433e87371fba447c6758cf10ada4412827c1d502e2434c6788e9f06ea3374844884e9fff07540b8836f21d215d45e185d52129316e6b681a321d51ef61e184751f0246aa23ac44b1d81075659c8b370f7a3ffc5df8035009641bc86f83bb07960f2422c81d5182a413c0158dbb1f621af409386c9073a028c62d808f07fe039c0108e8708ea0e220eac7bd1ffe2efc86681d50f7d43363df87bd1ffe2efc677837103d23a360b78e8ca0df1ef47ff8bbf20de428c60a41d583aa3802851c3712232012c1b383b121453ffe3de8051219a33c46ed91091ffe32d2866c459219a44c2884c0511bb6069c65a50cd8e9e19f48668dbb182943363a88d9b1bee069c65a8f0d0ea2366c6fb81a3191d42fe3bf80e90e0942de33e874f20f5428e86f8cef0b760f32840c6ad1c951ef622c8cdd210230541c583970f7a428c84e8bbea1471d446cd878919b942763ab8dd3212301247b79102a10331ec66e506fa1c233aa82ec3250ab63aea82bc33f232d412e1dd8dbca08b152c879502f8a96067c39a8483244e467a815c145033e055a7adc0011eb53b8e7718e3ea04f069c7ff5019829a128c23b5017804a3eba78bcddb00a23c5a804c0bf0f8d3ffe2ae905e8e0b009c22587049ff3167424b41578a8e055a7d2d1bb223e00147d287389fdb0c945e14feb89a6409a7f3c55b22853f366a88d291ed638cc737458b8b3a162c1e64a3387521f5c2b4845b178528c62928d1c945f3b5421083a494030fa42ea8bc293ff0dbc1d24659945e196450086711465196632c866513fd28be51789fd0cba28c27e4c10d21013efe0888202949f14ec24e84d3071e146a526c5270622194a50ccb6b0415285e4368a19149a293c50b4a198cbe199432c8a18949f19d43318a4e942f197c32b8a16949f19b45274a0b8cae19845054fb78a56064c45f4e0199de0dc40258fa91c013ec607f87209f574144040850708593e9e23684968a6314dc29886490b013e560008f6582063d6e0038e9a9eab04948044f5183ca26d2382c3c30e093d067e983889e7b012c1b4910d00d93a0e0fb8d5b064a3a0a782c37520cd3bde08989fa9d9b3dd4098843d009e458c0454ec989a615046ee4ebda31638da756c03d1bb5) (ReplayFast.packedGroup 6 0x12d42ed895e86bf167c2c7827304ce0d7c0d8880509d2159c2b28563019e314c6b381c1162217645318af3155612b45a18f370d5e1bb453c89bc955720141af8c47100a1594067835f0362159c6b38b1114c6158c133858f0bb209cc0e080510112149440348058362163c1398267100a28c4629856d0ad207042ec8b711636069c2ea880a900b06c41af88050ada033c53d8f0d14ae00f457988358052068c2418aaa900b20d40d8880514e3033c53d480586be06c441a88d50b02099c13981c1048e09140d387f50fee1fe4067880503be05c415e82c50ff61a2440648058b3e163c24b880515e520d60d8835f0ad2099c13981c10b3e163c5388835215a125c5728793100b120c40248358c2e166c2c7827104ce091c12283370c622c143028833106929c6133858f0bb209cc0e0859b04e2091456890ad066e18c453881a710161fdc3fd880d059619b45e14ad18b3e163c1398a63092e201c256836f0ff929c65478c0d14e120f63608db11a690d7e29c827304ce0924122835f15a20e442b6856516362a6c26b8fb315ca06c441e81c1004a01cc360803b1b6239b40bd4ad18362033c1af8ad1146214e441e8aad1622009426b856b00e63ecc6e78b650d822bcc3028db1007605c427681d308f244fa568c56711ab033c588435f8a720d7c2748565019e2ab40d88c53004a23540288f03168523560678aad1ee2357a37bc0cf049209140cc819f15e600cc6c0817486bf14e456888d50362167c2c7835f08f2125c01d87311b8e00f437b8aad1f722a9237bc6f714ea3ee453d435f84ce09cc10681c106be32be01d917486bf099c139820d03820d7a403c80b100e12d440248d584ce083413981b10382235401d835e91ab06c45688caf09ae2352657c26704e608340e08249048a05ec1afca6306bd23561398267041a06c40e0858f0ad2176439881b108f214e446a8a5509da2f9e3c58e311b7523562d08275034e202c3fe83a1068a38ac46a4ad1841a14e41398267157a28c42b48b710362070454281a715a200ec3989175169a11e46e686b50d4a2f9a568c20d15fe07ac5684c53819e29ec2b28a8494c7069c0cf8a62988f140c3df4a3386de28ca41eca7b0ada29a2419c833057a20f2606c31d1069232e24788ca98032ec40868b7897db13d47d34bab80760d3259bc0ff020603ac5f64b09981a180c60445938b260f3247bc02b11ed278e18283031ae119ae335865b13c5284e1ff83fb0139271e13f8a1292732de40d18bf291ef04346ad8f2b01550abe2f282af138d236647b88d9127923de49c88f5096a23da49cc4bd098624e24ecc95909862762583c4ad143929be0a58178948b191c0b84a2f8b9617343494941928228bc47b84b911f128be2629036928323ec4a184bb1281280609291b10235267e4a684c313a123664a084b711f51a7e46c8d1f148a267c5214521809e021a211c027078646aa1f9c03700f90f160a290d11f750d6e1d88366827704ec600835b02e229bc09d8c0106b605c422c8779056a049c0988bab188e00948fd435b966e1a7c659413b966e32cc34f813a82930dbc517413b82e211643bf87bf0072108c15a8caf00922cdc65983f9010e0e2471f812709a207c41c5833f08b22cdc659877f022a311c04980e9160e14843a7874d0eae1b1c6a387410e6e07246e981cb07e604ec0028009028e052405180a106b60f1414383d31401148659b8cb319620e5478a854f027d108e59b8cb316122c1405f87d708c2108c20c842117860ce43f0838906a61f3c32e867110aa1f8c3ee85210af928ce51991ac966f102c59b8c010efe314c08f4c878a4e082a62dc387088e36b4296831108c6194a629cf75026210f4202804f0116458c18482b3177713941c44b37966e0fac1f88389188e04c45dbc43d1776022a59bc107166e05c43ac8bab1fba113c35f8d571d812cde59b877f01d22edc3828baa976f2cdc3bf840b165d2cde8708c0094e70dec81644fb9fa613ec8284a6f98f632ba519c0511c5e400a4ffc5d5148d1a7e22f8e61175627fc34f8cae93ff117c4ff469f80ae117c05f8a33166232da1bfc4dd040a022c21a853285fb175c69c85ad0a1100466a38f8b03ee00447b541a1871a1514858416d82da3bac09f416d8342135c2748171176e0bf45dc833f02da0fac01c8f0d06ee0d3c1a685bb008a2f041c484e3092d0bf60b880511bb62f0429f900303e2135c7868c53173a1cfc3c08d22834306845dc836f06fd068634f833f1e1a2e74017814509ae08345378a73090613b43c087850e7e1cdc3778c53039e3eec0f882fd03060684044803d0f6639ec04881fe8d3f14ec2a68b37178105b634f878118b63bac09f817106ee1c0c23c816c98b71c6c6a8900303e2314e7868e4d17392ede1c6838b17821e9c5dc416188a63ef47e7415b82c200140ad4b25964632040d38ba29647067c0d18bb094831b4c6a391f6945b16246b4446f88de054250dce391b2e33ca4dec02923fd268e2ba8e08933f12ec4cf48d991b226f44ce84b5134526f626184bd1481236626284b9097e266a468c05701891b6e36d878a919f1bd469a48cb9f1e3d3a42bcf8f1fc921567c784fd0711212e27b83888f7b0dd4696437f86fe1c0a362c09307e2009c3de46179096332c42a8f3f1096332c42a86c5181a185c6688b23164a)) (q (ReplayFast.packedGroup 6 0x12744028951134e08b44ae44f7896a01140ba42bf857608bc25a859b0b1e091c1229003044e088c4db82bf097a28c42b884f71cae18ca25ec59b0b1e15cc2ba8630882f08bc06784b5168615cc5a6422f89d208bc25a835f0b3e166c2c785a11e1a1dfc24b84e720a20e2420d83cc845f09c42cd835f096a16542ba8653045e088c801822b19b605d426980850a72105c5528a7516aa009425e81d323ae2c9a25ec4e90b3e163c24b8aed0906068c25e899b0a2e268220bc4b5045e088c2ca8089007a099c2c785750bb208ac116835f19b605d426984e9010a14e42cf838f093a105c24b8a1d07421ecc39e87950a3212742f984830e76290c2ea8a8e8be72c0c2ea8a10882f05d424e838f096a08bc11185950aea400c26984e9010a0d7c29c859f0b36105c273847907120fac2f9866b223e1ce439e8d970f2a1a9427985190cae131a2cac4b5045e088c80180cf0b2a2d0a117c0cf096a08bc1af8cdb0b1e099c2ca8b430e62400c87a803b044a0d2457985db1275165625a808514f605d42698539223e1cec39c8af31b2e39b420b422f8f7e0d7c66d817509d212d404285390b3e166c2c7859508f2125c01d89692406066411784e707120fac32d866b89a629d419f919713d5196e32d8aa51fea447a32dc4d3048e091401284ed16a61e2c718807701d20afc8ed8b268be72a3c5aa833f071e17ca2cac2670b1e12d42ba85d906be336c0428273048a44ac0df865b0b2a24ec581465b93ae255425b89dc8b2b12d4042827304ce091489581bf04e2166c1af85750ca6276425a808504e6099c122912b037e163c2ba85d906be336c3308595143a0e844cf459584ce163c2ec89d2897b099c2c785d912b6279c25e89e48a0329ec2b98a84882f00ec657822b227d05d61af81750493033c5af4175896a02141af84b50aea2dcc133858f0bb209c42cd827504e615cc5b78cdb0a72167c1248245151214048ee8595143a125c786803b158a05d41a6802503a62cec27384d70c0a0e246e2841702222da22cac35f096a15cc2ba850123ba166c1398267048e0914117822b037e2eac20f82ed136e2cea280c35f151212d4133827104ea09cc2b98b6f0a7209241228501045606fc78684d7158a00ec0be84791f6914061af84b50aea2dcc138827504e6099c2b98b6f0a720924122850103462c047868ac5004a00ec0ba81d31676135c8eb450186be12d42ba8b7304ce163c2ec82710b36194c2b98501045a25344ac866112a914065b982710b36194c13a827304ce2dbc2c78973101e17f4318862f202a2b14012850103a62c04241915a8a03253433b8954896b0d7c13882730e5a19ac1af8501096a1eec2b78b7304ce163c2ec82710b36194c66d859504e62a240e081a7104a0e842ea8955135e265c282865b133120964ab8a1c8cd72094801450184e20d7c139896304e20d7c139872d04ce12d43dd856f0b1e17641af8cdb0b2a09cc0e0895f14c619ac28088068cd7165425a87bb04ce09cc0e0895f14c615bc2c785d90cd6255e281894a8cd7167c1398b068a03099c13984b50f7607041d0858f0ade1764138859b06be194c2ca85030a0225344ab866b12c1257e4af917492c32d547d28a8e904b09cc138835f0415203e4b989990cba19b43398a3c8f7725843dd8abd06be2db42ca8539101e2d344128a851c7e07c48a08dd115fd209601291ba901f25843dd8abd0b2a12d41af853919b642348778a848f7709c41af8273041638fc4b085950a724074044808b002a049c4b5882515561eec5408c691be21b046d88dbf1a6a11e440747bb87e203ec138835f04e6082c71f85950f7629a454447bb8b2a0d7c6f886c10f7635440068d411cb22d42555c27106be09cc1058e3f14aa2b145528ab514f30e3c19f83f10be520961af859512c209c4139820b1c7e407404480150b3e12c429c8a79158a2a940fb849d104929e61238a79087a297253cc27304e2082c1338275048e37c43608db11b7e34d423c880f03ee10f4571480f8492091440782191cee07aa4b5c35f0b36167c2738f1292c30d7c2cf859b12c2139c1c4896b04e20d7c139820b0116022400a807d01ba03a41f58127203a165453c8a8914ba29a65348a7494f309cc133859504ea07040d380bd0f8929a619f838f1f2125ae138835f04e6082c044801500fa022c2cd859f09ce0e2406e80e907d6049c80e859512c22a145b68adf169a07dc26c8f930e72447a4b0c27304e21cb22cac35f0b2a136458f459586be09cc13885950e5b082c71f459594d225841af84b50a7209cc1338cdb03821654572879312d22c7c58586f70e5925a61b790f48b2b2c7c2ca8b1b09da1e0401d87370e62447c5854961896a0d7c2c7827304e2099c23c8961163615bc66d86170bb206c40e0896915ca258c8ba496988f228743c9836f0dee17544d2496192c212d24b1c015041602224b0c47904e6099c2418ae51d3e0704657495f8a06480a37bcb1f093a2c2a25ac35f019e12d40cc853904e6099c0e08b1116be01240fb82190e1219f46dd8aad0062371a25ac0cf11aa12d437b81a714f51bde1af84b511aa1bdc2bd44b591aa033c1af84b50af52576123824512c60b144b544b586be12d45af4805848e09144b48247048a0b041658960896b0d7c66d858f04e609c413381f7041625144ae850312b6) (q (ReplayFast.packedGroup 6 0x4044ae496b928a35e42974969880612424b2c54f153d258e334834e92c30e2c1f19097072d1ec61c787b092bf040c603495d81fe040c609495b880a3a524acc37109590c16182830301150a5e291900281b70b6406d4229852e08a419a4957851e0b7419a442b87f210aa361c6c300e9255607b8cbc92a3174c800494f9ea602320c9c5cf03260a0a4a2c52f032614ca49dc4930a1523f6239802091cf0c6c08290c291ab0b1447e48c1806a0d3245ec3931a9d22de0f085108bd307846c94365a1be0f241e58cef00960dc401a83fd06ca17a47d485a2916734e459f8352915f12bc69e8195011122a61c9914886cb17442e7836485530aa4894487f8c5a18942bc487787760fa2336ca3d147e19b4506486589464612431c3931ce9217e0159044905b0bb44db813a904b0a3c14b817a900b0e0c27547bb823241aa3d6c27704d207023cbc4dd0aca0bf20e2c085173a1e5c0b881c5217e32323cbc085017e3bac09f81c5191a268c5e186350c061f820e2c1c502e202143cb816c8f3300541118088838b324c61d809308d22f0c042816d004e4834833845f07f2441409f85390ada135c648836f19120cfc021849d223e1eb439c83890026462c05f81c508b622ca3cbc02700ae2bac57483910f3232441c68045191202fc3cb8fd48f333a4c6ed805106ed1e5e01e87bf1bb6400c0ee8c91044604fc29f87dc878b00bc04983c48ae3134c2b84793806a3cf207ece7f07aa03f23c5cfd31de91d2e06390508e5b0f541b646f788020e22374c36f1e1d1b7e1e4906c86d334e42ea89aa80ab015425383688cef3ad41ca466b893a07dc84f46699f1e353a330d00d1e85196e24e81f70401195e3cb8d408be716dc2d9c3b30799039607290ba8b571b046a890ba815b02b406045a189ae37722cfc42108361ba21b1c4dd0ace0d8a2cdc7bf11821dfa2cac3cb21f115c629d8fb28ac310c4873838908e212b21bfc57306fe3532228c45120a5140645b807289ef14e41cf42358112013411a8237242112f611e82fb1a6612d62d482cb04ad12c62d98dd681b7036c15844179e5e124c7748fd3084a2cf21c0c7bf22e61dfa1b9c4d9071e1d2a062c0c3010a031215fc3f1205909c61dd8c8e8497091c125840520a908be2fe8e488457009456786bd0d9206fe0498422818b030c13881bf018a081405e8089200600f411740c5840a05d42cf827306aa12b413a8267018a1684715858f0bb6022c11583a906ee22f2115c17521cd06fe13880c3017a05d42c7826719b606fc87483a9074e176c1158dc7007a08bc15f8a89093a0e04523854306e50e062ea837388c62a3a15fc58f04ce176c66d8175004a3bec5b4849d070221942628862845f2d2477d8a74837f033c66d80bd00de05d42c7827304ce2d7c022800b168628c439890f510460d240df822e84e305d4139826704ea441413887310076033c06281bf15e621dc53d427182ea4414133827506ee03143e840bd82ea033c05e8aad220a033c05e8ab5155a05d41d482bf06ea163c13385db0b3e0dbc13984ad04e209d4123843d08c648940628acb01e2175447488e710fe12ec2a68121111e2af40ed88a9037d08ae1ba827304ce00ec1a481bf04550afe06780bd02ea0e9c55640bd8b1e168401c80bd1dd63c3403e82bf06be10841e6435f82ea0ea215fc59f0b1e20b205ec039010a1efc53d8f0d165607645798a3102e2051401480bd15b20a9c80886fb0d92398a05ec1711462166c2c7826704ea09142d58b570c6e02f43068253115d06ee3578e4a818723540dd8ae50076099c13982bf038245d40ba858f04ea0e9c1a285db0186217c1e19105162d0afe0dd914115c906ee0d8827302a6099c0dc81bb02ea167c2c785a104ea1e4c15f84970a0e13f40678b1106be0dbc6bc83450bb638ac4c384630c2e17544d286f715e214ba1afc58f0b3e125c27480cf04e6099c0dc8175048e09141af89b919b6144c4b2896d130226144c185a90bca0b1433485610c1e1dcc3cc435f8b1e27d215fc27302a6099c0dc81750b1e033c588822b0bb625f2115c1750b3e163c139826706de176c256869e8377054c2cf858f04e6099c0dd822b1636125c24182bf0f26253a15fc22b1636120c0a9858f0b3e125c139835f057e12b41b989ca86bf08ac58d848302a6163c2cf849702ea2c442a789d4857f163c133815304e606ec2cf822b092e05d4117c5db0d3d08ae133815304e606ec0678b11045608bc0ba858f04ce0dd42ed89b8845f033c58881750b3e09cc88984ac8457054c3df8a9b028a099c13981bb0f263d140ba895304e6142c4a784dd117e12cc4a84175896a0214117822b1462208c115822f019e12d4518857116ca099c2c785d904e2166c1af865319b60afc0b881db010a14040ba8273037e2bcc0d1895112b2255428b8663128a089c4a4422b86be336c1158969082d08ae25a82670b1e15d42ec82710b360d7c32982bf045e15cc09f8b7119b6033c042850102ea167c24e84b1045a08ac0e9849715fe28740d183a112e626a433189a4896327344ef89dd074219844e742bf896a08bc06780850a0205d415f84b1082e3c3425e8573157a447c39c867d0dbd12f625884b5045e02144118a3089630aec25a822f019e0214280817506be167c1398267057e12c420b84f70ae612f40df8aff0346) (ReplayFast.packedGroup 6 0x3dc23f8c731726010c59881a71c9631d435a8d9b1b7e1d440ca8c771cb6269c62c447f81ee11fc856811f1e5e09945eb447f819e03dc23f8ba3194e2bf466b8b3107762bcc654447f86aa083407b8b250aba0e2c1c8847f005e024c335898717ae2f6472d8bdb032a1d3c37689e088ff0d5410680f7164a033c1c8811f010207a43bb8fa08783024c15381450d421a8c1c1908481ef166c07b83c11afe0b0c2e18b8a878303dc1e08d7f04ca11fc2e1c9cd12e111fe818874f1b2e15741c88355172a011c69a43c181ee0e441aa81e31e1e3b641bb40f781ee35fc61c83c1189e10462a78b1a878f120c8b243c181ee35fc01c8c39078217845c543c1828a00bc1c5804303463cdc7e08f32838f153c2a28cd281ef071c07b903108a633ca07bc26520621d3c6cb855d01ee2e545c484831a6903de132838b067e0fc407b8aeb174903de818874f0da60cfc1c580f71dae024c01c87550d4a36fc37686c71c7215740cf8d8308a645641dd83c1078e414423c84cf0992170c24d847f0821071e36a826520621d3c376839106aa071c5c4802f033e27860238fba838f033c13290310e9e38e41c5833f1f5a13440e38a6508a645641dd90511f1e0e220e3d0310e9e1b4c4f0833f07163eb43aa8dbf0aba067c0e382189b07094c6fa45bd8b7a41426c0c0d70ecd35fe1c58b0196023f3a6b4c02f1fa1354e58083988f3f011c7dc45e18bc225c21dec3bd08211b560188c190f3d1a8607a8093028a0a9c35086d51c592a0e541854f1f7132366df90749507329c5eb80431ad2354a3bbc4790eee269c6468bbd028a010c6a980291f39269e2ae90748eef11e43858d9b0eee269c54180431aa62bf43348ca895072a0c3348bd89ad31abc37689bc81ab0a9c06a4a9b87762a6a6afd043190135662a7855d199933ce4b880e919e5352e20183889a7b18345e14cd78086009c66b8e4a93f30ce44fc4d338ad63fca691c45907d1347e3ab8dd30eaa36fc8888e3322ed33ce3ab8dd316e5337622c919099b70f0c5b74cd79d4e0e72243c48719ab24bc0d948058d8e351c3a080051bb1121e3068805090d2d4e22c8b53072d33464b88f771399332e78a8b8299873f0c61b4cb7824e22aa65ac4dd1de932ce1538ed2996311646d04caf841a0e02649c085070132462a58b4d86362d341cf4c878d8e267a634c253063607dc6ac4c539bc23f4a623c3f908c23f0c6f083c911963e8261dcb3b0c2e0c7c09d4c15806202b67c180491c7e082c70e826b031a02b40344c0d93c608a24e7c557139d11fe229838b08fd2eee04789a8838b071409d4bab810a25c48a98ed888ff397423f4b738e3a37f25b8c33f231d2dbe3a787571c721b1c6e98b6d882a0294165814096d31d5c6e9910296cb4564049876b0d9226a223fc38b067e155c814847f0e9d1b3e22983c31b7a1b3c0524b5f880a1c8e063858b23e117261028aaa890f183470643598b8e17241ac447f9a8e365c0a284d71a6a35cc8b48f8b20223eb423f84870bfe07d41f68722847f08fc0e74a2194423782221c443219e10fa5abc31b22fd1d060fb8f6a89b7136c3a04b5583ba3c5a5a9c0430db12d4624785b295bf2b7c3924b4d8eae374c8a84b4984a60f0c05245d98636176259dc31b1fd901ae018804900d638fa307ca1f1a960e222f0cc19023d104671c80f107e23eb420885e10d561ebc8a1860e8467074c1194b2789ae45a47278746963f365c7c58d351ae60fac23c85fd06a6165473f4b1b89063ee258bc74f162319f46a385009617079c2854b07a34e24722f8c115013617c2582c54f21aa120c8ce4b0383ee00147b54b018e9e38e44be4aff81d201f2574c2a715d12bce3349050947f120c0cf8a3e95db353c1fd83fd19ca3e82575c5571f16407a574c0931a0d2b966fe8d4f01ba25c215bc5fb056d2b8e007907695bf1cfc0e74ad18d8e1bb46fa4acf833e1cd4565c7551b7e3b8a562cd5123d12ad65b3834f069a123443145538aa6181486587349557173c8ef49b583b226d2552c3771d252a7e7a3844695370ddc88c4a858c9225aa540cf7b129d29f61fc8fe0863b0c7410e4a6989261442531c6691db9290e30684ef1c26469251fc4f302b60b2c10e4a3d8aba114418e8dea9463152c07247e9872202fc3f440e583ee0674072435782f200640a685bf0b45062e0c58d78832b156470340ab8b760d5a052c0ab000602920c7c18f032a0082508c48324524352506c19f174d1ee607687b893eb0b2c4f249eb84da3a724f3c0cf15e527962d484b52072183a4efce2302e12776089807a8bd717ac2d68ee493b30ba46c149d784de09ec19a49d39976127466449cf8a7e302a4e6d0ad023d272e136827d038102e671580b9088526e61c38fe880a709d402947bb8622321a37cc1e50f750dce19f8372882f29f420b416d810a05b2362c0f70d890a3637c828c81af34a406b49af8a923a0a4d5c02b237d014e13680529353040c74d49a78a8a467a4d2c0270141268601691c8933f00a4731499b867e4652183c303060d17668c98754896b0a1c25a458f84ce163c2ec49998b7e098a4cbc00d02b1261e0a2819d182905ce2018bba82cf059c0b9802092472fac07b8c2487af0f5c15e82cb124526161da83cc93070ffc6a749818b1a48d24bec3f101ee11d24b9c56f1c1125b62ac861692bb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xef426e83bf1e26301a1dfc3bd015231ec22c839f0eaa36fc0cf8f15043208740f88325073230c21dec0cf18f602a41c88355077a301c54e8c0b093a00d41fc838909be3f4c2548fc30c2e15fc45989fe877b11641cf874f1a8e1bb463d80a9077a42ec61743bd806a067c06790bb15920fe41c4802f1fa637bc7dd43418a8a1574605415b98f602a40ad8411170602140548c7b181240c43a786ed033e0d040a2802f02b90d060548c7b1812157481887551b7e067c1c5844b20ea1d3c71c8abf15760cfc23e8485043207c4045813117de0ef48ac423d810a2e120adcc7b0152056c20880851705056e63d80a902b61044604415b98f602a40ad8c2d18f602a40ad8b830e8a31ec0548ac1019e15741c8835503d63c4c74484e3208e3e1424b8e7d0b5e1e8461a415b833e157486a8483160a28443a787550b8e126c6cb86ed1b7e1a9451f84ed02b6133c1c184d5047a16942ea8ce307a20efc04a83408e8b157463d80a907161d143358c328e8b067c2ae8c7b015243548178483160a28443a787550ea22b0c563849b1b2e1bb46df86a5147e13b40ad84cf070613542d285d519c60f441df80950e891d7e2b1905a8e3f0fc46c846a3805a15747d7469d810a2e8a338d025024e1112328c4dd161517862df83cc88ff19c40a043d395723b9c6a7439989ba2be2132c3771569061e1e9871e81ef069c50640a981523de40c340a9873202a4786826508fe03dc054839106aa363c5028bd7199a356409f80431c96069c64686b484cb02a4786826507333ddc23f426581ee13a46ac85e10d4503de07b838b08a60e5c3ab8dd30206424207bc0a91e1a099405480f71b1e359c09f82c302060e2c7e787571ba6114c5d9831b028109961cc8f7701ed07fe3288532815307fc04281ff01520d541c880391656011c54141ff830e3ddc01c8187015207fc592869d0ebe2ec45eb855d005e27741328bbc8ebf061c05481ff164a3cdc01486af0d8e1bb43af89dd204e04ec129899724611d7e6ac905e8d3b43542a784830d461d54017915c84cb094c83a81010e121bb44cb8ad083ff02a41c88265010a01145d18ca916aa07fc6534265815232040c380a904ca3ddc5d1424f904241ea054c0a9051a061a054c1871eee1d7c34e8039030e0e2c1c883551f9e1d3c3aa87510d8e1bb46a38dbf1b363cdc3bb89dd0f3e04ec0848253005e3cec1278009000e02a41dd905108f223b23cfc03913ba15740cf90751e7642ec5e04777976600bc81f89e08ebf1a7401c875f010a2cac1618ba48ebf061c34e8f7707163f3c3aa87950ebe0b0c5cd8ba70aba06d23afc18705863cec5d2469d89d2061c5d5839986aa153c1c8879e831f063c4ac424f9fde2ed20c3c69d1e1a11fc1cc81870d3a033c127875f18a214fc3538c1517151d7e569803709ae43542a7874f0d4e365c5c584ed12e211e42cf83528d3b093c0ff869c878f153c1e3469d88fe061c1cc824f0d3a0e2c22c808513da2e2234ec4e903fe324c5c5424f8d3a3c3434e824f030e11fc7758c43005e068c79b86af202a1bb40a29187027d1a761aa818707322b4c627824f00ae033c23f839116622bb4628424f830e0e441278085172a2d540228b96849f0e640c38c4f17161ddc23f41879fae061a0ffc54f0d4d061e23f8187202a061c34e8399010a43543a78d470da60e440b681ff008a2a1c545812a83ff03ac41d87a4830f1a741cc847f030e046486a874f1b2e25c485e89f8830f0e6409d869d030e30545da82a7158a44540048fee830f0e6409d869d01d6024c067847f07220d5453284d7054e38fc6fe81f1024e341a095c2a709ae03ac3a7874d1a8e29040e481cf025604a40c3800503fe093c3af4a6594da2a924fccb9b13df135c3a3483b824e47da41cc3f91bc23a2234ec69d010a20e434e847f07220d5441d8f131e1a20747d0483b88fe20e4075869d07220cfc1aa89ef01263c346ed87a5174a405401e8127005e0514659813e90733bac34ec0cf073211fc34e8b1d13f23b6402489711f063c4c7cb8089023207a460a8989035a3edc291813b054e1fe441c84bb107527e61cc869d07220d545d989ef9536335a34ec47f0eee0e6401c847f1ea204ec6b3839106aa3e8424782631e2a1a740218e4b16621abc6438c848d3b0d54844839117362ed4129849d06ee27ba2e1c69d21010e661c585c30aae0e642f0845919e527367358e268ea711e47dc45c3a04e11fc2e190bd1ace04fc2ae89868b87170c23f855d0ea62e54621819f1c421d546df9075027e269e08c89708ea70d5401c820d08fe3d443bb8752930f11645a648219cf246423a9c55d07223e845c48b8d08f2067c41090fd20e9170e23f85c31ace42f409f838b08b21d4c5ab45c3841a11fc1c0847f041a170c3bbcf151829170e01c8f510aba0e2c78a85c3173a19ac5e045c386aa0e440678fa1091e00e47a8855d041a0c6c7898bed06ee311c4fc447f871603dc23f859b0eee1b5466685c31abd1dde23f80f70eee261c4d385c31881269e2ae8b1a930f1ddc86a80eb213a11fa3bbc47f0b86157423f80f70daa2b3c65346a1805e41d4129875f0e1111fe07b847f0d42153c2cd86a38d4e2ec2350c47f01ee1a842cd8c4c8d4311fc06780f70b362ec46668b1919ae2cc41dd8af3199d11fe23f85e18aba0e441aa879e88ff) (ReplayFast.packedGroup 6 0x5743758d29080e2fac87f8e6e8a3b026c602839703c205c4612810f09ba0e2477483b30776124c1e6844f0b6e0c6c81e87690c0e30aa27ac8532116219a270c1a7034631fa26dc1a7127102f605e87bf010a08142428c270ada193467a44858e66173c531423581363ce43df8205184e2af4560856d046911762c5905087a70a440be427784ee35e46c2439781521efc61340a980763ba426e8ecf01510e2e5d78ed918090d66578896a8643156468d42c389ba078449d423d841a03141d5416189260c8204dc38b2456026a0adca19011102a61e683b31a9d026e0ad809b01520e2c1c88b530479056e0b082c30152026c4e784e907220d542bd835921e21d543ab87951ba6056c52781f11ae2049c09888ab17c9056e0b082c3015243c43aa8dbf0e9e365c04d89cf02b600ec8b58353077607dc72a880482c302a404d82c3139e38843a8875d08b213a40ad803b02c20e442bd839706a60eec8938c3708c221621cbc75305850d0622c8c908587056c04d80a907220d541618045010a281461942c3813602a41a080a907160e5c1618e210eaa1e540da8c0885870e5c0ad8ee902c2033c054838b07f20e2422c8fd3073e0b0c54e439782c2056c5b3809b019e02a45648c331816124c23e85e9130e305a190c62d116d026e04d808502b60e5c0b080cf01520e441aa83211e2613441d585d115822a8453e855315990c860548397019e05842068321013602140ad839106aa0eac3538a58875700ec132409b81520e5c26d83ab01520e5c0b081ed02b62d9c067809b02360f4c1fc8a7d08c21744744842887a70e5c1c8858118760ce44e2409b82e60fe40988e0f1bc6022c3188e8921660824216809b056628021d5c15b072e0e440b080cf015210342c083ab153a185c7448e8f1a722cd21d5c7350eae374c0678161081a056c5b383ab00763c4c27183f901520f4c23c835310c62a5465b8de2881b0fe453e84610c4a174473f43d38e6a1d5c6e9874f1b2e0e5c69a80a9186a2fbc22e832501d605021d5c3f90262045c6f18639013642ca1cbcf1502c108fe0f0920882c302a41c5839102c2116411f8c2f0a8a01141cf8c0705871d543ca81b4847f02a40b0845906aa056c1c8823f17020ddc8138c071e1e08146168965093234cc793423f815205841c5833f010a08fc6168459180e41ec3ab8dd30ea21d743a78d970aba2adc55991911f1641c46b985e308f6120468f8ce307560eb41f1423f89ba02a40b08459010a301c83d87571ba6056c01980cf2322304c2498ee9071207842c5850f07663b3c1e94161858602a41c8823f047a05821acc37710a10586054834102c20e2c7e7874f0d8e02a4605895f1eb63fba0b0c38b1f9e1d3439b83590eaa1e546df874f1b2e38e4229815b02a602a419f839702c206d46bb8f8b09ae41c46b98ac307da0904206423d808a08f20b0c38b1f9e1d5c6e987510eba1d3c363845302b6054c19f83970786040c8938141014a27d40b0423f86aa0e2c7e787510eba056c0548391047e02142428377017e153c1e188c5224e15ac5c3423f89c208fc1c58fcf0eae374c3a78e3908a602a4604895f0786440c23a8db912c2049c1f58ec50c2d08fe1c58fcf0e9e38e4229833f02b615740a984f51b2e35dc3a6873706b21d546df8d47072e3e2c26b90711ae60fb4120823f081b11ec0d2840d0d561c4412b86ce89eb3f3c3ab8dd30ea21d743a786c71c72114c08183c32322449c0a080a508ea05841f789e489c313741c58fcf0e9e38e40ad83891dd20fac1dd8103220d136e2a7855d18110c862a7855918690906304848109d508fe120823e834b0694190821c89ab07843af449b8ac632d2242c3771e1e2e0a23ec3c91dd110461fc8f40803f005c00f43e989c2352a1e8c4df23090efe26c851c82b7056c0548c7b077e2ddc02183d117f61b6486a43bf877e02a40ad8c7b07a22fec86a874f0a9e2a6454b838b067e00d41f4815b18f602a40428bf307a22fec86a87510eba1d546df874f0a9e0e2c229841117c604c404581f11f720ef4261821888232dc45fd43e9963e2fe21e8c3bf18f602a40ad83d11e2a2fe21e8c2c3071631ec054815b16ee3f3c3a78453077e2a6454b833f08223cec5f143bf82b631ec054838b17fa12742a28ff11fee2ddc3aa8795010a451c5f9415b82b60e2c79b86ad0e6e403c1e790690932366c3a88fc718f602a41df8fcf032a0f443998c2d14fa30d21e8c15b00ae0d541c8837703463c421dfc15b1e6e0e2c6cd87511f8e033c6988c7b015230cc5648fcf185e0fe41c48fd3032a330a1dec3c307d10e5e1f784da82b70efc04283d1077e0ef41c5844b072e1d3c0ad80cf18f602a419f847d153a104479d8be488fb067c2ae83bf077a0e2c2258acb072d0f461df83bd0716112c1cb874f1a8e056c0678c7b01520cfc1e88ac908222fc42028131071235c42689188882338e47d6915909a20eec1c48f8f208d0f461de838b08960e5c3a786c71f2a3fba1dfc3bd0716056c63d80a9077e0f445c28f3b16022dd21e8c39100890efe0548c7b06aa0e441bb8b79037a20521dec3bd18f602a40ad8b8109d2332c1de835507220ddc63d80a902b62e0452c80cf170a12742a283f90712137c7e984a9069613d451143bd82b6021463d80a9077a15142ae8c071e2a302a1decc7b0152)) (q (ReplayFast.packedGroup 6 0xd40248c9701f601d435f8d57045e11642268c9c8a3b13741c483eb006a2bbc0678983048a325c28e83528c1302141b28c7c8b4b1694138cf1504e117ae80686b086cb0d942f545a5856a021479d806b0c1200b42d28f15019e2c3465e87b9006a19a42298fdb06a638c48254609819e021426e8aa918062fa401a83890aba3c5420088cb183a0d4c2298e2107761d3c71c91588beb1754615436586ca353a000c001000e1b1c4d445f38f1a3d522f5c4dd21be33bc5a883888b8f43043f945b398761fb219ac26b0669169622c85528ab316bc2ed4553a16e3fea270c55d12d9136e21c836c845f13742b1864912d608bc1a9405586e23acc62e80551a7d0bae26e8a1f071219a4175438b83ce0e2a242c59901390bae20082eb06a5108e0a28253005e2c1a1e0c02f0781104e0f38ae080d73c5403542e182e6183a138cae50da9027e04984231d4e37da035c06b013609c404f8f59179d01ae274806a813f026c138809f010a3312138c2e10ace13a4035809b04e205c4088809f018a13746a783eb00ea1afc6ab84850a1217f420983bb06a600546ed44858ace137450f866887171374767850b0a1e158c1c542e1813e026c6a783eb09d201ac13881710222356c35e86bf1b36355c1708baf1e6e31fc2498ee90776104c2fe8607207a185a170c09f1a9e0fac274806b00de137481684550c2e158c26d8553161509c604f80c504e2076c2424271813e026c274806b1ab61af46cd82710f122eba138c09f1a9e0fac274806b09ba40b422a86170ac6188c26d8508845f08bc284409f813e13a4035809b0aa60b8404d84e900d6027c2a98d4f07d601bc10684dd09b6142c28481e70c4609c46878c9f0ab61382138c049020e356c36086f30ab200b40cf8fbb08f209c48234559994a113c2ad844c8aa713742a98d4e85c30b8472c8bce85c3353c1f584dd0136083472c8ba11ff61b043798ba1005a0e5c0de806f1f7611e4285850903ce17f417482e10c4604347e488f911e619e45ea44db89ba353c0d88a1f1f1d11360838d5b0d821afc6df8e35064a086c7d1813c813f136c2b1853909d201ac04d809f089a327c2708d0e889b158c29c844d00923294293cf711ba114761dd8107191d113626e838907d6113481644e1805a0c940cf89b089b713a40358563041a137404d83891dd22cfc1f58467080e343c192845b0baa274450484bf83c20ce2203c44f21b23ba204fc09b1a9e0fac10683970ac614e419f84070a06027c04d8e5917aa2e840168ffb1ba204344d886bf03e2355c25f83bb204619cc20944bf9e6a0d4a203c20d01360e5c770409f993e2f3c0168f37028a010c35780130cfa1bb404f87a887a7272c3d683d2817b02f436043c58a4e10ec6b8437f813a17ba161c2c31d8e3ba21acc4db033e2dda18ec87720a10bae830850884ef113c08185d5155e0bac1de424792d61422122c407071102f66df8fe680d702f403582050112022c00a824500fe01f40ec89c0848b0814044803d011602146168b83004e0f0c72586af02621b1c1ce8bee80d702f4122824700d61dfc3df8277215a0b7c68181bd063a3bf481f81a319050c765d98bdf174a067c19287fa84ef1efc13b877e85df156c18e42779a0609da175c75d0dc509de8608c3b1da101ae76c83751d3e3a340354247848a302461687591706069c013890d0d5e1ad43638dbf048e3f9c61a4247837e1924231895b17dd091604d8c271a16331c1228bd1004e24343598e35048e42ac09f424781362f446638027121a1abc3638355048e32843768bd1008e26f2123cd8f037e31b2122c09b1a163b646fe8971024e091466881e8848b0f0c0ef8113194231b4017839d1e5239ba11acbbf027505760bd84730d3d02f60ae823516aa0dfc042809b16fe009c5fb8f370346051435786ed02b2094c05e81db02e108d60eb823482bb13741aa815d1a9e09142b283c51b5213742b28358848b026c123827705de353c12281bd013613741cb82eb078b147482843b391f223d425f88fa85d70d543df84dd013605c4247850712d6098c3c682eb10190e5e2708baf033e2e821c5c5ed0c650bbe6a7824506aa1efc2818fa085d71fdc16287f884ef078c1cb42478072137404d833f06aa07944ee8ed9140a091c50f850b08f219a452b89e7018a2b6401e819f0789091e29c81e51db20d5450281bd1cb6026c12384e106ee252a123c09b06aa0e2c5d08bd5033e00bc192821d21fa2782122cdfd12e2037408f415d89ba05742b28d4f0aa609146a481e70aca13743ac8d4f0aa6091428486290c46352417382e9048e3cec59b4247837a091c26d88f511f212fc2eb88fa848f2de45bb83b3170d091626e8565143e1d646a78553037a0d544b58277048a04944ae81e71ffa241c47785eb098a2422122c56506aa13744b585f51e760ae42b2835509ba25ac1238507023a1924334824504ce0cec17742479ffa188c3348f3b048a091c133811d06760baa2a9c4931dd214762f985088767156c48c415d813614745fb815d16fe3cdc357804301360cfc6b480931e762faa0aec553013630145fb819f03ce13741c48c25028a057482383b3079a18a42d8903d185617546128c2b089a119c42d455381362fdc602819f1dc213741c48c25006a3b3c0a2815d0b660d4a0aec02f09ba0e245568ab108f2) (ReplayFast.packedGroup 6 0x78479d8ee900662cf478a83890802007c09185e11c29048e47e864f0246236200fc5e1003d104e26e81950a11102642687fd09822142163c0dd06ee0b1a1ebc171181e04ec7a18bb881bb014c77980dc856f014415b40dd80a606541eb81e301ba3b6c24d84dd0812099c1398175019e2ab42c781c10a1203fc6a7841d01f1102602980dd22722d9c02980dd167222f21ebc05301ba137489c8b390a16143c0ba8f0081bb014c06e81e1167213740ca850b0a1e05d431486190dee44e42d1437d880225a200cc79d0f36006206ec0531ace014c24980dc859b23bc483821512010ade0438b6b056d09c613882cd0cea199443542cd90ce198c43440dd81ba0b341be43b38862353a1bec33912ba04942d9436393d63482166c0531de60bf42b182cc85fb137481d42f585fa0bd2166c5ed09ba0e240298b39143e0b0c30e88231aaa3ba2163cf0f00a50b161db802084230b1416689e9058e27c2107c211125a23e4107891084230d8c109821111e50d8e4788215121d0b16499891f058a245a17ec3d71226246c160891485eb05c45e1845705e50bbe11782ee85e719b45058a3b0cba2822178c5d122690bbe1478bc2856f05d4801864d0a4a443a147c66710d909c642188450cbe2122117c82b10660b041658828832b124c02940fb9216235447f40f9876603e426291b481f3250c260893c81bb3ce4029c05300d603e411780dd168e2d0c07d40dd81f2014c0358cf7032a01ac07c805301ba396c67e8c95045e2f140d18b551976040c7f3870d155d0656029817100d603e464a822f178a068c06e8d4f16aa06f479d819518c109160888269060235d417a411185e60bc41478d7481f33c5408880f8832b0adc0ca40f99e7603e402880dd14ae014c1178397037a09c408f89df18760ce447940fb95da0372029cf15022201ac07d8053192e08bc06e8b9f19122d5463e81bd034e157451e824519390bae2fd82b284e303742b1803905d509162b188088223367406e40fb81ba367406e8d4f1e760adc035805316aa08bc07d8bb9171e0a9c1228bac81f709c406e8d4f1e760adc035805316aa08bc088819d01f6318c2ae86a084e3037401c80cf00a608bc0358b2906ee258a122c1bd033e1fe20cac2a70ff1044662482a7037a068c3fc40fb8636114c2ae8dec80a708bc07c80dd1a9e3cec02881bd2272033c26e803922c219a4200905105d60f3405f85630b7e16c419c82a301f60db40298437076e064429b40fba2c244e42538525150103e677580dd832a03745fb80ff022203e40ca822f04e201ac06e8c95072e2fdc5d08c7f130630fc01289e700ee357407d40f9832a08bc138806b01ba3254088839717ee2e8401280f8822308bc138819500d6037464a8c7f17ee2e84088853921dd04460ca80dd17ee08bc5d08271193e01ac64a81bd072e04444f382fd187e3db42264111832a03745fb8c9f02e20444138819501ba2fdc1178ba1004a31fc03886c11b7e05c41cb82ef194a158c0de8af713ce137432581e70a1609142288c3e84e3065406e806b0f4e325206ec19501ba08bc0358c1b00d621745e240dd9e2a037207dcd4f07f60ff41f5913906c63394138853906fa086207cc22f0f4e06540b88983082603e407f80770d821af46df8d9b05de37dc5ea40f9975e312c07c8e9081bb353c02890030ef2037429284da81bb08bc3d381bd032a0e5c06e80fb180a1de40938f3b17d630945bf84dd1012156c61586230a1211e44de87eb0dd503ee0f387f481bb08bc3d381bd032a0e5c2518bcf01ba2e4407d851d175e01442048539201a3742204c02d00ee1b04379840917aa156c293451d832a05c4016822f172203ec03b86c11b7e2ebc26e82ef17aa158c325845081bb08bc0ca87a7072e06f42518baf14f6400c0f8851d045e065406e8bce8a3b147417e44a3845e1e9c0ca83972389102626e862313ee142217ec4dd227209146a785090c52188c20482fd09461a7a06ecd4f032a05c408880dc8a3b14e46e840dd8ef203743f24451854e079c4c4894684e31374138437d83e22a4a138c5090c5a19420cacf15045e01ac0ca827117462e7c5bb87a7173613746a28b89089603ec83d8d890e9d09c60ca827117f201ac64b837d0cc232021bec271032a01ac3d38c9684e3065487084dd1a8a1b145f14195845e065413884510a3a0df42f58bb08a3b217413844f78c461a62228d0e104e1113607d83f1135909c6138822f170206540d1837d180e400c2ae81f121410df626e8567040a1e8c608843b071109c6225819504e2068c3d3900303e20df42ae916f20f50df679d86c517c909c60ca822f0f4e400c5bc81f1033e15740a282190e1236fc6a3875503960df48584195889a0654035822f178e0e2c8e38cbc832b1134117819504e2114c0168553019e01ac26e8b0d071219a479d83eb189225546cf87710cfa17f43a784f70a1109c60358bad1ff619f43a7827108a22f320cac19503463ab43684195805a01ac8978bcd1fb619f43a78194889b08bc0358b7d183a13746a286c517d10e2e26e8567040a14cc1c483658876022a138c55f073108be13882b51e2a01ac1178c1b010a32ec64a802d19ee3f6c36086f31b7e137401a819f1fce3eec67e84790ac62bd41c5422f84e20d9403585a50c122fd478a851d187a157426e838907d6))) (q (q (ReplayFast.packedGroup 6 0x3082190c3910136307c0058c20815f003c06280af07a20c82242c545202d0c86242850b07f20e240288459017e36ec7d890990d7a049c1908d9b0eba1e8c2308df71f6e199a242c4850a170fe41c491391fa6137c1fc913900a2400c3bc8fb706da0f542198f190c4e109a242c3f9071213440288c33071a151422c839f0eaa1d443ab87951b361d746e98df70662146c0f887a3024e04c409c80eb17dd11c685281aa87a302bc062861d07a10f9e30d811a87a313a489c805107f20e2426883d10076121422c854f073e1d3c3a88d970eba0f9c1e7847087cf0f9c1f185d5077630dc2308590890b0f4401d83f9071213a4028850b08e30db419e8fb7117e11c401087a304fa139c09884848a170f441e783e5a1e21d3c3a88d971b361d746fb8f6108f2130c74783bb07c90f461e88ce117f90f461c8800a815f03142b183d12272014428580af0c7a447468b463d80760fa431e450b87a2142c42e8ca887a330b489c805107d211641e8839f0eae1adc6fb81ab03322fe401d863d83ae3ba4249877506ae0cf439645638ac618760128a528c33153c1cf45638722002c617450b9a5e37c2228c3d50c9608421b5c5d106d50c862a2832085e3075c249845105e20ee21e8c545185d068604980f504a61d0a007c00f19e20684285839100a62ecc2a7844b07a2196c5c543d187a2040c2298d4502620e440298bb30f4602fc2a7852307860e7c5b7856310f9142e678800f03422de41c880530c322eca0d0c00f19e2142c5da81a117161514225865a8343112c0d08bb30a7e41f43a78e391b2e121c09d8d8f13f10686225803913ba04ec0848cdb0341142e0078cf10816112c5bc8bb5071a300431e446f80521d3c3a887571a8e366c6e9916903e21872001c003000e3f5222ec0e90271054601c807d0c9a42b40a88021013a32e4285415182a211bc22e466b823a2cdc30446678662236a314c7ad1c390d0e50b8616801f33c40078343013600e403e80e90f7e07640b68eeb1792135c229854f14850d0e04d8b7d0c52114c539839100a60d0c5e4462996fa114c5e591370c510e1619f83f109a60e1436b899b0f1e1ce424e87ab1e4a146400383cf0c7619c22c7c09b1795003e67880510cce1efc01c8f0d1dd6376c0ec807d02da03a4225828d0b1e2f741c6800e8ccf1e9c67886610ef2049c3338b850e3e2e5a333c66708963ec2333c38d16ea15146a9466580162e0a331c2bf1729198609887788cbf04c45dd8e028cb737fc4be46518b422e0a007c13f172a003c5d2464b80360db2304c0bf0f8117e62fc860885d70acc2fc82ea8c733e048ac46378c0634f2319cd2f1ab518a62a2901281a704e437086e30da6366c62b80d28c3b016c7ae81388b1f18342c743c1867e0f0230cc54f1bf5003e1f884d919563544007871a8c1f3fdc7e281aa8b1f153c2c746098bf60e221ecc33907b113ee0248c0d09f601a22f8cf770da9154e0cf84832299126604d8553197d02a60f88499015117868158c968b9f026c60e45a5806606b403445a38762109a2cbc0210b3a05422c0c58100a615fa2c9c19f1f950f5e3a78d4707ad163e5218e130706382c1ca4367821a180c6ad89ab0d7e0e0c8f142c586ce424c162413382660d4a2c3c09b1a010d6e1b890df19de012c247835b0799159e58b90c68ac7044c09d455f8136300a2a9ca2918f90dae2e7836a8a6f154410e424fa17a093c09f4531983e1a8c64c42479e3a138c1ff90bd16ce3a1c43182468a5f161c2c94527a32200ac6be45258eb6392a28ec96712de0af44bb450f9f1206fa248c1a70921142e828806b8b1a3fe202ad0df19de1efc62e805500d513ee4f18e1a80ab05bc02a44db907a01ca26ac4210efd12fe0808872897b3a0443244b1818e02aa253cce7129d128e2a080e489370a5414f817a89230864751870a88e70eec015839c88af00ec2f6863712f62d2a228c20d018a075c5b3849308fa3c82226cc9b04a6337a21bccef00d6437a209c325081307dc5888e3c87f7045404043d7a1762fd21e8c09b17590c1e2708306878b35bc44e42718bae09c2178c26f224a0bc21dec38707fa0fec24885088773075c53443078a86156c66442eb85d60e2217acb3f1dd107fe10481fe831f00d40c742c7889e0ef20dac54703690b0e78a8c92848f0fec2f840199a720062055c5d1015508a63cb805280cb09cc032421188020ee20cac48b07a105ae2a0865a82c70a1c25e415d8a8e19aa06ec38709f502a6029853080d70d143c9406584fa271a029c05300d602a42b180dd058e137430e86211dd23c3c49d8065130a058a06ec21100a602a42b1819501ba01ac311862102d63ba478780330d3e05742c5912304d62562108c19501ba01ac05486230ac6014c26e867b02d600cc2978473096205ea0b5c0dd0152158c0ca8377081102a6035805302e63c5416185050151048e137827f038101ae06e805300d6137409182470ac60e64324830703e225ac4a2852f167a126c26a816b0a2211cc2568597056608a44ab817b024a00cc1bb821107ad091e091805309ba26cc0ca84bf0a1d05ae2b381d70a21048e06e84dd0246158c32482468247014c26e82c7032a2cf420980491e2a455c23381230f363cec28781731a9e0ae40f0816b078a048432782f48247014c0ca8ee9167e0b1c06e84dd0a1e) (ReplayFast.packedGroup 6 0x36fc83a813f21763f9c5ee840d17bd02be001807901fa02d412f855d17ae112c87d87550eae36fc6e98247015e04fa123c0030aba363c123425f80f203f4001903f0aba2f5c225805121f61d546df821903e21c3c123c65b172901e605a80cf0722014c001820d22721dfc3df885500f241420abc20d17462c94069c14502ad02d600180cf01fa02d45c1885f17ba15740698dfb06422f5a069c00301fa033c05a8b830bd62e9205ac05101a60e44029803b1dd2124c001820d016a400c314858b20160db41ea801f1af64072069c50b0722014c069900303e2091c330800304be2ddc0cf917084bf1b0c7d7802d240d091e0698003071a2e145d380f71ac1060659b8180846308340f581a71dc106ae2a5916f218d066e19e8ced095605ec0bc826b0b7e078412f40fd8006400c0f8855d0921034e2ae800280f3014489c807920061de480e8b6b1f2e32e413585ee815f0c6c6c340a787d60e22007c3e902623bdc21e8f7f0115000e00180af001e2ec407e8459014e066c0628a6d048e2e2c6b38bb30a9e144c85e813b14d6299c069419b800602bc0078bb101fa029c6b38bb3176a14fc85e83910af6116405f88dd08c20372053c003015e0e440538bb500a62ecc2a784591bce02bc053800307222ed4029819b1765029e05780031736003c5d880fd007206ac5d98f5101b6000c057800f176203f401c8f51014e04ea0d5c0af00062e6c22c84da8337365c4fc40fd815e000c5bc800f17620e44062809b175a03f40298bb30a9e135c7d98321173503f60578003176a0e341188b78800702bc1c880c5033600e4001828501fa026c58682650722146a07ec0c501fa2d9c85e913900a23c4c85983d5017e0db453e851f09c2037207ed1390722014c06282bd190606ac22c8d9b0ea20e7c2708a7d08c20fe407e42bd8722014c89c80c507f23c4c74484e320a23e1473f842d08c202fc08c86170b02153c475860502750a160578003001e066c1c88053199a153c26b8459073e1d3c3a88d971b361d746fb84ed038f11e4261831c8007066c05783310006359c0e383910af61ca206ec339187622e2001c09b01ba330404d8c7d0072000c65f8f510276036c053c0bf0b21000e2698029071a026c29f90f100061d3c3a88d970d8e366c6fb8285134a029c07583bb0ec6312206ec3d1007244e41c880c507f23c4c2b18f5101ba3f4c09d80db017e11847d5857f09c20ce408a918b05790f4627481c707a211c464243d1872213a40e3857b037a3c4c87880bf0ea222343ae881d20a2238c1dd84c31a450cc60cd80af001e0f441988d6719990cc666783d1013632f487887571ba61d443ae8d9b0a8a014422c8df7066247ac0f887a3024e04c409c8c4d01d203bc854813a87a3333c3078c80833702bc242819b09322d9c1f2839100a6031404d8c03161a32fc305854f091a0e4c1e889be893302bc242819b07ca0e4402984990abe0f9606283210722014c0f5900886432d9c89c80511e26400c859852b0e59066e057832107ca0e4404d8c031982066c5028cbe87cb02bc242832107ca149205ad13900a22d9c01d8ee908fa3f4c78c8389236e284c1368279016a129a292d13900a22d9c06283f920060e247db836d07aa3c8c6048cd3038e009487943e5890a0fe4801838903e213441f280250a490f960288485064202bc80183f907123edc1b683cf07ca302a190c485015e0c8404d8c03223a3302190c321018a142c2b1cc830c1e334a190c09b0ac60c84601456387f2400c1c48fb7037a13a41c8857b038e07ac40e895313b612dc4ea4485801e02bc603809b197a12141c88053199a009480181f109ae149603986c10d7a35446cd8524890b02bc0078ccf071a1214603451b80a60e02237c14521b637da190ccc1134231f2057c0af001e11bc2b183210b1e026c1c88fa108f2014c01c89b517722f24786851b173d163e1c88fa11e1a3bac40e8f12864302bc237858f01360e4402985bd16fa153c0158a29173e0c84305458f815e11bc89b858f072201149158b7c8c370a9473945bd81362f222b1c09b178d11be3d3846f015e0fd47868563007226d406d80bf0b7a164444b45bd807226d40b6459184a61f2a15ec8ad11720af445a4563807226d42b18bc1174e120c28d456388b241f43ab8dd302da04041fb451b93de1bd448e44db89063682237c7a7018a003c057846f0a16136c28d911d17b9146e15584db89b6142c5c144db970a0e44274866488df1e9c5c0911d17b10b2e0d1888c815f02bc3f440db84c60f2c2de40af81b602ba160c1dd1025036e3bc90030f7e3c34775877f03b2088406d822307ea02fc165813f0f9e1f3416082bd063e1f843e5882f04c50b2e2a787dc83fb0b2c8e940d183fa03420d0c99f0d9a3544655412b83460682069c12b073d02be057820501a611646d18f5d1f610f4601280731bca19f42fe874f1c3e39fa190c47909b5034e057800f06420e443d380c501362aa41d58bf5005211641c880530136307c10283d1024e04c45f480eb01a611bc1bd883087a30e44029809b183e0234707803d1846016c7e28d0886430e440298c2d0a9e081404d8c1d0f46049c22c839f0eae374c09c82050f4604c459b40af815e0c841e88391140a026c88e885d19350f4604d911d05563412190c3210722281404d8bf50c1e)) (q (ReplayFast.packedGroup 6 0x2d20fac0cf0b9e071c2ab83c71b69033e03c8003038e026c554855708b2033c1cf874f1b2e3c4c74484d11cda411a0e3c00308b2071c4b88dfd01d2049c5b48618838f02a42af41ab856a000a087c3c306cd039600689a880f70f0c1f140798152039403d809b00f23c1c660407b80f2043c00180e500f6026c4d38c20821f01e404d80a901ca33042ae810f1cf23882072c09b035601e4054854500f603940fa8d67071a11641cf874f0eae19f46e981c72456464460741f5800601e40548c1503e903960678003006a3d440fe8b67092611f42f480e5161907f600180351ea207d61c6922b17ea40ac60141ab80f602a403c81ab03ea32fc22c90fb049e1d3c5888c1e83eb07d423c8cb083eb01ec0d581f5217a000c0548545208e0eec83c874f0eae365c3638dd3066204ec22c810122a207f405241f5815201e42a290790e9e19f419881c79b76300a0d5c0a900f60e040548079071a06ac2988cbe83574474658848317e902a6042800280f701e403d858700f201ec054809b0006021465e8459035630746b385e08357000c0428567197902a604d807b00f2000c0428cbd066233fa03dc09b000602a42f88079000601ec0428cc11842418c87d40a9813601ec03c8003010a114c6608d050aae3ddc32d8c6680f7026c054838d00f2000c04285450356440403d41ab800617c40d5407b8a8a114c601807b181d06ae03c8003010a1514054838d0356440405a41ab8a8a0e34229877f01d20e543ab8dd316e6000a05acc03181e397460f40a9813618cc03c8003006a02a405a8c19000602142a284e9071a114c6018bf5218e3ba43a787550eae0eec71c86c70f2a374c13b8103077e05040528677082a179c4fa40b5871a000c0428453016a1dfc856811318fa326461e90c707e2097a05ac003010a114c6018c1f218e1d543ca854b071a07dc8a39071096e06aa054c003006a02d460c800302a601e404280a8816b01e42a2838d0006021422983950e9e351c85d89ed197d02a62298c0307ae431a03dc5d9218d01e621b8002802300347b5400388b200446dd800300f2155c6fc40118022099404d8b7d08b2099404d807b178e02a453b8a7500f2000c2ab8e8920a20e7c23c916480f7112c03d809b04ca01e4001855709d20e445dc8061016901ee04d826500f2000c2ab807b0e9e38e40e38b9f1b1e25f45c741c7828a135c71c8d971a8e34d48b481cf08f207c415290511d160eec8ac8b8e8153116404d8265179644dc001807920521d546df879500f2000c2ab81f720e2451c25b8218814f120c5ce401184ca01e40088a55200607c40538b2716ee0c8400882650006400c0f88079014e2c9c5bb803b09ae155c2748b81089641ec3a787551b2e351c6df8d351ae619446ea81cb0432086c23c85fd16f62e1c0a18199062a19240bd829504b20adc34a40a784ca00441a08b84802344e402880790006155c2748a570022029c744905108f202a4224916520f502a689c805114ae3a2482883f91cfe10a42da81190589029e00880790006116483d874f1b2e1d546df86a5015202fc3ab8dd30ea21d7428982650aae34d46b98479090241441dd80a7174646440e39127177a08645ed81df03ea19242ef88a2814f01e4008800300a2116483d874f1b2e155c69a847920a20eec71c87551b7e1a9405480bf0eae374c3a8875d02e6455c132820d090e456418e80a702060acc5c6840f1d160dec0f881c722e1029e03c80bf0006155c85481df01d2440c2078127014e227c29187a2863b06f45ce8b890206044c0e3886e815301e40018557041a0e44241819f063a132410c84d1015100460088f1309a20d843a78d97063a11641b087571ba609940018341174e42f48c88bc086c301e41b08002802309940088bd90683000c03c8331995a1d543ca874f1b2e0e342ab8d3503ee451c25b91708023000c225907b00221d3a18ec74700f100466cb8e39089601e400185571a6a11e482883bb22b201e46cb80030aae34d423c905109d20c741328079000635145cb80a7071a004218ec74b0b16139a162c3f9216639fc1ea8a7d13010af60138ea91bed0a1687a82c51a3a1c3a132d0270005097e008874e848f031c44083cc821f026c66e8cde81a73bb470a40b580f2000c2ab90290e9e38e46cb848680f7000c708807980f201ec2de809b01a6359c05a40d380f601e45cf800300f201ec0cf839100a6034c5e540b58722014c03d8079179644dc001897516f901ee03d810f016a091c85e813f0006026c03c8b4f019e0e441d583411a09091e001807b021e32bc05a410f821e01ec001809b00f2307c05a8b4f019e0e4442f83ab1a09043e03d8003013601e460f91c7193102d604d807900f633c467f407b8006026c03c839100a601ec05a810f0072359c7a88c9b004e11340ce846e821f02d403d800300f208341c8854b1f42359c0d381bd20e63c4a072c38d12ea2aa203dc09b00f20e44029807b19e2340203dc07b1ace02d203dc0b500f2000c2a5809b00f6039464b407b8072026c5188705021e03a403d8c8881fb00f404340b5872201e4502839100a6000c04d8079016a30841c880530136471c64d40b5800601e404d854b10be03945fa40af9f6e0e2203cc003016a01e40578459049e03f403c80af0006033c5d2855d207e43ec3a787551a8e) (q (ReplayFast.packedGroup 6 0x7dc098843d00f21f220cdc2d9087a047204dc44f09d2041c04d83c3205a356c39088f707060fbc36086bf038609dc0938d511c6a35c40a081f11c9a27d204dc10700de1824766811c80f314848b1403782e200dc04d84b10992113c30684d300f21dbc6d8853b09dd026e01b865f02e2113c04d819b03572cbc4b8419b82e2066c0ea84e083370c6c084844f0cf62cca04dc54b0a9e18ac76440378cbe06ac12785f10356197c1278171063a009c01b836b0d1205fa01bc31d0922014404d803703c61a242498ee90e96162c0cd8df706da06641d8835681370c7401382c704a6026c0a286cd0de6000c0ac40e381c637dc09386af0f46351c91041ab8cbe1b642f8817106360424227854f024a0f0c1b1858b06b612a41c88547093a06aa1b1c87906c6249a36cc6d9017e281438e46d980a205c408486d9017e0c6c22781410dc61d7401c871d09263ba41dd858b03363a9238ec003191506ae49f892b035624d232fc06f024a1c74015844f1b7640b435e83f10d92197c1e3471d82e2041403a86bf1c6a42aa38dc3f706d51c4619884ab1e1211ba386c3f1067e0e3c8d041c98a8207dc2048075062a1b0435c8db1039246a47f541bb83761c163638d471eae028a380c4491c6a1c7237aceff02f91b660b8812506361fb475587c08daf31146e484ea8cdf39a45e1435986b224e22a9c31b0c1a154a278d20f15c511fe23c80ff09ae1e0c278866f08fd1b56092895d067224b2054c4c902e20c6c24280a909951b160b8863506721b1442346d18c06070a367cb3f1a724142362c6050c1a11d2059c80310160f841ef87ff100202cc3e2422b84560f420e1c10d0786070c6ad436787860d9a361d1d50edd1ade4ca879b14711ac68458a2a8d5b175430186ac89d7180c27546ad8a9a292a1b3c54d06cd1a666d58679087e26041d88f668ab304842b284dd0c3a0ba4284429b89ba159428486990d260a6c2ac4689889e0f0c08186af0d6638e43638e3516d907560ea90aa8cff3b0c22f89eb0cfe1a2421f8ceb06de362a355cdbb00561af4364839c8d4f041c39042478b16091a0eac1d50dc51a8e22d844f17b51a86090864f0fd91a463f883a10fe519ee71c860d19aa286a2a9c5510aa5127e1e18103089e40b447b8d5b093e0fbc35f81531c6a355c557814113ea105233cc45f07f239c485a4677890626f233ac8b308b619c62ea88de8cdb37246dc41b38a9a06ca275c54d09d519961e181030cc9199e2dc8a4a8ccb48546e18db88cb737248ac46519e1a00e403e807f03b2047c6a284a10c97207482844a18b16128212ac25501cd127e26d80ff0056113c6ad902d0d821af435f838307d635443648e35028a26a409c849f039d191e38087608c7b447c67f434f88b6113c23a41c786de3b540e3834e8c671f743e883a10fad18be24e89308c571e1c6ab80788c530f0c0df8f81082913ee16f84fa809706c4025407b889e01ea178c16105e106d61c781b48c4f1ef4029406584d6019230ecd4900a5186e6d480528c3334b402945658aca014a177c69705dd183e1e5886286af45d41ab460b80762ad200fc3b5003d0e1629d83848beb0fe46298ef48b7317b431744cd967e34e4747417d82f23bbc0be44bf893a133219ac5d52115098e08a817104c612fa181c3030669098e13185b90b7e45522f5c4650c5506ce01481b28bcf14ec5c1415d871e057226ac45f0855131e2a184c6872f135488c400380060e5a2f0c0030be9177e0018eca8bb3000c4e945cf8006248a2dec0031489164600186468b1f000c62a458780062b6a2bfc00316c1159e0018d108ac7000c53f455f80062b722aec00316b505c600181708aaf000c556454f800630a22a5c003184d15160018b448a7f000c5ae453180062d02292c00316fd148e0018bea8a37000c615450b80062d8a270c00317a1136e0018ca0899f000c67c44cb8006344a264c003198d12c60018cc88957000c66244a780062c4a24cc003161d12460018b14890f000c61244858006342a23ac0031a1d11c60018bd288df000c686445980063452229c00314a111360018c6c8897000c6374437800630fa1f2c00318d50f660018c7087af000c5c843d1800631821e3c00318950e7e0018bc4872b000c64a43918006306a1c6c00319ed0dae0018cba86c3000c5a34341800633f2198c003179d0c860018bd4863b000c5d742c7800631fa162c00319490ade0018ba08557000c64f428b80062fda132c0031945097e0018af6849f000c60241fd80062ac20fad02b16ed071e2c584b0829300e40a4877e836717540d1848300be132c26741ab8d221602054c60707b1026e0848b4880f30f0c0d940618e1e045c098861b2295000e00190e10151000e04d80a9081601e403083910006014c15a8049183e3ddc4b88dfd1f2e033e0a8811e815306ac05480cf013601e4030839100a63c1c65f40cf8006026c15a80cf00c202a41c8807900a632fc60f8cff08b2093a067c061072201e40298003056a307c1618cfe8097012c1b8836b006a2ad4700406180060ad415581c700c2155c22c800319e6388205ac131153e1102030c1c70136155c06785cf00c207d426b82bb154e2a8c6da874f0ea238e46cb86c70eba34d46b9824108f617fc08183c308ea0b1c05283ed20820a2a030c3910152026c03c805300c2) (ReplayFast.packedGroup 6 0x124042830f1c3a01b2067c035069a37f4098808502ba3e5c6fe803700a6033c0f58371006a0124326846d05410f7644d889907ba2282150c45d023a241448183dd10e20a8448440cf809225c45d580ce88db02dc2cb8e2a860f17ec38941d18c023f8a0aec035208e021402481d102ba19542c088b3060e021c0428655067230ec50a89fd08da0f84503446d810a195419c843507f2285c2f685b51e1618c20aec1d102ba11b46fe446f936e275c78c446d806a437c823808502620fe42308fc30712109c214846d0c3e125c23780b7023629f460a446f809200840b48ed9023505766fe80850c2e00d486f8341116616040e88c3b06720574265855113fa28541ee83e1140610cc503415d80a63ba422c815d058907466fe81311bfa122c4d381d10a36049c1ec80ed08de1124390446fa08e02141fc838909a2122c4d381d10a360f640768479084e18b423741d18c4a0742245c0850caa0c1c2ea848a860f0c1c0298480891700d432a88b3010a19542c088668903156c2a684c888df146c26586170aa236ca22ec0eb01fe148a201c02f0aa2164a1fbc44f005e0fbe1e18b64875b0c6c08d87ec85ff381435c87370d821e546d8802b0216134c527838f093a47b429d90571ec23c946e285190bc60eb423d848105fe1902198c44b008a0f4202acfdd0d7e38d402a4011806e00443bf83f701160824201833107860fba201c11305d610f21fbc331078604c41f7c11f07ae113c8568b65005e0ada008c52500560cc402984e11ab61b0435e8d510d92004404581310cd50f4e0298036873f01246fe8f9702a200da1b1c10301d60f920abc15704720d8c3ac84aa86c7021411cc15717620cc411c8d4d17ae0d8c5e380650a2612bc24e8cfb17b617543518a37099a34e45d18483146908e611c8bd706c62f1c0ab8bb106620194289846317b614f4257849d066202fc47283a1118508e61b181571762019428984af0662055c5d8921917b617542a18363178e12742b9839f03e2291c3cd898d04710e7e5ed815717620cc42b98363178e0e3c24e85430baa427c52384cd0d390d8e1988de906de0cc21aec5d5141e2634523421b8cae06d20abc1570a261d6401b41578a8e0cc4289815721d20ea45e3821b093a013c91e415782ae2f5c198820d0a2615e42318331074a0dbc0b58bc684370cc40ab8bd7041a02240f8821b0dce1e545278a33178d086e10d8b81010e1dfc093844908b9086e10d8ba30b563fea10dc15717ae086c3608db11a6e11e43ca83311ca60dbc1ae421b866214040b5873f178e1e041b790f71ec1055e198815703ee086c38487071a8e1d9485d8ba30dd20d760da8bc682af055c198831b177a07841928bdb0ade188c534419586ba0e220bcc6210671057e0ca814d0916057c25283d302f10d764dc8357087d0d6e274820d081618d419c8c3b0dfe19ba05cc59908060d5c05c843e86af100c2e943178b3a139c37b42bf87e22cb462242af9b92479a146c0751a4e3faa04dc1a304c900de01b809b055e0a342cd82af88de0abc022838c855f198423782af00161212157c085090e0f9407f811d017e0abc0b881db10e10abe15d82a71b2a21d204dc03701360a3401b859b0137026c01b422b8a96002c2a741d5810a138400584708137026c0e4883700f1026e0288f75013601e40df81c98a9e01141c84079810a01e20dfc0251fba1af47ec822a81372cdc042809b0a4a148c22781be8137021404d83d7078600ac2278b648137113c7ee86bf1c6a0fda03cc471008a0e7a02ac44f027100de01b80790e2201541c684ab1df211ba03cc4ab08de121c07f802b03aa121426985411b76373c6d986c10d7e169c6a88e351d7201e415d809b019210248028317055d026e2558487090a36ec35e86c908de03fc01583e5023a024c050824d039101e6255848703aa121404d846f0a8201240b8807906361b2c0f8870e83ab026c243802b01fe12ac237835b071a3df403b409b817e3b340c04097893a264a03cc48709560f94242901b0d8236fc2378541139a05c201bc03700f2025c264844f0786040c04d82bf078e044c4b880bf03a90afe25883f122b22d943b3802720ae0c74851836a8137093c04d8049089e0f0c0158b65057e0f1a04dc24f063a009404d42bf9b761b0435e8d510d921c3c008c9a903e20042072c02b1b761b0435e8d510d9203946a04097812e00d40564277889e113415f854a812f00dc05f82771dee025a0eacb5f10f1025e227809708e2112c0dfc3c30c7206fa04bc03700f207542a08103017e09dc1ab81df012d0d5e2bd889e84ef06044fd819b0f8d075622780bf09c2009c0ea8eb70d5e1acc3638e35037e26a4853844d011e049c0898e0283ab0604071c49f0a95025e04b902b056d025e071844f04ee134c2518437072a0fc40ea81f7067e010c1c786af012e1cba13bc4db089a1c3426740e3889e038c25184370e2e075671c8d9722b224bc69b40e389b606740714079806e01e4258810303aa2b5c127802b06b60dac2ec838f00e21ae435e87370d923d941ae41d580f2040c1e1844f006e0c74013809b007227741e383f10a1d026e1278107089e0c747ee86bd0d7e366c71a817f0e3501e601b809b00f22b5c1ad854f0722000624e854703ee13640da87b100021e3a03cc037013602fc6ce854f0302))))) (q (q (q (ReplayFast.packedGroup 6 0x1e4042804b00de019c1dd845d013201e4025806f08ba038a063c04b00f203a40178171006e045c06380e38056019c1dd80770d821af46a886c9073a028c70b844a818f021403383bb01330f1c0158f2d0739012e03c802f02e2026401b89a700f2019c04c80370aae07f402584110a95012e03c8035010a093c04c803709d205940258390813301e401781710132031c14580530a960214201824e818f014c4b882c302260e7a04cc02f02e242b4029854b00f207f401a81b100ce0eec0248e8922ae162c0638487089e03ec2918405016a04c438783cf076202ac0f883cd0b7e038c26b81cd1ed60a940a18099035a05ea07dc067077645645b2876f0ece00147e6407980f203ec01781710022405429281d5040a29c4206810906420ddc22d823b0f4504260178171002203ec80a852500f213840ea8dbb0d7e38d43608db10ac629c42068e89064211fc1a540fb863a042419080c10a4a03ec03a86bf1c6a3ae2084c0fb017e00bc0b880110c4a030429287c100ea045c35e83d70d9200ac1ce83f908c2366207dc0c101fe1492071c64707c50306017817115aa004203cc011005e05c431680c118be01e485e811903ca1be42168111048a0ff415c4079802200bc0b8862d0182317c1eb8079063a1494076805308e23bc477482b6818300bc0b8801100f20c7402984710ac629c4060902b056e3f4c11f40dd8b761b7a060c5bb0ac629c436f801080f3158c01781710022014c03c805103b618b453882a907123f4c21380c1064202fc2ea88a10ef233a4219836c8183004401781710c5a076c538856305520e247e98fc280d314440bc89c480670c0c8cd402f80620aec0088a710ac600bc15b803316ce00ec0608353091a0e4c1c4806901c6014c270831d0aa20eac02883d506da29f405f851f01b9038e018856314e2004401782b700660eac018803300a6138401782b709ae00447868525020a08142b18a7116ce00ec0608353091a0e4c3d1812700ea1b0435f8db11c6a038c09940c18c162d9c1e4860f068a12f41d54033805e00c415b803b00222d9c2b18a71057600cc78681d51dd211f424981d70de900ce0188011005e0adc2b18a71006602b62088ee8806700c418e831b08e200bc15b803b00222d9c2b18a7109c21504019835308f212341c980ad0e12365c27985fd0c0a109c2308320815b0c747338470806700c418e847109c20c6c1dd810100661c24733403383ee134c6a38b030e0900c601782bb00ce021401880fb228200cc056810906360574025818f020a03040c985270792112478980b903da139c6b2814d02f9064e2e0850b0aba114c17f81588183019c0428193050209bc4eb80c103da22520c9c03322820214305860f068a05340f6817c831f07f41c88e8902cb152c0b5854e809701240258cef06e20a120aec0fb02120c6c056914100ce05740b280530a1610420b2c54703ee1b2a0aecef300a6153c77c839082b344e41b041098212021424891410822019a084c0ad010a093c0828067077613240158e050d821af435f8d510d9238d4051839d014a023c00683c707fe056480840ad8066021403380ad12e210848a0883881f7012404282bb058e03ec7b4843702023b64153809303d2014c13281f709b23dbc68340fb810a0b1c18d89e704be019c14581050056149c03b84490d8220e42088dbf04ca399c26d4031857600c40848125010a0aec1e9877c80630aec0d5402f8576054c0178011006e019c042804900a6031c4cc897b03d22dac3df82b30212049407d402f805e019c042815d1ed225c4018842500fe13ec15d815300ce266411782b1219235c20aec0850576054c0b2402f82ba13840a284d7005e0f5c2ef81cf0df61b2491f402f87fe05742708153057602fc131810104a600bc29281ef00ee224c360825d133235441ee83c508663ac20aec05302ba063c3308078831f05740a982bb017e098c0b2c25303ce096a0aec05308e20f5c077815d18d20c720aec3d70576177c6ca815d058214920aec05308e232ac6a886c101de080a084c1050212121a0acc2a504a904f61298101005e067409e80a502b235b400490ea827b1bc43798d6d0d6a48c400390d681b310140988113176e0e22067c4d70b420fc436d4067809200d40ae80cf00ce25c482887bf1bfa42b40b4802101b2047a033c0351bde019a071c4490271019e0678ee902ba02140338487095612142a88be71a69019e0338539019e3ba40ae80e31eee2cdc3c18523089e34d41e1865a80d312547434067856a0c3c01a827700ce2a141a94067861e09dc0678ee90c92230415a8f9702ba00d41c384e306a612540c7844908ce0124034806722da3dd425682e080d319240249157036201a434a85fd08ae3dd4042811d166e04f40fe824f035a083c17091af032504f669d80e3810a038c2644069862a01a404780b71e9202d40938b37027a1b8433e86d300ea0a82034c049006a059403444679f2e033c187803506a6125402491570362172c4bc85a4831f01248ab81b11442256c0c781ad0b4a25e4170427782ba230423382b5061e033c7cb81b10092455c51081ad04ee13340c782e10e1e14b44ad42e1823a2cdc4a0418f89c60e1c294818f016e10fa13bc0350362033c1878353092a123417040e381c609da187c15d006d0a8672f852280db) (ReplayFast.packedGroup 6 0x54c007838103f5080e1cb83a5006907ee0fd820d1646054c82641fb83f61dfc08983f7001907ee007815303f308347a640f587e2003206ac0f5054e03546a141ef8346069c63e41e3871e0e120eec36f039f0fe40ca80b9062e073a0eac3f91bc23b0c1d8869a839f38ac33c82790ca507364c085a2838f135c8de41b7936e0bb40b8419f81fe173a07dc1750a3e114474040ad86020b541754097806a13a41d280ad0c3200d4006800f1e1e419c0638097115e03ec0b0c1bd170a2df41ac897e81f70fc407d40ad806a0e942318bb317be0c942ea883f131a214a051c38718b60d5c22340979bbe1de2006c0351be6025c5ca800d1732028c5c58325015a2e4c721860316ea1efc3bf90c1017e047c17488ba815b00345cc845b006a117c05f808f0ce1028e01a8b8f012e2e540068b9908b61754051856d115e2e5c24e80ad0cca2e4a056c45f011e28da051c035012e028c8828b92814700345cc86651729025e0068b99006a003c0518b75172603fc0c38b8b00ca0e2c2b98b9721d2150c5c784af093a047449f400d806a00344d18b8a801b00d404b820d001a2dd400790ad172a2e345198b8f015a2e4c723816b172d02b626b8551006a37743c087651a0606d45cb4097815a025c5c540ad934600d204bcb89015a2e4c01a820d033e06f423180350752369c6f98b97089e2e3c4578096815b2e2401a846908ca2e2c0de800d033e2dd40a483a91c8e22bc5c780bf172e127444540a3806a003c5ba80ad014611a40068b8a815b298452e80ac81472e640078b7501fe00d45c480a30ae62e2c0cf80bd0405028e5cc80351e2a2e5c22f8b89006a35345c581bd0a92067c22d8994801b00345ca8035030e2e4c07f806f041a298452e856f08ca18841d1836f171e028c5c481bd0406067c36086b90d4a1cdc78a8b970a8e127479281b71329028e0b083bd1c5100360c380ff14b6297c2a880750d821af46d88dbf1aa21b240d281c70caa135c69a8d731f6611e45c48e8f077600ac05180a5001a02447a581cb03e61dcc1d741c797320c9407f80750d8236fc7f38199033e2e240e38b971b62154401a81871726298452e8d3508f2130c747860b099a167c22d908b01f1071e2a88408830f071c5ca8e43030e2e620e3c0351ab61b046df8795038e2e5c2a3902b1712101c1bd89af081246041df8b99062a2e3431d856f08c613da0e3cd5b0d8236fc037820d1a9e0fac2038b89033e36947f3847917320bf41cd861c830f113c2a88d5b0d8236c40c38b971a6a00d42b48d5b0d7e355c20580ff08f2120c5c48e8f0776408c20a83eb0bfa19242318e850dfa1a4a0c3c5511ab61b046df81a50d721cdc3ca8db1006a113c07f8a5b14be134c1468571243a09042ff8b8908f211ec7478e5307760dbc8118b8f07da293c792858503f607e40c340eb81fe03ac5ba41c3801e046c2b9856f03630ce42d941ad9096109a0a7c3cb0792037478c814f08ed06ae21e813112b60c3404585210415064e2398f66831f09f4026815a82fb10f42fb895a82f304d489d4109844607640844165840a0576098808a82af1954301854d0baa175c333413d9b9635ca08ac21b00121ec207dc4492059032632981350191036e82e8bda819f0a9c06740d9803a209419b81c112520b7470a40798c16071a033c36f00a200ec1428e5280c319d430b403180ae02fa007c0d900a600dc007817500623da408a83fb07fe140c7d5814d1f4100c606c8053006e1dfc033841b084200c46f08416806301b415d80d900a600dc06d806707960f241dd8eeb005e015c05f807900c2055c09e400f81b201b400780570061003e03680d900a600dc07d81e300ce0f2c1e483bb1dd600bc030800f027b04f4258400f81b2014c01b800f00ce03ec0f1806d017e0aec06d83cb07920eec03c806102af068401740fb81b2014c01b800f00ce0f2c1e4877f084a3bac03682bb0a22143424484931e3e462c07d846e80cf0364029803700724144033834d0912123c1bb91390e620e4c1c484fd0f7d053689c8f4081b300e403e80d9029a41443df803900fa01b415d815709f20e2420d811e82af00e403e814d20a201b415d83a90842047a0a7c01d029e056a0a6c06d05761efc27e83890a060ea401c807d083204b608f81118072036403e406d8072306403640fb818a092481589e680db05c403680fb12e62f0a036c0391bfa38fc313837500d903ee0b88d6700723bac11a81bd0caa01f4007833901f60426882811e81f7195436783e90f7e13e4282850307121c0c1d0880f149a0d92071c71305720c2c04640c98622022a063c15717b1017618d8e9900b902662dc86b0811f2cfc8418f6680f300d421b8253027a224c0ee83c680c3097c4f390e4809719b48f3403580f2012401781710096026406380351e3a13446dd86c11aa2018201ac0ff018e019c1dd802b00ea1b0435e8d510d9200d4051800d0262014c2428dc1011500d607f80750d7e38d435e86c90056019c2c580c7019200d41dd8049089e26a447b86a70282070c0478091024e0bec096802101161b747c6871502a612d2063c0670776038c063806f08ba019c1dd8049005601d435e86c9073a0f942278f6f0d4d038e355855e818f06c474480668133012c07f804b0132031c03c802b00ea019c1dd86bd0d92028c04780e08133)) (q (ReplayFast.packedGroup 6 0x35342248573074e03e40348ba3000a2ddc01583c316ca00341f484631a8a27ec21e81311eea316c0648ba9024a0b5416d80bb0cb10066000802d006a03e45d38069174600145bb80e50021000603480350032030c06380d5000a004406080010dd22df206ac019002203040fb8069006a030c0638d5b0d8235446a08143006a030c3ba89cb0f5a38746d78890818300d403480190186031c0028b85080e0fc4060800c803301a401a8573041a03e46a6806507d2118c11b8f97003237cc25780c507723ba42498ec71f320a0c5488a8d244629da034c0d700d102f601681d703b62e72034c011006a030c05e813b005a00140348b771752104c5d34069817a00d406180051dd20bd45b38493007611f44118f0f00d20e8406a8fd30bd23c7461d80eb0236025c0af88a881ab02f401a80c3000a174452c81490c7d01a601a84930022030c09d810b00d102f601a80c3002200b42b784650c4228bc86e80bd1dd2124c411878a817b2e9c77c8b9e805f07dc24e8114805b00b44b98034805b035401a802f02a600140168b7b170e2e0407c810308aa02f400881bd06b20c9404b80f5129a00141d08de9115e058207ac0bd000a2e1c0088325012e03e45c2854311f225dc17181050a2102f60028b8701f22e142a18a5514b215cc0328f9702f237cc1418b7d095e1754196849d0f36291a016c035025e004403280bd0ae637cc0bc80d504720434016802f00ee1b047188d5102da076c5dc82eb06e610f407a416d82a6488467a412f81aa02f478d823881ef00440978096817b00d405e80110ae600b406a802f02a603e40638a89151a2f04032810703b633d40f880770d8235447268857230502f601680d5006a054c10680c3018e2f8407b8107017a01da06ac03502a6001407c80d7002203545c280f7005a05b45f08fe70d761c220b6c00501f22e140168a890ade119407f80770d821bcc7dd84790bea0c6206ac0d701a90526008812f01fe025a082c00506d22e1a034c5110c5a30ec03440d7a41a00d206ad02b002100be01780d5057603e40828179241a0bac063843d1f7e003406b86b8820b035408280111de203540168105002201dc36086f31b7e0c6c0a980f901ee108c10e40d5800a149406a80f98716030a06ac005170a03546a6857300ca43a42578b7d093a118c5c38543063e0d7206ac005170a0aec0a98011037a0d6418d854701aa0ce44a4812d012d03562b781e712a5025e08584f9018600440028d45012e2f8478980f901aa1a8204bc10b09f23c4c08584f91a8a025c1d080c3018e115442090c10fe1042e08583a88277156c2a38be0825f0c9459d80d517c104b6074812d0206031a096cf1309fe1352085c0c30022001422f80c702162e1c2ad85d5064a040c0978a152182250a085c0c308be031c008810702160c942ad812c825f263475d412d8b8e3aea085c0110186117c0028be10a8e035461d86d481f3004419c80d583c240ac5d440c38aca137406180d50a11030e0028f3b09ba030c789855901ab13742b2861b07662bc43bc896a8187035406180ff1a06159426e8a1f1a9e07fc07c850702160cec1338f8e821703fc2b284dd143e00448ed837d037a0b3207cc2290aca18740f081bd01f1035606180ff1a0606c2061cf3b001a159426e8a1f000a29541c48f151702113c07880c308c619241cc881905360c1c28386230ab224845bd40c39e7600340028f15170203c426e8565002208a45c383250ab6175450a894306720b8c860850c80230044060cf3b1d9900ce175812f0612022a008c011171600cc5d8800516f200ac18e89730c2e11541f74033863a030c536862d08223d9a008cb8b063a00145bc813b021600445d881c322090046153800516f20fc43a44005800a00440608033001e2eca019c12d00660e2c2b99105018d00ce786812d002200145eb8ba5202a11a47bc814500662f7c5ca810104a60c7c15380d5059e0e0c56f412d88160fd2008c4e9025a05243288149000a2ed409680c70022044400683f102da1d9c82b8df3175905b60968149018e113c088800d078645620a4c12d002200140a485390ada15a45d8861709ae180c27787871aae0444622800c829304b41fa8149025a00441d484e9000a2ec470481730c2e1b3c20f86ac829300e41a984790292135c002812d176200440888e09001a1b5c30b414987ea04b600280c5007200d40a4812d00ca05b42b682050f4a0ea455581f9a1ce16546bc835282db00d40968f0d007201f4274816d0752108420c864b071105b601a8203025a11a40a484e90742073a096c035017e00e40a48005175a117c88280611c8e22bc5da849d0fb500ce0b6813a800b003c019800503f204b41f941f983f200161038033006a07ec8568ba3089e0f0c3bf8113001a2d948ac80050ede35446818d41174d081e01981fb040e42b45d28ba31752083e08183c30aaa180c3618db8840f00cc0888f9e806700d410680bf0066391c65783f3215a26448608b3b0f9d00ce01a820d00721dfc101836f040e04640068d95006600f40448b6b02b63e5c22f80b904fe09ac18b837e806700d41b780bf041a00cc5ee8bc10aa20a9c18d88b1116a117c05c83390d06083a019c03506de02fc106821b17720a9c18d81f7116200cc452421b8f661cf43ca81b4841f0c5c33c41fb841a) (ReplayFast.packedGroup 6 0x16c415186971ef619342bc40c18146047c05b87bf05be0ba46f9859b057601b485680bf1f2e118c21a8431071203042c584a10c9a12b40a88e2501061c0c1d0853481831efc88c9051074234643678343017b1f743e782150f8902ee02582ec816f02dc3ac80be816f028c0c040b581461d6407f806f023a1822051c05f00363b3202fc66102ba08240198f77080a04c41c480a3016e038407382eb05b24022026cf971c5500ce0198405016a04c40458209009a3e5c21e877913f638ac1bb8599102e0b64159404d80ae00d200dc0330036059401b401b8262022c1028f75009a00542028de30036092c0bc81910222038407480e700a200f40428001071217e44d182eb18b6194c16d82d505ae38ac6c580bf0b1a0c5c77483530bae2fb41518a17033202ec0128f6300bd02ee6118bff1a6230da019c43d13f6037c07081170262101401980e6815b166418b40a78ef2400c09381f115d1025e0498027067e010c2e14041a20a117c1fc8da70d3100fe24188cf0ced0026012805b1bee0024020803f035240447cd81ca80f7113c1f7402f804a00ae88f8ebf02fd006638c8326801b0c6c0d38eb71d2e14da002cb6b0bde0222000c005006a000452a800d1702117c00c8839003200d40028001001a2e0422f8f6700562e1c841845b0baa02fc46f40198002001403d8b8500322de4017803500ce05ac5be40958b12486a03dc005003200045bc81f5170900360028001089e040c2058019006a01ec5c384631a0606ac006407b800a00640008b79041e00ba006c11d017e21ea000c001001a00bc01a80191a061a8c03d8bb117b6154419285d5012a036c4c684f4812b43141d4407b806a00040068d030d4600bc002810700f615441ad80970d2202540cd881a812b025c01a83a10129025e017810700f6000401a800d1a060d6c002881703361fba04ac07b000200d40068d03005e1544083835b000a207c0cd87f280f700d4000800d1a061a8c01780190da2185a000c00d006a117c7898001052e4372000c00d006a3c4c271802b011e0fe422f8001017605d46d58097087e19e40ea8d8b039a02fc22f8f6700eb0ba41e2402b9c8e00d2006c019005e00345da853b09a600d401580ff246636ec6d98b9b0d721af423c80670e6e1b247478bad07760942006c0a700ea00d40158dbb01fe1af435f86c90eba38d475c8be100f60034049839d13520eec06386251ecd01ee01a8463088217ac1e7807b018d01d60178541015a03fc03a86c11b7e069435f8d570d7a1b243ca921d08f60a342d385fd001a029c15d8035012a064c0634095805e15c42698094815b00bc2b8854109a6029c15d80351b761b0435e86bf1b6236fc3ca86c91aae13bc27681a50bfa169c23d80ad018e02562ff802b020e113c4d483c3081e090c04a88f706f6095c2e29040815b117c8e540a7814e00bc01a845f08c60d6c06340a7805e00d405680c71ab61b0435c8db10e6e02f469b8ec908f2029c729836f1772078c7928187079e110205ec0c71ab61b043958db1240200bc00c8001000a2f042a8855311ce0c6c30682d323462e9c0cc824d08f205da05dd105006902b607f8019000200140f680ad02361f9a056c035003202b204bc26d04f209f44a88442805f000401a809717ae3c4c2689067220a14e400c8bb31be62f240178bdd1c8e2f7c047845b066902b622f91050262256c29087bb0115025e01a80011be63e5c00c8097026227ec202843d1a8a148404583090146082c7158d03138602b4296858d04e22f7a04bc001089e00143318b8280d30ea46f9820d018a01941028ddb1556022c00a81f8809717e415c4019806a012c6f98018809700d4016c7a7004701942b68205011615841d440198002004400280c70032008c0168b7d1796040c0258e091799012e301853d027900b60118065005a031c3018001000a12bc0258b850bce12742ea8157149216b4523404b86ce031a016c0c7004605e47cb8065000a0ea42318be1170e2a3c548810d050612bc24e92330a7608045d4893f03e22d64750808a8047019400080231c122f7a011c00117ba2f2425789c8803300040088575115e00648ee80231792213c5ee40238aea14e40638005004600b45c2810f17c100b6002802d170e12742ea8603144a420c513402d8a720434087849d246634ac3178ba913b2074c31b8a26804700145be8bcb179a040c0e3804b00460eec1a640198aea000400880c702fa003400c8bc917962f341578c44803315d40be800d000200440638005067e00b45c18b85170e135c00c402d80020044063857502fa003407888af000a00b45ee86a3093a047449a402d867e000400880c70aea05f400680f10a723e5c26b80b9062e03247158445024e078c5f08603057e39446b94019871e0afa008c469220a117c2b681ce800301a401a80010032075c06180c700220784002812d01762e145bd85470636025c227856f08c624dc0168120817701a401a80010032075c06180c7000a078409680f708c600b400683f1080d00b609885f312b500660008069006a00b40028b77174603e40838ba70032004458880f70f1e06d45cf836f20c9006601a802d00d22e8c0028b77000235340ed80bd0892118c0bc8ba905d6181c21e800d1b0244f2000c001003200d42b9806519ea00d401680010032))) (q (q (ReplayFast.packedGroup 6 0x38d410287a3024e04e4224803f0d8236c40228159041a0314037801b07f23c4c74480471cfe10a4271801704220f9a023c3f91e263a24268813280470044009806f007e002c0428001008a056410680c5004a006c22583d1040a1e8c0938029086e00ec01184d700e6112422786c107ca36c41fc8e890265011600980851eb20002014c013010a34940004023807e006c009806f08ba1c82008c0111be6006c22680850002004c01280ed01263d7c01180371e2600a41fc801300de006c23081d08053021400080bf0046132c2bb80e10baa23a4266879b0596136a011c7a7002302140008013004a008c00884cf008603b43724011810a0044102856d011644140354011804602140008013004a00a435c86bd0e6e366c076801100aa016c09380fc8053008c04280010026009485c4011810a00040088028805b117c1fc81948047006c2268c65010a00040098025004600ac63c40298c7a345a009c013005a004c014800f007f030403f40298052004c01f804508d230d42ea845f011e423a022c029007e30b4014803f010a000400d8bef1866004c6f98a79183d00fe009920d016d00a60148013220a004c014845f0aea419c2b684e903b900a601480b7002500a600980291e1a00fc040856d0aea13a400d820d0f7e076411681c51b2a047c022822f13323d9a022c5ed083a18c404a8388807f3c34106803f1022071201fc4e90efe0aec1d4801b008a047a014c01309d200a41d483f5007e005403e8045883210841c48f0d00d2192a01fc085000202240f880e922d100a629c8085007e0002009c04b0052019400983f501ca006c80a8171008a10dc08084d7008e029c0654047803610dc153856b0f4a0b140938605063e037a022d01502e2039429c801b010a026c063900307a20114067804702a9031e11187be81370394066901502e2006c0428001018e0a9c8018d950446089406b809b128d033680a817101ca14e400d80850ad61e946ed87a7024e005401e8aff019a181402384f30f0234a439f91f681cb006c0428001089a136c1fa901502e2039c6ed803d0255033e00d844b0ad60f62009c01300cb3c3407280650f4e0e42032c04b00523c34072854b010a14e403281710036148c0fe820d018a0d542de80cf0756121a072c04b1e1a08aa032c04b1e1a08ac07287a700c9039602580291e1a152c11584d70ad6146c0e9801b0a460214000848701e231143b7876b1b621b242758479225609347324065810a012c786822b03fa08f2014c04b00ca00a2065c265008a0e52032c0cb00ca03940b840659e1a032c00d80e701d60194132843709ae011407780a70729019603280c7818e006c198406580360214000900303e2019422580ef23861bac33b406580ca0c54801801b02f20aec4c48085000214ec24181a30f7e087c4ce8f1f0a39035e04281a10001019629d9003003605e415d898900ca3e5c06b820d018a03d42c7832b108503ae065801b02f20aec4c480ea81eb26ec11089f281d7039c00d80eb04ca10dc18f80450a7a0a9c1ca89bb13e6088480140eb89ae006c0428001028a031c225804507a2400c0f881cb01d31bec3778676818f051415390110df61bbc06340e7803602140008567089a068426d40df85a21c94694873f202247dc0a28436819b0d0416283c107b1032e06b820d018a1e9c00d8085154a166a014c0850002009c00980df039208141c8804b0a96006c29181fd041a0314042800102fe1abc3598e391c6a00a41bb83ab090e03c41f8844f042e24948ac83150a360eec8f28d3303160d42014c7271a8e1b4c29185bd02e20a9c52084f10f22049c2438e0f0a35004e06f81c9010a00041c8804b0a96006c291820d018a0a2c0a2802900860cfc0bf86af0d66351c0098e3520220a9c06680cb02e204e4227845b090e103428d40df80961e9c115404b841a003c02980c50392012c28d83d307f205347e1404b81ce04d40298655001e072401b83e90ca63c4c26f801b0096116c042800107f201442f080e901be212c27c81b70f3a0bcc219836d067a22fc676877519b2223c0d1828a81d3003c029854f0a8619542f0845b010a00dc78980e7039203a445f826b19b2177447440e9801e1784029803700a20214000836d05e210cc14581a30d6d039e029800f0ef20722072d015006d03862a685430acd037e113900281b71914272853281af056402285c90a1503560ac80450a15031e04286770001030e06380c31116130447040c791ca223425b88e2818712cc25d8888818337cc008408180fa1e6404040978146047203fc759014602dc000806b011607c4043801500fe01f408f8109215a079416f82e505d20b64074803d017e030441a8027012e31041e184d70375025e013877900f6325c57d87c30fc21f2c3e780970252051c0b140c1817e00040608c83194e310c22786290f9a1f2c3e782ad064a27d2060c0bf018233341fb8c4e818300040ce8c8a80d702dc3bf8135017e000405b8f970146047c15d90ad00da166c6f987bf05d20b9416f80c1075206f4061905100d638ac46486cf0b5e358c32a8d030d02176c135820b018e03540d3888707b6221206ac0010786333c6668cbd0e763202063c8d31106233445381a7030a145c32140c387523e5c6c580c3087636ac39140c38a5e05d421f8401079a) (ReplayFast.packedGroup 6 0x40d387c4802b02e40568d6480131d640008f590eb2000441b8009002a03fc03381a7018a0014249848d092a00940238085007e0e4c03886c10d7a36c430983bb07121344004803b08be04ca004c00900ce1d6400081a7018a00140d1808b00fe03743ac8005091e12240628393017e3c2c6a78427003e112423286330a860252004c0670eb200040d380c5000a28b47ac800906de43d4824846b01563e147b3807e80cf1d640008edf1b75005600a8066801300240f740618012018205ac009090102ce004867e8153002405440b180121b12001c009000502be0048c3a814f00241c040a1801227aa04ec0091c39026e0048b08812b002430b408f8012339a046c0092181022e00480b0811300246044085801232fa040c009099101f600484b080f3002425540758012129a039c009093101be0048a9c80d7002424840698012301a032c0090af5016e004857c80b30024105405580120f1a027c0090671012e00481ec808f002465e404580120daa01fc009161900f600481c0805f00240dc4029801206f2011c00917e5007e0048c84803b0024605401b8012300a00bc009049d005601d913906de412439880788027175426340058012001400b8e530742004c6f9801500763a3c00d8e9f0d3e00a419987db0fba12cc430401b852a0a7c02540178012006c74f81bd002637cc00a80168037002474f81bd002637cc00a800507420d2c00d8b3f1439006e00483a1037a00543458a1c802f02fc0614015a36612bc0278088800b00240098e9f00020e941b780050b96048c00b8015004600245868b2115ce1cec58e40158012005c1d28e9f000a048c00983a906de22bc29c8001003a2c3459080b10029005e0048e9f000a048c2e685cb04fe09ec1d480130076006c32a857902b600bc06c8016803700241d28e9f000a048c140801307520dbc45780010036185c5868b210ade127458e84d3224207c40448e1520fe1f6a00dc009074a3a7c00281230b96004c1d4836f115e00040d38806802b174400d849d13260f7c4c740058012004c1d480051d3e0e941b7856f003e005400e804505ea00ec4578001034e201c3d68029007a0a4406c90070a0a078417582ee803b00242b788af000206f40d3880713161f1200ac00900260e941b783a9000a15bc00f8617003a005200fc0b9019100760048005074a004c1d4836f115e05d4747814f0ade0bd401d8e9f003a012c00f802f02ce1414027828f060a0362017c009008d0076004801307520014022856f05ea00ec74f87ad005200f414880d9200e005e282828e802b001400783a506de004c74f80170029006e25f911e802f00240008359034607bc0178c84802b002474f904c800b00241d28e9f000a004c1d48579002e005401c834716d6021c0ad81eb19b20f14346868700360a5401f401b85d6007200bc009002601141d28e9f000a0ea42bc836f06a6362c00b81e90f7e006c13482eb0c7e007600481e900020a543468687046220b200dd11b0c7d005e0048013008a0e941b783531b16001400b80870112056c0c6826b0042446c65c807d0035005e0048013000a0ea42bc804f003a09a4197820b0116005c02a81eb007e09843e3405580120e0403f403f9b1a02ea00ec009008a0ea42bc817522360a0c00b830500b1005e004887f0b6e091a002c00900260ea42bc817500763a3c01f8017008a007488d804b00aa0014027892905060b741738059a2be1a5c189808a80ab007c1da85eb0139012e004817b1c2a052c0ad401d801209ac12c8e1502b5005e004803f1d1e00ec1d2801307520dbc4578175002e011400e807d03da011e537892902b5007600e80d316d50116004818e803b0a0c0278521032e32e42f74017801200fc747803b00260e941b7826d04d6362c0ad801d1c2a126c1498016807f002474783a506de3a7c4e5829f1b1600a41998016807b0024014801302b500a602781890111008e0d380b2803707ac31f40178fbe1f5c1ef87d48027004c22f807e80273a7c0099051017e02dc02f8ec31ece046c312908300e9004e03f835f107100460f58009802200249068011016a004a008c00907160214000803701aa0834062841107f200440b8862d084e1124009806f003611741f487a90d7e38d409c81270046005c38980e30f4600547c3402380260214000806f003611743d486bd1b36001c725401780120e2c0428001006e035410680c508220fe400881710c5a109c22481db002601bc00d845d004a1ea435e86bf0d9238d40508141049a42ba008c085017e00241c580d5006e083406284111e260fe4009806f00360aec2c8811b085a13fc438400ba09243d48018779087202ba004c023002e00fc01b83f90712134401f8011002601bc005857f0a7e0214000802501da01c435e8d9b0d8235441068008802f00fc0098085002208140008025004603b403886bf1c6a1af46cd86c11aa201bc005804502b2083406280170a8a14c4014838d07563c4c1ca84d1028a39347a582a702e210341a0845b0e42050409381290646023417c803d03060162014c03f00260214000801b037d005e0428001007e004c0088205004a008c07680710d7e38d43d1812700aa04e409b8449062a005c1a7856b01b6192401488d70eda08cc1554017802600440428001004a008c07680710d7e)) (q (ReplayFast.packedGroup 5 0xfc00d91191d2602ac01e401b8b1a1f641a2801b113e00bc446403f880200d48288e89076200f66fb8363087e111c38086b2800f00d40098551002e00e40b98153004e135c16483bb1d120d8c6fb8613057a1abc3c2870b000e090c04980910d8e1c140d2805d0b0e0f940f980a504820de201cc27504ce09cc0ba88d100462232006c039000a00348568170801b00d400680128073001401a8039007a00fc35786ed0ced00fe6fb8034807b00d400982650a8207dc01382190e121c2c6a38d9b053a1d0201cc01700690026002877f0f7e00e400481df022600e4009803d064a11d416283f707b100f63df877f011a00ee01a80310f9d00e63df877f011a00d408c81710062004c18d87ce805f05bc00f4029814600a4002801302e216441d6402980660284014802f02e2164408d87c0805f00bc08d804f08c20fe4059842a805f00bc05080390052048432787c0807301fc01a402f805e00ce0028034805f00c4090864f00260014819817080530a64468402584d609a402c402380ae00f2010c057005d007e02b802880030dc4000401d80920002001c057000500260578008803744e407d40199bee005e0d38012802b10bc21a8e448007009c00280770d7a366c3098df70776000a009c005006a009c0098079002a01ec0198054802b0014009803680073ba40014013800a00d402b80bf0026003c040801500fa019429d87dc8027001401a8017002a01f4051805500e601d46dd86b91a5200640228779024e004a00cc005166200d200ac005006a005400c80172006006a00cc015018a00140358e8900a600d402b9003003d0056062800500d63a247898053006a015c2958015003200740028779003f0a24053401d806a005c3bc801b9eb2011200cc005006a015c041843306da01141448043014e368c00b40159e2614b4062800500d63a2402980a307f200d402b8e7f1c3210a421f8083076e02fc00a811b05d21f1a00ac0390f7e029c82881690041004e076802500e21afc71a813908b604dc35e86c9012603cc73282f701a20a1c00c8da2801302c405440058eb20004004801f1be600fc00d803b003a447c39e86a500de03140028479002634c404a802308c6124c00a403f80fe001401d800f1be6117c78980b9035d00ee6f9803b001e1dfc03f8119008100ee002801f018a002403786690eb200ec1a48d03007e117c05f8060807f0014004801f0eb200040448df30036010c04a81b30046125422d85d51a7201a40ab809b013100ee3ac801f000a38ec04a8d390baa02fc463401f8eb202fc002801f1ad637cc3e887df03160d143ed87d309720f84319401f8eb2) (q (ReplayFast.packedGroup 4 0x5402d400b80020042004c033000600c43e089fb08b9000e00380018002003c00680ff0005000600480010015002600e8009006a15bc0048565010e005c016400d800a003200bc00908660fe402683b10359003601a8017001a0144004856520062dac018809d0f89003601380090aca00142a7802b07210026002801300a60034004803508b2151c00c400980120aec0368053001a006c0098035064a03fc3d486bf1c6a050409b8449024e38641f480c88033004c0fb80530031006e009851b0a9e00d42a481f70033209c3ee8025011e2342006c00d001200d40298031003207843e34019802600d401d8031017a1f7410987c9004a0624010400d80120aec036803506521954029862d09d2102c01887e10fba160c3d787b7001a487c22e87c105be1f1a006c68f0d0a1f7c3f184c50a2a1f1404e87c88013003c0144007800a00d4003801300123c242b34009800a00d40188005006a001c004801f002e1f12004c035002e004c00480190d6638d400681710636040485581370ef61212006d0bd1b1e121404f844c801300d400b8013099602d403190ad027d001e0028007006a007c00981a700621f12003c0050012003401a8017000e0a04137827f11a2008c3e24007806a004c2a88017007205cc324805f000e167420083890062) (ReplayFast.packedGroup 2 0x800507a6001c0008005006a00dc018809700be067c3e04001800a00cc01887c70066000c00080310026102c004800b02a6012c15d82e905be0b6417287e10f9e1f343e585a90bca12d435487b50c22185432a85550cba19cc3ee87e30fae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32091 : (runProg 6 (evenMask 217) (s32091,get4 s32091 0) p32091).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h21 h22 h36 h38 h44 h52 h71 h72 h74 h85 h98 h102 h103 h108 h111 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u12 := (R u44 (R u16 (R u10 Z578 10) 16) 44)
  have u80 := (R u16 Z777 16)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s32091 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4791 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z1180 71),Z5724,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u111 (R u101 Z2313 101) 111),Z6971,(R u111 (R u101 Z2313 101) 111),(R u111 (R u101 Z2313 101) 111)⟩,Z3169⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z4942 u12 12) u36 36),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u91 Z1392 91),Z6006,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u52 Z2552 52),Z7506,(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3295⟩,⟨⟨(R u16 (R u10 Z683 10) 16),(R Z5091 u22 22),(R u16 (R u10 Z683 10) 16),(R u16 (R u10 Z683 10) 16)⟩,⟨(R u91 Z1580 91),Z6394,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2790,Z7785,Z2790,Z2790⟩,Z3525⟩,⟨⟨Z936,(R Z5378 u36 36),Z936,Z936⟩,⟨(R u37 Z1883 37),Z6725,(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R Z2911 u116 116),Z3810⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R Z4810 u8 8) u22 22) u72 72),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1229,(R Z5776 u36 36),Z1229,Z1229⟩,⟨Z2368,Z7007,Z2368,Z2368⟩,Z3198⟩,⟨⟨(R (R u10 Z480 10) u12 12),(R (R Z4963 u12 12) u22 22),(R (R u10 Z480 10) u12 12),(R (R u10 Z480 10) u12 12)⟩,⟨(R u91 Z1430 91),Z6060,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2613,Z7543,Z2613,Z2613⟩,Z3321⟩,⟨⟨(R Z721 u80 80),Z5131,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u16 Z1623 16),Z6488,(R u16 Z1623 16),(R u16 Z1623 16)⟩,Z2834,Z3589⟩,⟨⟨(R u52 Z1004 52),Z5407,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨Z2054,Z6798,Z2054,Z2054⟩,(R u121 Z2944 121),Z3837⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4852 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5853,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u111 (R Z2430 u103 103) 111),Z7314,(R u111 (R Z2430 u103 103) 111),(R u111 (R Z2430 u103 103) 111)⟩,(R Z3234 u47 47)⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R (R Z5015 u12 12) u36 36),(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨Z1504,Z6092,Z1504,Z1504⟩,⟨(R u52 Z2660 52),Z7658,(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3378⟩,⟨⟨(R u16 (R (R Z803 u8 8) u12 12) 16),Z5184,(R u16 (R (R Z803 u8 8) u12 12) 16),(R u16 (R (R Z803 u8 8) u12 12) 16)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6569,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2863,Z3661⟩,⟨⟨(R Z1040 u116 116),(R Z5458 u22 22),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u10 Z2124 10),Z6837,(R u10 Z2124 10),(R u10 Z2124 10)⟩,Z2999,(R (R (R Z4733 u8 8) u12 12) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u36 36),(R (R Z4891 u8 8) u72 72),(R (R (R Z166 u8 8) u12 12) u36 36),(R (R (R Z166 u8 8) u12 12) u36 36)⟩,⟨(R Z1357 u74 74),Z5968,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u111 Z2464 111),Z7362,(R u111 Z2464 111),(R u111 Z2464 111)⟩,Z3270⟩,⟨⟨(R Z666 u69 69),(R Z5042 u12 12),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1541,Z6286,Z1541,Z1541⟩,⟨(R u101 Z2734 101),Z7704,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3470⟩,⟨⟨(R Z909 u22 22),Z5340,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1799,Z6623,Z1799,Z1799⟩,Z2883,Z3732⟩,⟨⟨Z1139,(R Z5503 u22 22),Z1139,Z1139⟩,⟨(R u44 Z2235 44),Z6883,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u57 Z3110 57),(R (R (R Z4749 u8 8) u12 12) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4795 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u71 Z1194 71),Z5735,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u101 Z2322 101),Z6979,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3175⟩,⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),(R Z4946 u12 12),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103)⟩,⟨(R u27 Z1396 27),Z6022,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u98 Z2573 98),Z7513,(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3305⟩,⟨⟨(R u16 Z687 16),(R Z5099 u22 22),(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u91 Z1590 91),Z6452,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2800 u102 102),Z7796,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3546⟩,⟨⟨(R u91 Z967 91),Z5383,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),Z6765,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,(R u121 Z2931 121),Z3816⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4826 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1238,(R Z5783 u36 36),Z1238,Z1238⟩,⟨(R Z2377 u102 102),Z7014,(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3202⟩,⟨⟨(R u10 Z484 10),(R Z4980 u12 12),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u21 Z1456 21),Z6068,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R Z2641 u116 116),Z7555,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3339⟩,⟨⟨(R u16 Z725 16),Z5140,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1636,Z6500,Z1636,Z1636⟩,Z2843,Z3602⟩,⟨⟨(R u52 Z1009 52),Z5411,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),Z6805,(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,(R u57 Z2953 57),Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4858 u8 8) u72 72),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5864,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2435,Z7334,Z2435,Z2435⟩,(R u111 Z3245 111)⟩,⟨⟨Z618,(R Z5021 u12 12),Z618,Z618⟩,⟨Z1512,Z6096,Z1512,Z1512⟩,⟨(R u52 (R Z2670 u36 36) 52),Z7665,(R u52 (R Z2670 u36 36) 52),(R u52 (R Z2670 u36 36) 52)⟩,Z3415⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z5316 u22 22),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u98 Z1754 98),Z6578,(R u98 Z1754 98),(R u98 Z1754 98)⟩,Z2868,Z3668⟩,⟨⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R Z5462 u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u98 Z2148 98),Z6853,(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u57 (R u27 Z3015 27) 57),(R (R (R Z4737 u8 8) u12 12) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4900 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u91 Z1379 91),Z5982,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2511,Z7369,Z2511,Z2511⟩,Z3275⟩,⟨⟨Z671,(R Z5051 u12 12),Z671,Z671⟩,⟨Z1546,Z6358,Z1546,Z1546⟩,⟨Z2753,Z7711,Z2753,Z2753⟩,Z3475⟩,⟨⟨Z916,Z5350,Z916,Z916⟩,⟨(R (R Z1814 u97 97) u103 103),Z6666,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,Z2893,Z3743⟩,⟨⟨(R Z1143 u85 85),(R Z5588 u36 36),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u44 (R (R Z2249 u12 12) u36 36) 44),Z6923,(R u44 (R (R Z2249 u12 12) u36 36) 44),(R u44 (R (R Z2249 u12 12) u36 36) 44)⟩,(R u57 Z3124 57),(R (R Z4755 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4800 u8 8) u22 22) u72 72),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1208,Z5744,Z1208,Z1208⟩,⟨(R Z2353 u38 38),Z6984,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3181⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R (R Z4952 u12 12) u22 22),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u91 Z1422 91),Z6028,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2585,Z7520,Z2585,Z2585⟩,Z3310⟩,⟨⟨Z691,Z5111,Z691,Z691⟩,⟨(R u91 Z1597 91),Z6462,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2805 u102 102),Z7815,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3563⟩,⟨⟨(R u91 Z979 91),Z5394,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z2011,Z6771,Z2011,Z2011⟩,(R u121 Z2936 121),Z3821⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4835 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1248 u72 72),Z5813,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u111 Z2412 111),Z7026,(R u111 Z2412 111),(R u111 Z2412 111)⟩,Z3206⟩,⟨⟨(R u91 Z546 91),(R Z4991 u12 12),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1494 u85 85),Z6072,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2646,Z7635,Z2646,Z2646⟩,Z3353⟩,⟨⟨(R u111 (R u71 Z765 71) 111),(R Z5152 u36 36),(R u111 (R u71 Z765 71) 111),(R u111 (R u71 Z765 71) 111)⟩,⟨Z1647,Z6504,Z1647,Z1647⟩,(R Z2855 u103 103),Z3614⟩,⟨⟨Z1026,Z5417,Z1026,Z1026⟩,⟨(R u121 Z2093 121),Z6823,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2975 121),Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4864 u8 8) u36 36) u72 72),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u10 Z1321 10),Z5922,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨Z2449,Z7341,Z2449,Z2449⟩,(R u111 Z3257 111)⟩,⟨⟨(R Z639 u5 5),(R Z5026 u12 12),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R Z1524 u22 22),Z6246,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2700,Z7677,Z2700,Z2700⟩,Z3441⟩,⟨⟨(R Z878 u85 85),(R Z5322 u22 22),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6594,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,(R u52 Z2872 52),Z3691⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R Z5491 u22 22),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u44 Z2172 44),Z6860,(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u121 (R u91 Z3041 91) 121),(R (R (R (R Z4741 u8 8) u12 12) u36 36) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4906 u12 12) u22 22),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1383 91),Z5986,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u121 Z2525 121),Z7376,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3279⟩,⟨⟨(R u16 Z675 16),Z5074,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1550,Z6369,Z1550,Z1550⟩,⟨(R (R Z2778 u22 22) u38 38),Z7730,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3493⟩,⟨⟨Z925,Z5361,Z925,Z925⟩,⟨(R u98 Z1848 98),Z6706,(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z2900,Z3749⟩,⟨⟨Z1148,(R Z5615 u36 36),Z1148,Z1148⟩,⟨(R u37 Z2285 37),Z6930,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z3138 121),(R (R Z4761 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4805 u8 8) u22 22) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1224 u8 8) u22 22),Z5750,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨Z2359,Z6991,Z2359,Z2359⟩,Z3193⟩,⟨⟨(R u65 Z443 65),(R (R Z4957 u12 12) u22 22),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1426 91),Z6048,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2594,Z7536,Z2594,Z2594⟩,Z3314⟩,⟨⟨Z717,Z5123,Z717,Z717⟩,⟨(R u16 Z1616 16),Z6472,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨Z2827,Z7842,Z2827,Z2827⟩,Z3572⟩,⟨⟨Z989,Z5401,Z989,Z989⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z6778,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,(R u121 Z2940 121),Z3827⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z4844 u8 8) u72 72),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z1252 u72 72),Z5847,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u111 Z2421 111),Z7308,(R u111 Z2421 111),(R u111 Z2421 111)⟩,Z3210⟩,⟨⟨(R u91 Z557 91),(R Z5008 u12 12),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1499 u85 85),Z6080,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u52 Z2652 52),Z7642,(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3372⟩,⟨⟨(R u16 (R (R Z799 u8 8) u12 12) 16),Z5178,(R u16 (R (R Z799 u8 8) u12 12) 16),(R u16 (R (R Z799 u8 8) u12 12) 16)⟩,⟨(R Z1656 u80 80),Z6524,(R Z1656 u80 80),(R Z1656 u80 80)⟩,Z2859,Z3644⟩,⟨⟨Z1036,(R Z5443 u22 22),Z1036,Z1036⟩,⟨(R Z2112 u97 97),Z6830,(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 Z2979 121),Z3881⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R (R Z4885 u8 8) u72 72),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1344,Z5956,Z1344,Z1344⟩,⟨(R u44 (R u16 Z2453 16) 44),Z7347,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,Z3266⟩,⟨⟨Z645,(R Z5036 u12 12),Z645,Z645⟩,⟨Z1534,Z6262,Z1534,Z1534⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7697,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3447⟩,⟨⟨(R Z904 u22 22),(R Z5326 u22 22),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R Z1786 u36 36),Z6618,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u52 Z2876 52),Z3699⟩,⟨⟨Z1135,(R Z5498 u22 22),Z1135,Z1135⟩,⟨(R Z2220 u108 108),Z6872,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R Z3100 u116 116),(R (R (R Z4745 u8 8) u12 12) u72 72)⟩⟩,⟨⟨⟨Z290,(R Z4912 u12 12),Z290,Z290⟩,⟨(R u91 Z1388 91),Z5997,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2541,Z7395,Z2541,Z2541⟩,Z3284⟩,⟨⟨Z679,Z5084,Z679,Z679⟩,⟨(R u27 Z1558 27),Z6378,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2783,Z7773,Z2783,Z2783⟩,Z3519⟩,⟨⟨Z932,Z5370,Z932,Z932⟩,⟨(R u37 Z1878 37),Z6719,(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R Z2907 u116 116),Z3767⟩,⟨⟨Z1155,(R Z5713 u36 36),Z1155,Z1155⟩,⟨(R u111 (R u101 Z2304 101) 111),Z6953,(R u111 (R u101 Z2304 101) 111),(R u111 (R u101 Z2304 101) 111)⟩,(R u121 Z3149 121),(R (R Z4787 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4792 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1182 71),Z5728,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u111 (R u101 Z2316 101) 111),Z6973,(R u111 (R u101 Z2316 101) 111),(R u111 (R u101 Z2316 101) 111)⟩,Z3172⟩,⟨⟨(R u71 Z343 71),(R Z4943 u12 12),(R u71 Z343 71),(R u71 Z343 71)⟩,⟨(R u91 Z1393 91),Z6008,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u52 Z2554 52),Z7509,(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3299⟩,⟨⟨(R u16 (R u10 Z684 10) 16),(R Z5093 u22 22),(R u16 (R u10 Z684 10) 16),(R u16 (R u10 Z684 10) 16)⟩,⟨(R u91 Z1584 91),Z6398,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2792,Z7786,Z2792,Z2792⟩,Z3539⟩,⟨⟨(R u27 Z941 27),(R Z5379 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1885 37),Z6728,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z2915 57),Z3811⟩⟩,⟨⟨⟨Z35,(R (R Z4819 u8 8) u72 72),Z35,Z35⟩,⟨Z1231,(R Z5779 u36 36),Z1231,Z1231⟩,⟨Z2371,Z7008,Z2371,Z2371⟩,Z3199⟩,⟨⟨(R (R u10 Z481 10) u12 12),(R (R Z4965 u12 12) u22 22),(R (R u10 Z481 10) u12 12),(R (R u10 Z481 10) u12 12)⟩,⟨Z1446,Z6065,Z1446,Z1446⟩,⟨Z2632,Z7544,Z2632,Z2632⟩,Z3325⟩,⟨⟨(R Z722 u74 74),Z5136,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u16 Z1625 16),Z6490,(R u16 Z1625 16),(R u16 Z1625 16)⟩,Z2836,Z3596⟩,⟨⟨(R u52 Z1005 52),Z5408,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R (R Z2058 u102 102) u103 103),Z6800,(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,(R u121 Z2945 121),Z3840⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4855 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5854,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u111 (R Z2432 u103 103) 111),Z7317,(R u111 (R Z2432 u103 103) 111),(R u111 (R Z2432 u103 103) 111)⟩,(R Z3236 u47 47)⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z5016 u12 12) u36 36),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1506,Z6093,Z1506,Z1506⟩,⟨(R u52 Z2662 52),Z7659,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3380⟩,⟨⟨Z830,Z5187,Z830,Z830⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6570,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u52 Z2864 52),Z3663⟩,⟨⟨(R Z1041 u116 116),(R Z5459 u22 22),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u44 (R u10 Z2130 10) 44),Z6838,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,(R u57 (R u27 Z3003 27) 57),(R (R (R Z4734 u8 8) u12 12) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u36 36),(R (R Z4894 u8 8) u72 72),(R (R (R Z167 u8 8) u12 12) u36 36),(R (R (R Z167 u8 8) u12 12) u36 36)⟩,⟨(R Z1358 u74 74),Z5974,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u111 Z2469 111),Z7364,(R u111 Z2469 111),(R u111 Z2469 111)⟩,Z3271⟩,⟨⟨(R Z668 u69 69),(R Z5043 u12 12),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1542,Z6288,Z1542,Z1542⟩,⟨(R u101 Z2738 101),Z7706,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3471⟩,⟨⟨Z910,Z5341,Z910,Z910⟩,⟨Z1800,Z6624,Z1800,Z1800⟩,Z2887,Z3739⟩,⟨⟨Z1140,(R Z5507 u22 22),Z1140,Z1140⟩,⟨(R u44 (R (R Z2245 u12 12) u36 36) 44),Z6918,(R u44 (R (R Z2245 u12 12) u36 36) 44),(R u44 (R (R Z2245 u12 12) u36 36) 44)⟩,(R u57 Z3111 57),(R (R (R Z4750 u8 8) u12 12) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4796 u8 8) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1196 u85 85),Z5736,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2329,Z6980,Z2329,Z2329⟩,Z3176⟩,⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),(R Z4947 u12 12),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103)⟩,⟨(R u27 Z1398 27),Z6023,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2574,Z7514,Z2574,Z2574⟩,Z3307⟩,⟨⟨(R u10 Z688 10),(R Z5100 u22 22),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1591 91),Z6458,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2802 u102 102),Z7805,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3547⟩,⟨⟨(R u91 Z971 91),Z5387,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1959 37),Z6767,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2932 121),Z3817⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R (R Z4827 u8 8) u72 72),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1240,(R Z5786 u36 36),Z1240,Z1240⟩,⟨(R Z2379 u102 102),Z7015,(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3203⟩,⟨⟨(R (R u10 Z485 10) u12 12),(R (R Z4981 u12 12) u36 36),(R (R u10 Z485 10) u12 12),(R (R u10 Z485 10) u12 12)⟩,⟨(R u21 Z1461 21),Z6069,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R Z2642 u116 116),Z7564,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3341⟩,⟨⟨(R u16 Z727 16),Z5143,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1641,Z6501,Z1641,Z1641⟩,Z2845,Z3603⟩,⟨⟨Z1016,Z5412,Z1016,Z1016⟩,⟨(R u57 Z2070 57),Z6818,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u57 Z2956 57),Z3866⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5869,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2446 44),Z7335,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3246⟩,⟨⟨Z624,(R Z5022 u12 12),Z624,Z624⟩,⟨Z1513,Z6098,Z1513,Z1513⟩,⟨(R u52 (R Z2671 u36 36) 52),Z7666,(R u52 (R Z2671 u36 36) 52),(R u52 (R Z2671 u36 36) 52)⟩,Z3417⟩,⟨⟨(R u65 Z859 65),(R (R Z5317 u22 22) u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z6580,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,Z2869,Z3670⟩,⟨⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R Z5467 u22 22) u36 36),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u98 Z2160 98),Z6854,(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u121 (R u91 Z3029 91) 121),(R (R (R Z4738 u8 8) u12 12) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4902 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u91 Z1380 91),Z5983,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u121 Z2516 121),Z7371,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3276⟩,⟨⟨(R u16 (R u10 Z672 10) 16),(R Z5052 u12 12),(R u16 (R u10 Z672 10) 16),(R u16 (R u10 Z672 10) 16)⟩,⟨Z1547,Z6360,Z1547,Z1547⟩,⟨(R Z2774 u38 38),Z7720,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3488⟩,⟨⟨Z920,Z5352,Z920,Z920⟩,⟨(R Z1815 u97 97),Z6670,(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2894,Z3745⟩,⟨⟨(R Z1144 u85 85),Z5593,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2276,Z6924,Z2276,Z2276⟩,(R u121 Z3132 121),(R (R Z4756 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z4801 u8 8) u22 22) u72 72),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1210,Z5745,Z1210,Z1210⟩,⟨(R Z2354 u38 38),Z6986,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3182⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z4953 u12 12) u22 22),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u91 Z1423 91),Z6038,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u98 Z2586 98),Z7521,(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3311⟩,⟨⟨Z705,Z5115,Z705,Z705⟩,⟨(R u91 Z1598 91),Z6463,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2806,Z7816,Z2806,Z2806⟩,Z3564⟩,⟨⟨(R u91 Z980 91),Z5398,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2019,Z6773,Z2019,Z2019⟩,(R u121 Z2937 121),Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4836 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1249,Z5816,Z1249,Z1249⟩,⟨(R u111 Z2415 111),Z7034,(R u111 Z2415 111),(R u111 Z2415 111)⟩,Z3207⟩,⟨⟨(R u91 Z548 91),(R Z4995 u12 12),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1495 u85 85),Z6077,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u52 Z2648 52),Z7637,(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3355⟩,⟨⟨(R u111 (R u71 Z768 71) 111),(R Z5155 u36 36),(R u111 (R u71 Z768 71) 111),(R u111 (R u71 Z768 71) 111)⟩,⟨Z1650,Z6510,Z1650,Z1650⟩,(R Z2856 u103 103),Z3619⟩,⟨⟨Z1027,(R Z5431 u22 22),Z1027,Z1027⟩,⟨(R u121 Z2096 121),Z6826,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2976 121),Z3875⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u10 Z1324 10),Z5953,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u16 Z2450 16),Z7342,(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3259⟩,⟨⟨(R Z640 u5 5),(R Z5028 u12 12),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1526 u22 22),Z6248,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u37 Z2703 37),Z7685,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3443⟩,⟨⟨Z883,(R Z5323 u22 22),Z883,Z883⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6596,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,Z2873,Z3692⟩,⟨⟨Z1132,(R Z5494 u22 22),Z1132,Z1132⟩,⟨(R u44 Z2179 44),Z6861,(R u44 Z2179 44),(R u44 Z2179 44)⟩,Z3052,(R (R (R Z4742 u8 8) u12 12) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R Z4908 u12 12),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1384 91),Z5987,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u121 Z2529 121),Z7385,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3280⟩,⟨⟨(R u10 Z676 10),Z5077,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1551,Z6370,Z1551,Z1551⟩,⟨(R (R Z2779 u22 22) u38 38),Z7731,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3495⟩,⟨⟨Z926,Z5366,Z926,Z926⟩,⟨Z1851,Z6710,Z1851,Z1851⟩,Z2901,Z3756⟩,⟨⟨(R u21 Z1149 21),Z5659,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u37 Z2294 37),Z6947,(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u121 Z3142 121),(R (R Z4764 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4806 u8 8) u22 22) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1225 u8 8) u22 22),(R Z5770 u36 36),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨Z2362,Z7001,Z2362,Z2362⟩,Z3194⟩,⟨⟨(R u65 Z450 65),(R (R Z4958 u12 12) u22 22),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1427 91),Z6054,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u52 Z2597 52),Z7537,(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3315⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z5125,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R u16 Z1620 16),Z6482,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2829,Z7852,Z2829,Z2829⟩,Z3574⟩,⟨⟨(R u52 Z993 52),Z5403,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6794,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 Z2941 121),Z3830⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z4845 u8 8) u72 72),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1253 u72 72),Z5850,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u111 Z2424 111),Z7309,(R u111 Z2424 111),(R u111 Z2424 111)⟩,Z3211⟩,⟨⟨(R u91 Z558 91),(R Z5010 u12 12),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1500,Z6089,Z1500,Z1500⟩,⟨(R u52 Z2654 52),Z7652,(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3373⟩,⟨⟨(R u16 (R Z800 u12 12) 16),Z5179,(R u16 (R Z800 u12 12) 16),(R u16 (R Z800 u12 12) 16)⟩,⟨(R Z1657 u80 80),Z6526,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u52 Z2860 52),Z3645⟩,⟨⟨(R Z1037 u116 116),(R Z5450 u22 22),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z2117,Z6831,Z2117,Z2117⟩,(R u121 Z2980 121),Z3882⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),(R (R Z4886 u8 8) u72 72),(R (R (R Z163 u8 8) u12 12) u36 36),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨(R Z1354 u74 74),Z5965,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u44 (R u16 Z2454 16) 44),Z7350,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,Z3267⟩,⟨⟨Z647,(R Z5037 u12 12),Z647,Z647⟩,⟨Z1536,Z6263,Z1536,Z1536⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7699,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3449⟩,⟨⟨(R Z905 u22 22),Z5334,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R Z1787 u36 36),Z6620,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u52 Z2877 52),Z3701⟩,⟨⟨Z1136,(R Z5499 u22 22),Z1136,Z1136⟩,⟨(R u44 Z2224 44),Z6873,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R (R Z3102 u108 108) u116 116),(R (R (R Z4746 u8 8) u12 12) u72 72)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z4914 u12 12),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u91 Z1389 91),Z5998,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u52 Z2542 52),Z7396,(R u52 Z2542 52),(R u52 Z2542 52)⟩,Z3291⟩,⟨⟨Z680,Z5085,Z680,Z680⟩,⟨(R u27 Z1559 27),Z6379,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2784,Z7774,Z2784,Z2784⟩,Z3521⟩,⟨⟨Z933,Z5372,Z933,Z933⟩,⟨(R u37 Z1879 37),Z6720,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R Z2908 u116 116),Z3769⟩,⟨⟨Z1157,(R Z5715 u36 36),Z1157,Z1157⟩,⟨(R u101 Z2307 101),Z6956,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3150 121),(R (R Z4788 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4793 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1184 71),Z5730,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u111 (R u101 Z2317 101) 111),Z6974,(R u111 (R u101 Z2317 101) 111),(R u111 (R u101 Z2317 101) 111)⟩,Z3173⟩,⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),(R Z4944 u12 12),(R (R u71 (R Z347 u69 69) 71) u72 72),(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨Z1394,Z6018,Z1394,Z1394⟩,⟨(R u52 Z2556 52),Z7510,(R u52 Z2556 52),(R u52 Z2556 52)⟩,Z3300⟩,⟨⟨(R u16 Z685 16),(R Z5094 u22 22),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u91 Z1585 91),Z6450,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2794,Z7794,Z2794,Z2794⟩,Z3540⟩,⟨⟨(R u27 Z945 27),(R Z5380 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6729,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u57 Z2929 57),Z3813⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4821 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1234,(R Z5780 u36 36),Z1234,Z1234⟩,⟨Z2374,Z7010,Z2374,Z2374⟩,Z3200⟩,⟨⟨(R (R u10 Z482 10) u12 12),(R Z4967 u12 12),(R (R u10 Z482 10) u12 12),(R (R u10 Z482 10) u12 12)⟩,⟨Z1447,Z6066,Z1447,Z1447⟩,⟨Z2636,Z7545,Z2636,Z2636⟩,Z3326⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R Z5138 u36 36),(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨(R u16 Z1626 16),Z6492,(R u16 Z1626 16),(R u16 Z1626 16)⟩,Z2839,Z3598⟩,⟨⟨(R u52 Z1007 52),Z5409,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z6803,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,(R u57 Z2950 57),Z3841⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4856 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5857,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u111 (R Z2433 u103 103) 111),Z7318,(R u111 (R Z2433 u103 103) 111),(R u111 (R Z2433 u103 103) 111)⟩,Z3239⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z5017 u12 12) u36 36),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1507,Z6094,Z1507,Z1507⟩,⟨(R u52 Z2665 52),Z7661,(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3412⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z5313 u22 22),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u98 Z1752 98),Z6571,(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R u52 Z2865 52),Z3665⟩,⟨⟨(R u21 Z1053 21),(R Z5460 u22 22),(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u44 (R u10 Z2133 10) 44),Z6848,(R u44 (R u10 Z2133 10) 44),(R u44 (R u10 Z2133 10) 44)⟩,(R u57 (R u27 Z3012 27) 57),(R (R (R Z4735 u8 8) u12 12) u72 72)⟩⟩,⟨⟨⟨Z177,(R (R Z4895 u8 8) u72 72),Z177,Z177⟩,⟨(R u27 Z1377 27),Z5976,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2475,Z7367,Z2475,Z2475⟩,Z3273⟩,⟨⟨(R Z669 u69 69),(R Z5047 u12 12),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1543,Z6354,Z1543,Z1543⟩,⟨(R u101 Z2740 101),Z7709,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3472⟩,⟨⟨Z913,(R Z5342 u36 36),Z913,Z913⟩,⟨(R (R Z1812 u97 97) u103 103),Z6626,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,Z2888,Z3741⟩,⟨⟨Z1141,Z5572,Z1141,Z1141⟩,⟨(R u44 (R (R Z2247 u12 12) u36 36) 44),Z6920,(R u44 (R (R Z2247 u12 12) u36 36) 44),(R u44 (R (R Z2247 u12 12) u36 36) 44)⟩,(R u57 Z3112 57),(R (R Z4752 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4797 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1201,Z5737,Z1201,Z1201⟩,⟨Z2339,Z6981,Z2339,Z2339⟩,Z3178⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),(R Z4948 u12 12),(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R u27 Z1401 27),Z6024,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u98 Z2577 98),Z7516,(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3308⟩,⟨⟨(R u10 Z689 10),(R Z5101 u22 22),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1592 91),Z6460,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2803 u102 102),Z7806,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3548⟩,⟨⟨(R u91 Z973 91),Z5390,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1961 37),Z6768,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2933 121),Z3818⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4831 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1242,Z5798,Z1242,Z1242⟩,⟨(R Z2380 u102 102),Z7024,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3204⟩,⟨⟨(R u91 Z541 91),(R Z4987 u12 12),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u21 Z1467 21),Z6070,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R Z2644 u116 116),Z7565,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3351⟩,⟨⟨(R (R Z750 u7 7) u47 47),Z5144,(R (R Z750 u7 7) u47 47),(R (R Z750 u7 7) u47 47)⟩,⟨Z1643,Z6502,Z1643,Z1643⟩,Z2847,Z3604⟩,⟨⟨Z1018,Z5415,Z1018,Z1018⟩,⟨(R u57 Z2076 57),Z6820,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u121 Z2973 121),Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1307,Z5870,Z1307,Z1307⟩,⟨(R u44 Z2447 44),Z7337,(R u44 Z2447 44),(R u44 Z2447 44)⟩,(R u111 Z3247 111)⟩,⟨⟨Z630,(R Z5024 u12 12),Z630,Z630⟩,⟨Z1519,Z6100,Z1519,Z1519⟩,⟨(R u52 (R Z2672 u36 36) 52),Z7675,(R u52 (R Z2672 u36 36) 52),(R u52 (R Z2672 u36 36) 52)⟩,Z3418⟩,⟨⟨(R u65 Z866 65),(R Z5320 u22 22),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z6590,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,(R u52 Z2870 52),Z3689⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R Z5468 u22 22) u36 36),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R (R Z2166 u74 74) u108 108),Z6855,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u121 (R u91 Z3038 91) 121),(R (R (R Z4739 u8 8) u12 12) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4903 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u91 Z1381 91),Z5984,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u121 Z2519 121),Z7374,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3277⟩,⟨⟨(R u16 Z673 16),(R Z5053 u12 12),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1548,Z6366,Z1548,Z1548⟩,⟨(R (R Z2776 u22 22) u38 38),Z7721,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3489⟩,⟨⟨Z921,(R Z5353 u36 36),Z921,Z921⟩,⟨(R (R Z1817 u97 97) u103 103),Z6702,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z2895,Z3746⟩,⟨⟨(R Z1145 u85 85),Z5594,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z2281 37),Z6926,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 Z3136 121),(R (R Z4757 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4802 u8 8) u22 22) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1219,Z5747,Z1219,Z1219⟩,⟨(R Z2355 u38 38),Z6989,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3183⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R (R Z4955 u12 12) u22 22),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u91 Z1424 91),Z6040,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u98 Z2587 98),Z7531,(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3312⟩,⟨⟨Z706,Z5116,Z706,Z706⟩,⟨Z1606,Z6464,Z1606,Z1606⟩,⟨Z2815,Z7817,Z2815,Z2815⟩,Z3566⟩,⟨⟨(R u91 Z982 91),Z5399,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z2032 u36 36) u38 38),Z6776,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,(R u121 Z2938 121),Z3824⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z4838 u8 8) u72 72),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1250 u72 72),Z5838,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u111 Z2418 111),Z7035,(R u111 Z2418 111),(R u111 Z2418 111)⟩,Z3208⟩,⟨⟨(R u91 Z550 91),(R Z4998 u12 12),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1496,Z6078,Z1496,Z1496⟩,⟨(R u52 Z2649 52),Z7640,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3357⟩,⟨⟨(R u111 (R u71 Z770 71) 111),Z5173,(R u111 (R u71 Z770 71) 111),(R u111 (R u71 Z770 71) 111)⟩,⟨(R Z1653 u80 80),Z6512,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R Z2857 u103 103),Z3620⟩,⟨⟨Z1029,(R Z5432 u22 22),Z1029,Z1029⟩,⟨(R u121 Z2100 121),Z6827,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2977 121),Z3879⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4869 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u10 Z1327 10),Z5954,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u16 Z2451 16),Z7344,(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3264⟩,⟨⟨(R Z642 u5 5),(R Z5029 u12 12),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1529,Z6258,Z1529,Z1529⟩,⟨(R u37 Z2708 37),Z7686,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3445⟩,⟨⟨Z892,(R Z5324 u22 22),Z892,Z892⟩,⟨Z1765,Z6598,Z1765,Z1765⟩,Z2874,Z3694⟩,⟨⟨Z1133,(R Z5495 u22 22),Z1133,Z1133⟩,⟨(R u111 Z2207 111),Z6862,(R u111 Z2207 111),(R u111 Z2207 111)⟩,(R u52 (R u44 Z3069 44) 52),(R (R (R Z4743 u8 8) u12 12) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R Z4909 u12 12),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1385 91),Z5994,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u121 Z2532 121),Z7386,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3282⟩,⟨⟨(R u10 Z677 10),Z5082,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1552,Z6371,Z1552,Z1552⟩,⟨Z2780,Z7732,Z2780,Z2780⟩,Z3496⟩,⟨⟨Z930,Z5367,Z930,Z930⟩,⟨(R u98 Z1857 98),Z6715,(R u98 Z1857 98),(R u98 Z1857 98)⟩,Z2905,Z3763⟩,⟨⟨(R u21 Z1150 21),(R Z5670 u36 36),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u37 Z2296 37),Z6950,(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u121 Z3143 121),(R (R (R Z4784 u8 8) u22 22) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4808 u8 8) u22 22) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1227 u8 8) u22 22),(R Z5774 u36 36),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2365,Z7003,Z2365,Z2365⟩,Z3195⟩,⟨⟨(R Z455 u74 74),(R (R Z4959 u12 12) u22 22),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1428 91),Z6056,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u52 Z2600 52),Z7538,(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3317⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z5127,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨Z1621,Z6484,Z1621,Z1621⟩,Z2830,Z3575⟩,⟨⟨Z1001,Z5404,Z1001,Z1001⟩,⟨(R (R Z2036 u8 8) u36 36),Z6795,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,(R u121 Z2942 121),Z3833⟩⟩,⟨⟨⟨Z88,(R (R Z4847 u8 8) u72 72),Z88,Z88⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5851,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u111 Z2427 111),Z7311,(R u111 Z2427 111),(R u111 Z2427 111)⟩,(R Z3232 u47 47)⟩,⟨⟨(R (R Z612 u74 74) u80 80),(R (R Z5013 u12 12) u36 36),(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨Z1501,Z6090,Z1501,Z1501⟩,⟨(R u52 Z2656 52),Z7654,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3375⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z5180,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R Z1658 u80 80),Z6530,(R Z1658 u80 80),(R Z1658 u80 80)⟩,Z2861,Z3649⟩,⟨⟨(R Z1038 u116 116),(R Z5452 u22 22),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u44 Z2118 44),Z6833,(R u44 Z2118 44),(R u44 Z2118 44)⟩,(R u121 Z2981 121),Z3883⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4887 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1355,Z5966,Z1355,Z1355⟩,⟨(R u16 Z2455 16),Z7351,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3268⟩,⟨⟨Z648,(R Z5038 u12 12),Z648,Z648⟩,⟨Z1537,Z6264,Z1537,Z1537⟩,⟨(R u101 Z2729 101),Z7702,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3463⟩,⟨⟨(R Z906 u22 22),Z5335,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R Z1788 u36 36),Z6621,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u52 Z2878 52),Z3727⟩,⟨⟨Z1137,(R Z5500 u22 22),Z1137,Z1137⟩,⟨(R u44 Z2226 44),Z6881,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R (R Z3103 u108 108) u116 116),(R (R (R Z4747 u8 8) u12 12) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R Z4917 u12 12),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u91 Z1390 91),Z5999,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u52 Z2545 52),Z7503,(R u52 Z2545 52),(R u52 Z2545 52)⟩,Z3292⟩,⟨⟨Z681,(R Z5089 u22 22),Z681,Z681⟩,⟨(R u27 Z1564 27),Z6380,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2786,Z7775,Z2786,Z2786⟩,Z3522⟩,⟨⟨Z934,(R Z5376 u36 36),Z934,Z934⟩,⟨(R u37 Z1880 37),Z6722,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2909,Z3795⟩,⟨⟨(R u21 Z1163 21),Z5721,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u101 Z2310 101),Z6957,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3158,(R (R (R Z4789 u8 8) u36 36) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4794 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u71 Z1193 71),Z5734,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u101 Z2320 101),Z6976,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3174⟩,⟨⟨(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),(R Z4945 u12 12),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103)⟩,⟨(R u27 Z1395 27),Z6021,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2559,Z7511,Z2559,Z2559⟩,Z3301⟩,⟨⟨(R u16 Z686 16),(R Z5098 u22 22),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u91 Z1586 91),Z6451,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2797,Z7795,Z2797,Z2797⟩,Z3545⟩,⟨⟨(R u27 Z947 27),Z5382,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u101 Z1901 101),Z6730,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2930 121),Z3814⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R (R Z4822 u8 8) u72 72),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1236,(R Z5781 u36 36),Z1236,Z1236⟩,⟨(R Z2376 u102 102),Z7013,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3201⟩,⟨⟨(R (R u10 Z483 10) u12 12),(R Z4970 u12 12),(R (R u10 Z483 10) u12 12),(R (R u10 Z483 10) u12 12)⟩,⟨(R u21 Z1455 21),Z6067,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2639,Z7554,Z2639,Z2639⟩,Z3328⟩,⟨⟨Z724,Z5139,Z724,Z724⟩,⟨Z1628,Z6498,Z1628,Z1628⟩,Z2841,Z3599⟩,⟨⟨(R u52 Z1008 52),Z5410,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),Z6804,(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,(R u57 Z2951 57),Z3854⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4857 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5863,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u111 (R Z2434 u103 103) 111),Z7332,(R u111 (R Z2434 u103 103) 111),(R u111 (R Z2434 u103 103) 111)⟩,(R u111 Z3240 111)⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),(R (R Z5018 u12 12) u36 36),(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨Z1510,Z6095,Z1510,Z1510⟩,⟨(R u52 (R Z2668 u36 36) 52),Z7664,(R u52 (R Z2668 u36 36) 52),(R u52 (R Z2668 u36 36) 52)⟩,Z3413⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z5315 u22 22),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u98 Z1753 98),Z6572,(R u98 Z1753 98),(R u98 Z1753 98)⟩,(R u52 Z2866 52),Z3666⟩,⟨⟨(R u21 Z1057 21),(R Z5461 u22 22),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u10 Z2136 10),Z6850,(R u10 Z2136 10),(R u10 Z2136 10)⟩,(R u57 (R u27 Z3014 27) 57),(R (R (R (R Z4736 u8 8) u12 12) u22 22) u72 72)⟩⟩,⟨⟨⟨Z187,(R (R Z4898 u8 8) u72 72),Z187,Z187⟩,⟨(R u91 Z1378 91),Z5981,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2487 u80 80) u108 108),Z7368,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3274⟩,⟨⟨(R Z670 u69 69),(R Z5048 u12 12),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1544,Z6356,Z1544,Z1544⟩,⟨(R Z2748 u85 85),Z7710,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3473⟩,⟨⟨Z914,Z5348,Z914,Z914⟩,⟨(R (R Z1813 u97 97) u103 103),Z6628,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,Z2889,Z3742⟩,⟨⟨(R Z1142 u85 85),Z5574,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u44 (R (R Z2248 u12 12) u36 36) 44),Z6921,(R u44 (R (R Z2248 u12 12) u36 36) 44),(R u44 (R (R Z2248 u12 12) u36 36) 44)⟩,(R u57 Z3117 57),(R (R (R Z4753 u8 8) u22 22) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4799 u8 8) u22 22) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1206,Z5743,Z1206,Z1206⟩,⟨(R Z2351 u38 38),Z6983,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3180⟩,⟨⟨Z406,(R Z4949 u12 12),Z406,Z406⟩,⟨(R u91 Z1421 91),Z6026,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u98 Z2584 98),Z7519,(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3309⟩,⟨⟨(R u10 Z690 10),Z5104,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1596 91),Z6461,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2804 u102 102),Z7807,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3550⟩,⟨⟨(R u91 Z977 91),Z5392,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1970 37),Z6770,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2934 121),Z3820⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R (R Z4832 u8 8) u72 72),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1245,Z5812,Z1245,Z1245⟩,⟨(R u111 Z2411 111),Z7025,(R u111 Z2411 111),(R u111 Z2411 111)⟩,Z3205⟩,⟨⟨(R u91 Z544 91),(R Z4989 u12 12),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1470,Z6071,Z1470,Z1470⟩,⟨(R Z2645 u116 116),Z7634,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3352⟩,⟨⟨(R u71 Z764 71),Z5146,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1645,Z6503,Z1645,Z1645⟩,(R Z2853 u103 103),Z3613⟩,⟨⟨Z1021,Z5416,Z1021,Z1021⟩,⟨Z2086,Z6821,Z2086,Z2086⟩,(R u121 Z2974 121),Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u10 Z1319 10),Z5871,(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R u44 (R u16 Z2448 16) 44),Z7340,(R u44 (R u16 Z2448 16) 44),(R u44 (R u16 Z2448 16) 44)⟩,(R u111 Z3251 111)⟩,⟨⟨Z634,(R Z5025 u12 12),Z634,Z634⟩,⟨(R Z1521 u22 22),Z6238,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u52 (R Z2673 u36 36) 52),Z7676,(R u52 (R Z2673 u36 36) 52),(R u52 (R Z2673 u36 36) 52)⟩,Z3420⟩,⟨⟨(R u65 Z872 65),(R Z5321 u22 22),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z6592,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,(R u52 Z2871 52),Z3690⟩,⟨⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R Z5489 u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨Z2170,Z6857,Z2170,Z2170⟩,(R u121 (R u91 Z3040 91) 121),(R (R (R Z4740 u8 8) u12 12) u72 72)⟩⟩,⟨⟨⟨Z247,(R Z4905 u12 12),Z247,Z247⟩,⟨(R u91 Z1382 91),Z5985,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u121 Z2523 121),Z7375,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3278⟩,⟨⟨(R u16 Z674 16),(R Z5073 u22 22),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1549,Z6368,Z1549,Z1549⟩,⟨(R (R Z2777 u22 22) u38 38),Z7722,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3491⟩,⟨⟨Z922,Z5359,Z922,Z922⟩,⟨(R u98 Z1845 98),Z6704,(R u98 Z1845 98),(R u98 Z1845 98)⟩,Z2899,Z3747⟩,⟨⟨(R Z1146 u85 85),(R Z5612 u36 36),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z2284 37),Z6929,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 Z3137 121),(R (R (R Z4758 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z4803 u8 8) u22 22) u36 36) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1223 u22 22),Z5748,(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨Z2356,Z6990,Z2356,Z2356⟩,Z3184⟩,⟨⟨(R u1 Z424 1),(R (R (R Z4956 u12 12) u22 22) u36 36),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1425 91),Z6046,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2589 u116 116),Z7533,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3313⟩,⟨⟨Z707,(R Z5117 u36 36),Z707,Z707⟩,⟨(R u16 Z1614 16),Z6470,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2824,Z7840,Z2824,Z2824⟩,Z3570⟩,⟨⟨Z985,Z5400,Z985,Z985⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6777,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u121 Z2939 121),Z3825⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4842 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1251 u72 72),Z5844,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u111 Z2420 111),Z7036,(R u111 Z2420 111),(R u111 Z2420 111)⟩,Z3209⟩,⟨⟨(R u91 Z554 91),(R Z5005 u12 12),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1498 u85 85),Z6079,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u52 Z2651 52),Z7641,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3359⟩,⟨⟨(R u16 (R (R Z798 u8 8) u12 12) 16),Z5174,(R u16 (R (R Z798 u8 8) u12 12) 16),(R u16 (R (R Z798 u8 8) u12 12) 16)⟩,⟨Z1654,Z6522,Z1654,Z1654⟩,(R Z2858 u103 103),Z3642⟩,⟨⟨Z1032,(R Z5441 u22 22),Z1032,Z1032⟩,⟨(R u121 Z2106 121),Z6828,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2978 121),Z3880⟩⟩,⟨⟨⟨Z141,(R (R Z4883 u8 8) u72 72),Z141,Z141⟩,⟨Z1329,Z5955,Z1329,Z1329⟩,⟨(R u44 Z2452 44),Z7345,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3265⟩,⟨⟨(R Z643 u5 5),(R Z5033 u12 12),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1532,Z6260,Z1532,Z1532⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7687,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3446⟩,⟨⟨Z898,(R Z5325 u22 22),Z898,Z898⟩,⟨Z1782,Z6606,Z1782,Z1782⟩,Z2875,Z3696⟩,⟨⟨Z1134,(R Z5496 u22 22),Z1134,Z1134⟩,⟨(R u111 Z2214 111),Z6871,(R u111 Z2214 111),(R u111 Z2214 111)⟩,(R (R Z3099 u108 108) u116 116),(R (R (R Z4744 u8 8) u12 12) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),(R Z4910 u12 12),(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u91 Z1387 91),Z5996,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2537 u97 97),Z7387,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3283⟩,⟨⟨(R u10 Z678 10),Z5083,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u27 Z1554 27),Z6372,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2781,Z7770,Z2781,Z2781⟩,Z3517⟩,⟨⟨Z931,Z5369,Z931,Z931⟩,⟨(R (R Z1869 u108 108) u116 116),Z6717,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,(R Z2906 u116 116),Z3765⟩,⟨⟨(R u21 Z1152 21),Z5698,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R Z2299 u47 47),Z6951,(R Z2299 u47 47),(R Z2299 u47 47)⟩,(R u121 Z3144 121),(R (R Z4786 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4809 u8 8) u22 22) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1228,(R Z5775 u36 36),Z1228,Z1228⟩,⟨Z2367,Z7006,Z2367,Z2367⟩,Z3196⟩,⟨⟨(R u10 Z465 10),(R (R Z4962 u12 12) u22 22),(R u10 Z465 10),(R u10 Z465 10)⟩,⟨(R u91 Z1429 91),Z6058,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2606,Z7540,Z2606,Z2606⟩,Z3319⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R Z5128 u36 36),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R u16 Z1622 16),Z6486,(R u16 Z1622 16),(R u16 Z1622 16)⟩,Z2833,Z3579⟩,⟨⟨(R u52 Z1002 52),Z5405,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6797,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,(R u121 Z2943 121),Z3835⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5852,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u111 (R Z2429 u103 103) 111),Z7312,(R u111 (R Z2429 u103 103) 111),(R u111 (R Z2429 u103 103) 111)⟩,Z3233⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),(R (R Z5014 u12 12) u36 36),(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨Z1503,Z6091,Z1503,Z1503⟩,⟨(R u52 Z2658 52),Z7657,(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3376⟩,⟨⟨(R u16 (R (R Z802 u8 8) u12 12) 16),Z5183,(R u16 (R (R Z802 u8 8) u12 12) 16),(R u16 (R (R Z802 u8 8) u12 12) 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6532,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2862,Z3651⟩,⟨⟨(R Z1039 u116 116),(R Z5457 u22 22),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u44 (R u10 Z2121 10) 44),Z6836,(R u44 (R u10 Z2121 10) 44),(R u44 (R u10 Z2121 10) 44)⟩,(R u121 Z2982 121),Z3884⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z4890 u8 8) u72 72),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R Z1356 u74 74),Z5967,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u111 Z2463 111),Z7352,(R u111 Z2463 111),(R u111 Z2463 111)⟩,Z3269⟩,⟨⟨Z650,(R Z5039 u12 12),Z650,Z650⟩,⟨Z1540,Z6282,Z1540,Z1540⟩,⟨(R u101 Z2732 101),Z7703,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3469⟩,⟨⟨(R Z908 u22 22),Z5337,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R Z1789 u36 36),Z6622,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2879,Z3729⟩,⟨⟨Z1138,(R Z5502 u22 22),Z1138,Z1138⟩,⟨(R u44 Z2229 44),Z6882,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u57 Z3106 57),(R (R (R Z4748 u8 8) u12 12) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R Z4918 u12 12),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u91 Z1391 91),Z6000,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2548,Z7504,Z2548,Z2548⟩,Z3294⟩,⟨⟨(R u16 (R u10 Z682 10) 16),(R Z5090 u22 22),(R u16 (R u10 Z682 10) 16),(R u16 (R u10 Z682 10) 16)⟩,⟨(R u27 Z1571 27),Z6390,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2788,Z7784,Z2788,Z2788⟩,Z3524⟩,⟨⟨Z935,(R Z5377 u36 36),Z935,Z935⟩,⟨(R u37 Z1882 37),Z6723,(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R Z2910 u116 116),Z3799⟩,⟨⟨(R Z1173 u7 7),Z5723,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u101 Z2311 101),Z6958,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3166,(R (R Z4790 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32091 ok32091)
