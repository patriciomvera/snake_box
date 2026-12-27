import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s41385 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440955) (lf 999880489727410196) (lf 57349)) (node (lf 125906229436579) (lf 1026919680415924276) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819325103) (lf 810733699665920028) (lf 12819325103) (lf 12819325103)) (node (lf 8634112179769926238370) (lf 1112518860265586708) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 324272367914237956) (lf 13087637648) (lf 8707746005082144538672) (lf 324272367914237956)) (node (lf 1433647) (lf 1035944471856726100) (lf 1433647) (lf 1433647)) (node (lf 6040436802) (lf 8265006128515753967656) (lf 6040436802) (lf 6040436802)) (node (lf 132507057873069) (lf 936856486645727300) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3099287206958601510916) (lf 864776894858919964) (lf 3099287206958601510916) (lf 3099287206958601510916)) (node (lf 1466515) (lf 1144052856904466556) (lf 1466515) (lf 1466515)) (node (lf 1744981) (lf 1144009971320029230) (lf 1744981) (lf 1744981)) (node (lf 8121131061) (lf 7674539163777948139528) (lf 8121131061) (lf 8121131061))) (node (node (lf 237589) (lf 1035935127954047016) (lf 237589) (lf 237589)) (node (lf 8254890043) (lf 117657408553032) (lf 8254890043) (lf 8254890043)) (node (lf 14967070875) (lf 806229004821676040) (lf 14967070875) (lf 14967070875)) (node (lf 16980484285) (lf 738668412804562958) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1597575) (lf 3490135) (lf 8707709964190497603610) (lf 1597575)) (node (lf 11342766243) (lf 1026927929907249210) (lf 11342766243) (lf 11342766243)) (node (lf 106115691421873) (lf 8265105201110486532124) (lf 106115691421873) (lf 106115691421873)) (node (lf 15369789605) (lf 806241101328810020) (lf 15369789605) (lf 15369789605))) (node (node (lf 1171595) (lf 123158389719136) (lf 882808889648119868) (lf 1171595)) (node (lf 104465417232550) (lf 1080981571400237142) (lf 104465417232550) (lf 104465417232550)) (node (lf 14027432133) (lf 1026919682630516788) (lf 14027432133) (lf 14027432133)) (node (lf 7584145455) (lf 1112511167039520838) (lf 7584145455) (lf 7584145455))) (node (node (lf 5838659603) (lf 1116999920441557020) (lf 5838659603) (lf 5838659603)) (node (lf 134702322458773) (lf 1008892088102420508) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443416773) (lf 1080969471201968192) (lf 16443416773) (lf 16443416773)) (node (lf 16443416757) (lf 8707655911099364409352) (lf 16443416757) (lf 16443416757))) (node (node (lf 6375858207) (lf 11543863368) (lf 6375858207) (lf 6375858207)) (node (lf 33539064504349) (lf 5829873772398985314328) (lf 33539064504349) (lf 33539064504349)) (node (lf 1135026967093543068) (lf 936847137911209992) (lf 1135026967093543068) (lf 1135026967093543068)) (node (lf 70927023808609) (lf 8191237152325639897102) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 4630683653) (lf 3391859) (lf 7305703376888051138596) (lf 4630683653)) (node (lf 10920724719606218145828) (lf 1026926277485690944) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1613893) (lf 1008900885134966814) (lf 1613893) (lf 1613893)) (node (lf 13208400238163494748198) (lf 1112496871911751728) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 97316511015049) (lf 94568201674776) (lf 8707800059272789360708) (lf 97316511015049)) (node (lf 97318524526737) (lf 1135030264486920288) (lf 97318524526737) (lf 97318524526737)) (node (lf 647183) (lf 116559775957064) (lf 647183) (lf 647183)) (node (lf 70926084186161) (lf 135803645722704) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 3825410057) (lf 954870333990141982) (lf 3825410057) (lf 3825410057)) (node (lf 1564839) (lf 1134993977180651550) (lf 1564839) (lf 1564839)) (node (lf 14430036119) (lf 9372062987713613070400) (lf 14430036119) (lf 14430036119)) (node (lf 2040053) (lf 891787501600555016) (lf 2040053) (lf 2040053))) (node (node (lf 6509813789) (lf 139649520590974) (lf 6509813789) (lf 6509813789)) (node (lf 139100906021045) (lf 7084333434206809341976) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202833862871) (lf 846775145766289422) (lf 140202833862871) (lf 140202833862871)) (node (lf 4759827490548327645248) (lf 7674539170375017906196) (lf 4759827490548327645248) (lf 4759827490548327645248)))) (node (node (node (lf 4764852231) (lf 3473789) (lf 891802894763343908) (lf 4764852231)) (node (lf 11879653513) (lf 125357412614216) (lf 11879653513) (lf 11879653513)) (node (lf 3763487111394867298310) (lf 9371954882630858309662) (lf 3763487111394867298310) (lf 3763487111394867298310)) (node (lf 1117024664420122792) (lf 882808889044140092) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 10403094675) (lf 1116999920173121560) (lf 10403094675) (lf 10403094675)) (node (lf 132503030800529) (lf 1117019164512288870) (lf 132503030800529) (lf 132503030800529)) (node (lf 132506252353681) (lf 1144037462198173792) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007219) (lf 8707502788712033533960) (lf 2007219) (lf 2007219))) (node (node (lf 405355854314045467) (lf 878297596123529256) (lf 405355854314045467) (lf 405355854314045467)) (node (lf 8120639529) (lf 138550009004156) (lf 8120639529) (lf 8120639529)) (node (lf 136353804877976) (lf 9372063005305799114848) (lf 136353804877976) (lf 136353804877976)) (node (lf 16846250171) (lf 666610818766503950) (lf 16846250171) (lf 16846250171))) (node (node (lf 319523) (lf 1116988374428614702) (lf 319523) (lf 319523)) (node (lf 9298023808194401632412) (lf 8264898035527627112476) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8657838175) (lf 98415821193230) (lf 8657838175) (lf 8657838175)) (node (lf 3506473) (lf 8191201126827155750932) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 286727) (lf 3457353) (lf 8707601877799440515098) (lf 286727)) (node (lf 125906229502117) (lf 1080971125033140276) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325167) (lf 864776895194464284) (lf 17114325167) (lf 17114325167)) (node (lf 55531981545509) (lf 846775146571595802) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 84122371432583) (lf 98965711314996) (lf 8707755012281399296048) (lf 84122371432583)) (node (lf 4228259887) (lf 1117009265149542484) (lf 4228259887) (lf 4228259887)) (node (lf 1925325) (lf 9150593959243499175976) (lf 1925325) (lf 1925325)) (node (lf 139104396091621) (lf 1112511166905303108) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 117110136316053) (lf 954848892238331932) (lf 117110136316053) (lf 117110136316053)) (node (lf 93089501971846011145191444) (lf 810731505474502680) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1531270608053633044) (lf 864790089333997620) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 7852564565) (lf 6493992579054663139336) (lf 7852564565) (lf 7852564565))) (node (node (lf 103914386186389) (lf 1116999921246863400) (lf 103914386186389) (lf 103914386186389)) (node (lf 94905178124558541550665754) (lf 138548129792072) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980336797) (lf 792708304630841352) (lf 16980336797) (lf 16980336797)) (node (lf 8658083903) (lf 7674638246268285353998) (lf 8658083903) (lf 8658083903)))) (node (node (node (lf 1335443) (lf 3514795) (lf 882790197950447642) (lf 1335443)) (node (lf 11745419427) (lf 1116999922454822970) (lf 11745419427) (lf 11745419427)) (node (lf 106115624304824) (lf 9298167905236374257692) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906676933) (lf 891811143516471332) (lf 15906676933) (lf 15906676933))) (node (node (lf 42884040613894) (lf 126456924602470) (lf 891816088902877244) (lf 42884040613894)) (node (lf 104465350049934) (lf 1135024766928781398) (lf 104465350049934) (lf 104465350049934)) (node (lf 15906480325) (lf 954865387127341114) (lf 15906480325) (lf 15906480325)) (node (lf 69276749578286) (lf 1112518863621029958) (lf 69276749578286) (lf 69276749578286))) (node (node (lf 10671562903) (lf 1144021518205829148) (lf 10671562903) (lf 10671562903)) (node (lf 9002839869819446395028) (lf 1144000076923781148) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295802005) (lf 9371900858127027437632) (lf 14295802005) (lf 14295802005)) (node (lf 1040503) (lf 7674692286165279014920) (lf 1040503) (lf 1040503))) (node (node (lf 122606218076303) (lf 117659288035414) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723839311925) (lf 6641530511643681980440) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332690034719) (lf 1062947927477813256) (lf 53332690034719) (lf 53332690034719)) (node (lf 70927023611969) (lf 8191246159524894654478) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 13221568645) (lf 3539315) (lf 7305757420083579682852) (lf 13221568645)) (node (lf 10920724719606218129416) (lf 1080969473014235200) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 450406146856468484) (lf 1135001674701570078) (lf 450406146856468484) (lf 450406146856468484)) (node (lf 1108012517094375590) (lf 936845484885434416) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 96766755192968) (lf 878300893584719896) (lf 1062957272789778500) (lf 96766755192968)) (node (lf 132503030849705) (lf 1035953271707844708) (lf 132503030849705) (lf 132503030849705)) (node (lf 14966972615) (lf 136350985551944) (lf 14966972615) (lf 14966972615)) (node (lf 16175177905) (lf 122054381592670) (lf 16175177905) (lf 16175177905))) (node (node (lf 10268893321) (lf 1026927928028200990) (lf 10268893321) (lf 10268893321)) (node (lf 2023591) (lf 92368640999464) (lf 2023591) (lf 2023591)) (node (lf 16711868629) (lf 1026943867054456904) (lf 16711868629) (lf 16711868629)) (node (lf 8389615707) (lf 8707863076682223829000) (lf 8389615707) (lf 8389615707))) (node (node (lf 4362313753) (lf 878304193596047406) (lf 4362313753) (lf 4362313753)) (node (lf 106115557138589) (lf 9371810764144247308312) (lf 106115557138589) (lf 106115557138589)) (node (lf 140202699612319) (lf 1112497969141694478) (lf 140202699612319) (lf 140202699612319)) (node (lf 3547567) (lf 7674584206371291693076) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 3383707) (lf 8707863092075386617892) (lf 11208302727)) (node (lf 475182) (lf 136348770959432) (lf 475182) (lf 475182)) (node (lf 963883583311200390) (lf 783720904437121064) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136355549839528) (lf 936852084572684348) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 7748434236364146507923) (lf 1144021517937393688) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8855234388183685070992) (lf 1144040762276560998) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8855446076609906966672) (lf 1117024660526923888) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2023603) (lf 6493920521460625080328) (lf 2023603) (lf 2023603))) (node (node (lf 6862900449933387776138) (lf 878304193193394216) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12416622745) (lf 1080959577745129518) (lf 12416622745) (lf 12416622745)) (node (lf 6376087635) (lf 9298276037806919712880) (lf 6376087635) (lf 6376087635)) (node (lf 70926889558125) (lf 7305604285601620901902) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1017911383462019235) (lf 1144009972192886830) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 4362592303) (lf 864785696924631068) (lf 4362592303) (lf 4362592303)) (node (lf 15101321425) (lf 792714901700608020) (lf 15101321425) (lf 15101321425)) (node (lf 3424565) (lf 7674728321559367811092) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1106053) (lf 3424597) (lf 7674638252865355120666) (lf 1106053)) (node (lf 8412490009117514285188) (lf 1135014320561684532) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8657575999) (lf 8855301932278463594524) (lf 8657575999) (lf 8657575999)) (node (lf 64328208785445) (lf 936833392875012122) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 92919001325701) (lf 107215269789760) (lf 936845488106897456) (lf 92919001325701)) (node (lf 4228243471) (lf 1144030862913814612) (lf 4228243471) (lf 4228243471)) (node (lf 1925327) (lf 1026916384095633454) (lf 1925327) (lf 1925327)) (node (lf 139104127590573) (lf 107760730431556) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7822230220957885309074) (lf 1008892087766876188) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 103916265447589) (lf 711654512695427100) (lf 103916265447589) (lf 103916265447589)) (node (lf 1531287650685190164) (lf 1008905279020531764) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 16712114405) (lf 8191093033839028895752) (lf 16712114405) (lf 16712114405))) (node (node (lf 103364630364308) (lf 1144021519011135528) (lf 103364630364308) (lf 103364630364308)) (node (lf 1126004373065261234) (lf 1026943870007279712) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16980385949) (lf 846775145363636232) (lf 16980385949) (lf 16980385949)) (node (lf 140204511772862) (lf 7231970431693979353102) (lf 140204511772862) (lf 140204511772862)))) (node (node (node (lf 73733) (lf 3506533) (lf 891797397205205018) (lf 73733)) (node (lf 15503515783) (lf 105562444988480) (lf 15503515783) (lf 15503515783)) (node (lf 1597507) (lf 9372026939125384740892) (lf 1597507) (lf 1597507)) (node (lf 15369543845) (lf 1112503468176310308) (lf 15369543845) (lf 15369543845))) (node (node (lf 96217938927759) (lf 136352529252472) (lf 8707863105269526151228) (lf 96217938927759)) (node (lf 62126769446959) (lf 1026943873429831776) (lf 62126769446959) (lf 62126769446959)) (node (lf 6376005711) (lf 1116994973712973882) (lf 6376005711) (lf 6376005711)) (node (lf 1974385) (lf 1112511167710609488) (lf 1974385) (lf 1974385))) (node (node (lf 14429708439) (lf 107213927727134) (lf 14429708439) (lf 14429708439)) (node (lf 1515699) (lf 810734804009386014) (lf 1515699) (lf 1515699)) (node (lf 12618104422856248672326) (lf 9298167925027583557696) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2089207) (lf 7305793433487435923464) (lf 2089207) (lf 2089207))) (node (node (lf 855771350710796430) (lf 125357413204068) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 558479892791328796) (lf 8264843990133075312664) (lf 558479892791328796) (lf 558479892791328796)) (node (lf 69825364451415) (lf 74775381598216) (lf 69825364451415) (lf 69825364451415)) (node (lf 70926889525345) (lf 8707800029585975410702) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 882795696851320965) (lf 3449251) (lf 7305793448880598712356) (lf 882795696851320965)) (node (lf 11342766217) (lf 1135012668542779456) (lf 11342766217) (lf 11342766217)) (node (lf 1026937276495052932) (lf 9297942726354516951070) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16712081639) (lf 999897535378866224) (lf 16712081639) (lf 16712081639))) (node (node (lf 936845489248256136) (lf 107212584845336) (lf 8707863110767084290118) (lf 936845489248256136)) (node (lf 106114751766697) (lf 1117018065000661092) (lf 106114751766697) (lf 106114751766697)) (node (lf 62128917192777) (lf 1117009267364134996) (lf 62128917192777) (lf 62128917192777)) (node (lf 958563) (lf 5682236760618164142088) (lf 958563) (lf 958563))) (node (node (lf 12416393353) (lf 1116999920575774750) (lf 12416393353) (lf 12416393353)) (node (lf 4362543157) (lf 105564660170816) (lf 4362543157) (lf 4362543157)) (node (lf 16711868569) (lf 1144052852273938504) (lf 16711868569) (lf 16711868569)) (node (lf 8255135803) (lf 6051198666989325418510) (lf 8255135803) (lf 8255135803))) (node (node (lf 35186385584152) (lf 963865987097739310) (lf 35186385584152) (lf 35186385584152)) (node (lf 139101174472861) (lf 9371954879332323426328) (lf 139101174472861) (lf 139101174472861)) (node (lf 8265145767599913156766) (lf 1112503466699915278) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3522835) (lf 7231916391796985692180) (lf 3522835) (lf 3522835)))) (node (node (node (lf 13355835527) (lf 85771571191836) (lf 7305757426680649449520) (lf 13355835527)) (node (lf 130304812916909) (lf 139647305891912) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535120453701) (lf 1008900885806055464) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941613) (lf 1062952878165819452) (lf 1941613) (lf 1941613))) (node (node (lf 29139004497941) (lf 878294296783290396) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466419) (lf 1135039060579942512) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 1144050656337707128) (lf 6107603027) (lf 6107603027)) (node (lf 1859795) (lf 8191020976244990836744) (lf 1859795) (lf 1859795))) (node (node (lf 8043618172539877081226) (lf 107213658587176) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711688377) (lf 864793392700719162) (lf 16711688377) (lf 16711688377)) (node (lf 8255135771) (lf 98418102820912) (lf 8255135771) (lf 8255135771)) (node (lf 14020102025499227619388) (lf 693632416530776078) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 55528894275619) (lf 878307492533633076) (lf 55528894275619) (lf 55528894275619)) (node (lf 4228341791) (lf 1008900885000749084) (lf 4228341791) (lf 4228341791)) (node (lf 6913040483) (lf 1112496870032703508) (lf 6913040483) (lf 6913040483)) (node (lf 3359031) (lf 7674737328758622568468) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597573) (lf 3359063) (lf 7231970438291049119770) (lf 1597573)) (node (lf 1368103) (lf 107214866546746) (lf 1368103) (lf 1368103)) (node (lf 4362543153) (lf 1008892084880998428) (lf 4362543153) (lf 4362543153)) (node (lf 13134604253569890156580) (lf 1062947928685772826) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 756683911430455428) (lf 116561319952468) (lf 7305793462074738245692) (lf 756683911430455428)) (node (lf 4228243471) (lf 1026938372113596502) (lf 4228243471) (lf 4228243471)) (node (lf 1925339) (lf 837768498280611892) (lf 1925339) (lf 1925339)) (node (lf 9298240007368015970476) (lf 1112503470458011718) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1237015) (lf 1035935127148740636) (lf 1237015) (lf 1237015)) (node (lf 134702591025301) (lf 810733704497758236) (lf 134702591025301) (lf 134702591025301)) (node (lf 14295916693) (lf 8265006138411358617658) (lf 14295916693) (lf 14295916693)) (node (lf 16980549845) (lf 7231916385199915925512) (lf 16980549845) (lf 16980549845))) (node (node (lf 6375596059) (lf 107214464712756) (lf 6375596059) (lf 6375596059)) (node (lf 1548349) (lf 1144037460319125600) (lf 1548349) (lf 1548349)) (node (lf 1135030266031145164) (lf 891811141637423112) (lf 1135030266031145164) (lf 1135030266031145164)) (node (lf 70927023841393) (lf 8707709957593427836942) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 172037) (lf 3457383) (lf 8707863086577828479002) (lf 172037)) (node (lf 26940786663433) (lf 963875882702389312) (lf 26940786663433) (lf 26940786663433)) (node (lf 1614019) (lf 864785697058848798) (lf 1614019) (lf 1614019)) (node (lf 9003074083391570215076) (lf 846775148047990832) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7600770206283894702214) (lf 139651064135806) (lf 8191246189211708604484) (lf 7600770206283894702214)) (node (lf 61575939866664) (lf 1080987068958376032) (lf 61575939866664) (lf 61575939866664)) (node (lf 647239) (lf 1080969475228827712) (lf 647239) (lf 647239)) (node (lf 8657969233) (lf 1112518864292118608) (lf 8657969233) (lf 8657969233))) (node (node (lf 1677910025) (lf 878300893987373086) (lf 1677910025) (lf 1677910025)) (node (lf 2023609) (lf 954849992085504030) (lf 2023609) (lf 2023609)) (node (lf 14967038163) (lf 9150666030031676768320) (lf 14967038163) (lf 14967038163)) (node (lf 1693423836756623476) (lf 882780302345797640) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 999903581552427150) (lf 136350985707640) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 106115557187741) (lf 8855148807692109463576) (lf 106115557187741) (lf 106115557187741)) (node (lf 4649011904371877330974) (lf 738668407637180430) (lf 4649011904371877330974) (lf 4649011904371877330974)) (node (lf 70926621089857) (lf 1062927585975828494) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 2617319431) (lf 3375485) (lf 882795695508586532) (lf 2617319431)) (node (lf 101716168319113) (lf 116561319460936) (lf 101716168319113) (lf 101716168319113)) (node (lf 56630687899719) (lf 8855301933377975222302) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175112361) (lf 96765614153776) (lf 16175112361) (lf 16175112361))) (node (node (lf 1812111379) (lf 1026927927625547800) (lf 999913475076243536) (lf 1812111379)) (node (lf 132504104607917) (lf 1144039662764933220) (lf 132504104607917) (lf 132504104607917)) (node (lf 61579094270024) (lf 1117010366875762774) (lf 61579094270024) (lf 61579094270024)) (node (lf 2023669) (lf 7231763262812585050120) (lf 2023669) (lf 2023669))) (node (node (lf 50031738740763) (lf 1144021518340046878) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362543145) (lf 123156846215264) (lf 4362543145) (lf 4362543145)) (node (lf 16711950489) (lf 9372062999808240975958) (lf 16711950489) (lf 16711950489)) (node (lf 16980598971) (lf 7305577264003856629774) (lf 16980598971) (lf 16980598971))) (node (node (lf 52780853346328) (lf 1035923581135798318) (lf 52780853346328) (lf 52780853346328)) (node (lf 139100905906333) (lf 7895918118056491204636) (lf 139100905906333) (lf 139100905906333)) (node (lf 9371950412022486253726) (lf 1062927584633184270) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3375401) (lf 792714906867990548) (lf 3375401) (lf 3375401)))) (node (node (node (lf 22541666164743) (lf 92368641548328) (lf 846773495559323696) (lf 22541666164743)) (node (lf 129754184655012) (lf 1008922874092453972) (lf 129754184655012) (lf 129754184655012)) (node (lf 1477224663142154308) (lf 1144008874627416104) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 8322416749) (lf 103362683920444) (lf 8322416749) (lf 8322416749))) (node (node (lf 1918587497650908708868) (lf 810733704162213916) (lf 1918587497650908708868) (lf 1918587497650908708868)) (node (lf 417811) (lf 1135043458626453624) (lf 417811) (lf 417811)) (node (lf 14430150867) (lf 8855301942174068244526) (lf 14430150867) (lf 14430150867)) (node (lf 2007157) (lf 6493947543058389352456) (lf 2007157) (lf 2007157))) (node (node (lf 4093878299) (lf 963877533915988008) (lf 4093878299) (lf 4093878299)) (node (lf 9150449853405299277976) (lf 1080969473349779520) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 2056411) (lf 639585921863368712) (lf 2056411) (lf 2056411)) (node (lf 16980598973) (lf 7305649321597894688782) (lf 16980598973) (lf 16980598973))) (node (node (lf 450381955452911620) (lf 954870335466537012) (lf 450381955452911620) (lf 450381955452911620)) (node (lf 12953575611) (lf 1144008873822109724) (lf 12953575611) (lf 12953575611)) (node (lf 15772459235) (lf 936830094340128788) (lf 15772459235) (lf 15772459235)) (node (lf 3506487) (lf 8191291198819703324692) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 155653) (lf 3522875) (lf 1062930884510711828) (lf 155653)) (node (lf 99517413531813) (lf 1026927929504596020) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819325087) (lf 7822230220953321111580) (lf 12819325087) (lf 12819325087)) (node (lf 1876069) (lf 98416223846420) (lf 1876069) (lf 1876069))) (node (node (lf 324281164007260164) (lf 95667176431662) (lf 882802292578353200) (lf 324281164007260164)) (node (lf 3288719375) (lf 1035944475614822484) (lf 3288719375) (lf 3288719375)) (node (lf 1695949) (lf 1008898681950765096) (lf 1695949) (lf 1695949)) (node (lf 139104127639781) (lf 936856482619195460) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 99516071190675) (lf 878307490923020316) (lf 99516071190675) (lf 99516071190675)) (node (lf 1482805) (lf 702645114417414168) (lf 1482805) (lf 1482805)) (node (lf 46734814781461) (lf 9372026949020989390894) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389566565) (lf 8191047997842755108872) (lf 8389566565) (lf 8389566565))) (node (node (lf 4093878293) (lf 1080956278874701864) (lf 4093878293) (lf 4093878293)) (node (lf 67624059232283) (lf 123154966773832) (lf 67624059232283) (lf 67624059232283)) (node (lf 14698569883) (lf 693629117391912968) (lf 14698569883) (lf 14698569883)) (node (lf 1139548161054703804) (lf 6936768483318561112078) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1204363) (lf 3539287) (lf 846761400931418138) (lf 1204363)) (node (lf 11745435815) (lf 1080966174479351866) (lf 11745435815) (lf 11745435815)) (node (lf 106115557171377) (lf 9371909845535072895004) (lf 106115557171377) (lf 106115557171377)) (node (lf 130307497681093) (lf 846775147242684452) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 1269899) (lf 125353990381668) (lf 7674737350748855124028) (lf 1269899)) (node (lf 96768768655502) (lf 1117010364661170262) (lf 96768768655502) (lf 96768768655502)) (node (lf 1712333) (lf 1135006073687605300) (lf 1712333) (lf 1712333)) (node (lf 8523751471) (lf 1062958370958917683) (lf 8523751471) (lf 8523751471))) (node (node (lf 5838725143) (lf 1134992877333479452) (lf 5838725143) (lf 5838725143)) (node (lf 6936804533563976614036) (lf 1026906486611935260) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295802005) (lf 1144019866924679232) (lf 14295802005) (lf 14295802005)) (node (lf 9298276040562678857908) (lf 792708309798223880) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 52228882915343) (lf 13087637576) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723570860085) (lf 6198808653873847435288) (lf 68723570860085) (lf 68723570860085)) (node (lf 1135030265628426396) (lf 936823497270362120) (lf 1135030265628426396) (lf 1135030265628426396)) (node (lf 70927023808577) (lf 8707745986390446866446) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 4630814725) (lf 3424627) (lf 7674638258362913259556) (lf 4630814725)) (node (lf 10920688686960707141640) (lf 1026927930309902400) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 55531042054213) (lf 1026915283644481566) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007367) (lf 891809487940640816) (lf 15504007367) (lf 15504007367))) (node (node (lf 114908697059465) (lf 107213927677976) (lf 936856483223175236) (lf 114908697059465)) (node (lf 132503030849709) (lf 1144037459983581280) (lf 132503030849709) (lf 132503030849709)) (node (lf 14027448519) (lf 117659287601224) (lf 14027448519) (lf 14027448519)) (node (lf 62129722499121) (lf 1062971569863491678) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10330428896601853558792) (lf 963857191004717086) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564823) (lf 1144001176435408926) (lf 1564823) (lf 1564823)) (node (lf 122609976631495) (lf 9372081002112122585152) (lf 122609976631495) (lf 122609976631495)) (node (lf 2039993) (lf 8191291192222633558024) (lf 2039993) (lf 2039993))) (node (node (lf 4362330137) (lf 139651064365182) (lf 4362330137) (lf 4362330137)) (node (lf 103916399599773) (lf 8264925054926368129048) (lf 103916399599773) (lf 103916399599773)) (node (lf 123710025162911) (lf 882803942785318926) (lf 123710025162911) (lf 123710025162911)) (node (lf 3416479) (lf 8191048004439824875540) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4764917767) (lf 3506557) (lf 8191291207615796346916) (lf 4764917767)) (node (lf 12416524425) (lf 126456924258376) (lf 12416524425) (lf 12416524425)) (node (lf 3763523140191886262278) (lf 9298194927933650157598) (lf 3763523140191886262278) (lf 3763523140191886262278)) (node (lf 131956832239784) (lf 891816092325429308) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 14161191059) (lf 1134990678310223896) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607889) (lf 1135033559263707238) (lf 132504104607889) (lf 132504104607889)) (node (lf 1080987069898670284) (lf 1117018063457157220) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 2056439) (lf 639585922467348488) (lf 2056439) (lf 2056439))) (node (node (lf 405355854179819538) (lf 810740301231980584) (lf 405355854179819538) (lf 405355854179819538)) (node (lf 8120639513) (lf 139649520631934) (lf 8120639513) (lf 8120639513)) (node (lf 136354475983000) (lf 9372081019704308629600) (lf 136354475983000) (lf 136354475983000)) (node (lf 9372081034554964132026) (lf 6051225688587089690638) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 811043) (lf 1116999921649516590) (lf 811043) (lf 811043)) (node (lf 9298010295745849426076) (lf 783720903631814684) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8657838161) (lf 78073916481550) (lf 8657838161) (lf 8657838161)) (node (lf 3522857) (lf 8707709960891962720276) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 286739) (lf 3490121) (lf 6936768489915630878746) (lf 286739)) (node (lf 125906229436549) (lf 1116991672963498036) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114325151) (lf 7822284264148849655836) (lf 17114325151) (lf 17114325151)) (node (lf 64328745918533) (lf 882803943590625306) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 92919001325703) (lf 107214464483380) (lf 891809491833110576) (lf 92919001325703)) (node (lf 3288719375) (lf 1117009268907638868) (lf 3288719375) (lf 3288719375)) (node (lf 1679499) (lf 9371954888128416448552) (lf 1679499) (lf 1679499)) (node (lf 132507057823917) (lf 1062957276212330564) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 117110136348821) (lf 954870333855924252) (lf 117110136348821) (lf 117110136348821)) (node (lf 93091568025198314593337380) (lf 864774701003046936) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1531287650685304852) (lf 8265006135112823734324) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 7852564533) (lf 7231862342004387381256) (lf 7852564533) (lf 7852564533))) (node (node (lf 10537361557) (lf 1134999474403246120) (lf 10537361557) (lf 10537361557)) (node (lf 138001528627387) (lf 139647641436232) (lf 138001528627387) (lf 138001528627387)) (node (lf 16980386005) (lf 806241099449761800) (lf 16980386005) (lf 16980386005)) (node (lf 70927023595583) (lf 8191147080333092323342) (lf 70927023595583) (lf 70927023595583)))) (node (node (node (lf 1597587) (lf 3375461) (lf 7674737332057157451802) (lf 1597587)) (node (lf 15503515811) (lf 1135014320964337722) (lf 15503515811) (lf 15503515811)) (node (lf 106115624304816) (lf 9371954881531346681884) (lf 106115624304816) (lf 106115624304816)) (node (lf 15906676901) (lf 936838887815667748) (lf 15906676901) (lf 15906676901))) (node (node (lf 42884040736783) (lf 131951060148336) (lf 8191291220809935880252) (lf 42884040736783)) (node (lf 1450033) (lf 1144031962425442390) (lf 1450033) (lf 1450033)) (node (lf 1941709) (lf 963872586382098490) (lf 1941709) (lf 1941709)) (node (lf 61579496898606) (lf 108863664685126) (lf 61579496898606) (lf 61579496898606))) (node (node (lf 14429659287) (lf 756691608145297438) (lf 14429659287) (lf 14429659287)) (node (lf 9002857884217955877012) (lf 756691608480841758) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16443416725) (lf 8412724209487914467392) (lf 16443416725) (lf 16443416725)) (node (lf 974951) (lf 8191201120230085984264) (lf 974951) (lf 974951))) (node (node (lf 122608365592731) (lf 123156846174304) (lf 122608365592731) (lf 122608365592731)) (node (lf 68723570810909) (lf 6862891440528599253016) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825498701911) (lf 1112518859460280328) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926889590897) (lf 8707754993589701623822) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 11074183301) (lf 3375481) (lf 7674692301558441803812) (lf 11074183301)) (node (lf 92919941079177) (lf 1080971125838446656) (lf 92919941079177) (lf 92919941079177)) (node (lf 1026937276964839618) (lf 1144008873956327454) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16175128805) (lf 936847140595564592) (lf 16175128805) (lf 16175128805))) (node (node (lf 114358941237384) (lf 864774700667502616) (lf 8191291226307494019142) (lf 114358941237384)) (node (lf 106114751783057) (lf 1080989264223535204) (lf 106114751783057) (lf 106114751783057)) (node (lf 13893165199) (lf 138550008840264) (lf 13893165199) (lf 13893165199)) (node (lf 132507057660081) (lf 135804585246814) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 101715094446217) (lf 1080950781316562974) (lf 101715094446217) (lf 101715094446217)) (node (lf 2023575) (lf 95669055520814) (lf 2023575) (lf 2023575)) (node (lf 14430150809) (lf 1144037459110920264) (lf 14430150809) (lf 14430150809)) (node (lf 8389615675) (lf 999873892657643528) (lf 8389615675) (lf 8389615675))) (node (node (lf 6509797401) (lf 864786795295408174) (lf 6509797401) (lf 6509797401)) (node (lf 139101174472885) (lf 1143997876692123672) (lf 139101174472885) (lf 139101174472885)) (node (lf 140202699579551) (lf 936826793187762190) (lf 140202699579551) (lf 140202699579551)) (node (lf 3383707) (lf 8191093040436098662420) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355786375) (lf 83572548526104) (lf 999889285820432420) (lf 13355786375)) (node (lf 475170) (lf 136352529055816) (lf 475170) (lf 475170)) (node (lf 1035941177349128326) (lf 837764099965665320) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906726115) (lf 1112503469786923068) (lf 15906726115) (lf 15906726115))) (node (node (lf 1220629) (lf 711654512359882780) (lf 1220629) (lf 1220629)) (node (lf 8855301943827497320592) (lf 1117024658312331376) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1080987069898670224) (lf 1135039059036438640) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2056419) (lf 6936642379230459625480) (lf 2056419) (lf 2056419))) (node (node (lf 8043492070650799079562) (lf 864783496760524840) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711622837) (lf 864790094165835828) (lf 16711622837) (lf 16711622837)) (node (lf 8255168603) (lf 9372063014101892137072) (lf 8255168603) (lf 8255168603)) (node (lf 70926889558077) (lf 7674539167076483022862) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1351717) (lf 1144021519413788718) (lf 1351717) (lf 1351717)) (node (lf 4362592287) (lf 94568469561372) (lf 4362592287) (lf 4362592287)) (node (lf 15101321425) (lf 806241100255068180) (lf 15101321425) (lf 15101321425)) (node (lf 3473717) (lf 8191237155624174780436) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1138821) (lf 3473749) (lf 8191147086930162090010) (lf 1138821)) (node (lf 8412526037914533249156) (lf 1144013270727770164) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362575921) (lf 9150449837458353291292) (lf 4362575921) (lf 4362575921)) (node (lf 13134604257418382426180) (lf 1112503467505221658) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 92919001391241) (lf 9664815176) (lf 8707863098672456384560) (lf 92919001391241)) (node (lf 516143) (lf 1144030866671910996) (lf 516143) (lf 516143)) (node (lf 1695883) (lf 1080959579624177710) (lf 1695883) (lf 1695883)) (node (lf 9298240007368016167116) (lf 135802840416324) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7822230218758660702340) (lf 1008913529384468508) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103916265447573) (lf 756690508969213980) (lf 103916265447573) (lf 103916265447573)) (node (lf 1745107) (lf 1144013269854912564) (lf 1745107) (lf 1745107)) (node (lf 16712114389) (lf 8707601867903835865096) (lf 16712114389) (lf 16712114389))) (node (node (lf 1302559) (lf 95669055479854) (lf 1302559) (lf 1302559)) (node (lf 9224227824150620029082) (lf 1035951069262037088) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14295867549) (lf 882803942382665736) (lf 14295867549) (lf 14295867549)) (node (lf 1148555360443547838) (lf 7305757407988951777294) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1409359877) (lf 3539301) (lf 8191291202118238208026) (lf 1409359877)) (node (lf 8486285992611741450374) (lf 107215269199936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 565315) (lf 9298275991627431346204) (lf 565315) (lf 565315)) (node (lf 134706081079493) (lf 999897534573559844) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 113810124972175) (lf 138548129915004) (lf 999902479959965756) (lf 113810124972175)) (node (lf 62126769446953) (lf 1035951068926492768) (lf 62126769446953) (lf 62126769446953)) (node (lf 663631) (lf 1135009372222488634) (lf 663631) (lf 663631)) (node (lf 8657969261) (lf 1062963868517138483) (lf 8657969261) (lf 8657969261))) (node (node (lf 14429642887) (lf 783713205909569566) (lf 14429642887) (lf 14429642887)) (node (lf 1564857) (lf 837756401773658142) (lf 1564857) (lf 1564857)) (node (lf 12618104422856248672278) (lf 9371954901322555981888) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023655) (lf 7674728314962298044424) (lf 2023655) (lf 2023655))) (node (node (lf 999886538786652302) (lf 126456924831846) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 558481542260097052) (lf 9150287705672744402968) (lf 558481542260097052) (lf 558481542260097052)) (node (lf 52232909938719) (lf 135798813884424) (lf 52232909938719) (lf 52232909938719)) (node (lf 70926889525313) (lf 936826796409225230) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1105927) (lf 3473785) (lf 7674728330355460833316) (lf 1105927)) (node (lf 101716705222821) (lf 1135014321366990912) (lf 101716705222821) (lf 101716705222821)) (node (lf 8412670172895966150788) (lf 9371729702649489375262) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175128745) (lf 1062947930162167856) (lf 16175128745) (lf 16175128745))) (node (node (lf 114361021636744) (lf 954870333587488792) (lf 999907977518104646) (lf 114361021636744)) (node (lf 97318390276241) (lf 1135032459752079460) (lf 97318390276241) (lf 97318390276241)) (node (lf 52781994590280) (lf 1135023665873649748) (lf 52781994590280) (lf 52781994590280)) (node (lf 958547) (lf 6051171642093026263048) (lf 958547) (lf 958547))) (node (node (lf 828746454143238280) (lf 1134993976845107230) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3825639465) (lf 11543904328) (lf 3825639465) (lf 3825639465)) (node (lf 16711950549) (lf 9372062998708729348180) (lf 16711950549) (lf 16711950549)) (node (lf 17114833147) (lf 6493920524759159963662) (lf 17114833147) (lf 17114833147))) (node (node (lf 52778571628568) (lf 963877534318641198) (lf 52778571628568) (lf 52778571628568)) (node (lf 103915996946589) (lf 9150666008041444212760) (lf 103915996946589) (lf 103915996946589)) (node (lf 9371954918371161194654) (lf 999897533097164814) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3375385) (lf 7305703368091958116372) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355901063) (lf 107212853870620) (lf 7674692308155511570480) (lf 13355901063)) (node (lf 130304812884133) (lf 139651063988296) (lf 130304812884133) (lf 130304812884133)) (node (lf 40136939708425) (lf 1080958479844114472) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930661) (lf 1112518862949941308) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 46731190542357) (lf 94568470110236) (lf 46731190542357) (lf 46731190542357)) (node (lf 434227) (lf 1144046256076603504) (lf 434227) (lf 434227)) (node (lf 5704933395) (lf 1144052855360962684) (lf 5704933395) (lf 5704933395)) (node (lf 1859763) (lf 8707529810309797806088) (lf 1859763) (lf 1859763))) (node (node (lf 1286173) (lf 954855489308098600) (lf 1286173) (lf 1286173)) (node (lf 12416524441) (lf 1008908580776837178) (lf 12416524441) (lf 12416524441)) (node (lf 12765696389844703002650) (lf 114361222750288) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 14020088513050675347516) (lf 6493992582353198022670) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 55528894308389) (lf 98965375221812) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523341883) (lf 1080958479038808092) (lf 8523341883) (lf 8523341883)) (node (lf 6778806307) (lf 891811142442729492) (lf 6778806307) (lf 6778806307)) (node (lf 3408183) (lf 8191246162823429537812) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138823) (lf 3408215) (lf 7305757414586021543962) (lf 1138823)) (node (lf 3154452519) (lf 954870335869190202) (lf 3154452519) (lf 3154452519)) (node (lf 8657575993) (lf 1144000075715379228) (lf 8657575993) (lf 8657575993)) (node (lf 13134604257418382180388) (lf 98416626499610) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 756688309476966532) (lf 117657408987222) (lf 7674728343549600366652) (lf 756688309476966532)) (node (lf 97318524477583) (lf 1026938375871692886) (lf 97318524477583) (lf 97318524477583)) (node (lf 1794187) (lf 864790096044884020) (lf 1794187) (lf 1794187)) (node (lf 9298226494919463764140) (lf 999907975236206643) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 2080579607) (lf 1080949681804935196) (lf 2080579607) (lf 2080579607)) (node (lf 103915996881045) (lf 864776900026302492) (lf 103915996881045) (lf 103915996881045)) (node (lf 1745093) (lf 8855301948771138011194) (lf 1745093) (lf 1745093)) (node (lf 16980549813) (lf 7305703361494888349704) (lf 16980549813) (lf 16980549813))) (node (node (lf 2080563215) (lf 107214867365946) (lf 2080563215) (lf 2080563215)) (node (lf 35738222026805) (lf 1117024658647875696) (lf 35738222026805) (lf 35738222026805)) (node (lf 1008926177527169180) (lf 891787500996575240) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 70927023841377) (lf 846754803861651470) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 303109) (lf 3539303) (lf 999883788262293530) (lf 303109)) (node (lf 26940786647049) (lf 963877535526600768) (lf 26940786647049) (lf 26940786647049)) (node (lf 1630403) (lf 94568603779102) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 882802288551682096) (lf 1892455) (lf 1892455))) (node (node (lf 7600842263877932630150) (lf 878287699444989976) (lf 8707755023276515573828) (lf 7600842263877932630150)) (node (lf 61576946524206) (lf 1117015862219309152) (lf 61576946524206) (lf 61576946524206)) (node (lf 5302181903) (lf 1116998272247857216) (lf 5302181903) (lf 5302181903)) (node (lf 8657969201) (lf 114357799878707) (lf 8657969201) (lf 8657969201))) (node (node (lf 1677893641) (lf 864777999202385950) (lf 1677893641) (lf 1677893641)) (node (lf 1564851) (lf 1008893187614048286) (lf 1564851) (lf 1564851)) (node (lf 14430134471) (lf 9298239982621621616704) (lf 14430134471) (lf 14430134471)) (node (lf 13872528070710259515448) (lf 7674737322161552801800) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 8191210140077751713934) (lf 136352529481848) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139101174472891) (lf 837764098891923480) (lf 139101174472891) (lf 139101174472891)) (node (lf 4649011904371608895518) (lf 806234502782550030) (lf 4649011904371608895518) (lf 4649011904371608895518)) (node (lf 70926620958785) (lf 6936669407425293664276) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 4764803079) (lf 3391869) (lf 7674737337554715590692) (lf 4764803079)) (node (lf 12416524453) (lf 117660831105096) (lf 12416524453) (lf 12416524453)) (node (lf 56629748359175) (lf 1144001175227007006) (lf 56629748359175) (lf 56629748359175)) (node (lf 16711983273) (lf 135801498239024) (lf 16711983273) (lf 16711983273))) (node (node (lf 5570207763) (lf 1080947482781679640) (lf 1062963869859545168) (lf 5570207763)) (node (lf 132503030833297) (lf 1080990363735162982) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178595473) (lf 1144031964640034902) (lf 132505178595473) (lf 132505178595473)) (node (lf 2056437) (lf 7305550239107557474312) (lf 2056437) (lf 2056437))) (node (node (lf 50031738707987) (lf 94569275416616) (lf 50031738707987) (lf 50031738707987)) (node (lf 4362543129) (lf 125355869470820) (lf 4362543129) (lf 4362543129)) (node (lf 136354475983060) (lf 9150666047623862812768) (lf 136354475983060) (lf 136354475983060)) (node (lf 17114816747) (lf 7674512145478718750734) (lf 17114816747) (lf 17114816747))) (node (node (lf 52780853329944) (lf 1035935128356700206) (lf 52780853329944) (lf 52780853329944)) (node (lf 7084401006900703232156) (lf 8264852999531353325596) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1843297) (lf 1062947927880466446) (lf 1843297) (lf 1843297)) (node (lf 3408169) (lf 7231970434992514236436) (lf 3408169) (lf 3408169)))) (node (node (node (lf 40134925950983) (lf 107213659177000) (lf 7305793455477668479024) (lf 40134925950983)) (node (lf 129754989985965) (lf 1008922877850550356) (lf 129754989985965) (lf 129754989985965)) (node (lf 1477224663142154248) (lf 7084333443002902364200) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 8322392164) (lf 135802303545404) (lf 8322392164) (lf 8322392164))) (node (node (lf 3099179118368320012292) (lf 878300893853155356) (lf 3099179118368320012292) (lf 3099179118368320012292)) (node (lf 1482931) (lf 1144050654123114616) (lf 1482931) (lf 1482931)) (node (lf 14295916691) (lf 1008901980485648430) (lf 14295916691) (lf 14295916691)) (node (lf 8389599349) (lf 6936669400828223897608) (lf 8389599349) (lf 8389599349))) (node (node (lf 1946378261) (lf 1008898684836642856) (lf 1946378261) (lf 1946378261)) (node (lf 1531963) (lf 1116998270368809024) (lf 1531963) (lf 1531963)) (node (lf 1794203) (lf 1112467182413004808) (lf 1794203) (lf 1794203)) (node (lf 16980549869) (lf 7674584203072756809742) (lf 16980549869) (lf 16980549869))) (node (node (lf 450388552522678276) (lf 963869285632622644) (lf 450388552522678276) (lf 450388552522678276)) (node (lf 12953575599) (lf 783712101901647900) (lf 12953575599) (lf 12953575599)) (node (lf 15772475619) (lf 1112503467102568468) (lf 15772475619) (lf 15772475619)) (node (lf 3522871) (lf 8707800032884510294036) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 286725) (lf 3522881) (lf 7231862351899992031258) (lf 286725)) (node (lf 125905692598437) (lf 1035926879670681652) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325179) (lf 8412526031313100505116) (lf 17114325179) (lf 17114325179)) (node (lf 59930162520133) (lf 806234503587856410) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 324281165013917702) (lf 95667175841838) (lf 7674737344151785357360) (lf 324281165013917702)) (node (lf 401455) (lf 1080980468130512980) (lf 401455) (lf 401455)) (node (lf 1679555) (lf 1144006672785145896) (lf 1679555) (lf 1679555)) (node (lf 130307900350637) (lf 1112503470323793988) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 99516339658901) (lf 85771235688476) (lf 99516339658901) (lf 99516339658901)) (node (lf 33538930286613) (lf 756688309945958424) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327135043605) (lf 9372062977818008420398) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389566549) (lf 8707556831907562078216) (lf 8389566549) (lf 8389566549))) (node (node (lf 499741) (lf 1080971124227833896) (lf 499741) (lf 499741)) (node (lf 4228341787) (lf 125353990062152) (lf 4228341787) (lf 4228341787)) (node (lf 16846119067) (lf 1112473779482869768) (lf 16846119067) (lf 16846119067)) (node (lf 2089087) (lf 7231916388498450808846) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335435) (lf 3490139) (lf 7674728324857902694426) (lf 1335435)) (node (lf 11342766215) (lf 1080971125435793466) (lf 11342766215) (lf 11342766215)) (node (lf 869299194305118384) (lf 8855446047466539712540) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 130307497681061) (lf 882803944261713956) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1171471) (lf 125357412974692) (lf 8191246184813662093372) (lf 1171471)) (node (lf 104465417232526) (lf 1117010368419266646) (lf 104465417232526) (lf 104465417232526)) (node (lf 15906513101) (lf 1144013272942362676) (lf 15906513101) (lf 15906513101)) (node (lf 8523669551) (lf 1062958375723958342) (lf 8523669551) (lf 8523669551))) (node (node (lf 3172975101862547177478) (lf 1135014318951071772) (lf 3172975101862547177478) (lf 3172975101862547177478)) (node (lf 9002857885867424759972) (lf 1080949682140479516) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16443416725) (lf 8265096213702441074752) (lf 16443416725) (lf 16443416725)) (node (lf 2023543) (lf 7231970428395444469768) (lf 2023543) (lf 2023543))) (node (node (lf 87421577519247) (lf 116559776407636) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570860061) (lf 774704908015468568) (lf 68723570860061) (lf 68723570860061)) (node (lf 1826911) (lf 1112503466297262088) (lf 1826911) (lf 1826911)) (node (lf 70927023743073) (lf 882783600880680974) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 10000343173) (lf 3473779) (lf 792723702961012772) (lf 10000343173)) (node (lf 10920724715757726105608) (lf 1035933476740448320) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 378341955748773892) (lf 1080958479173025822) (lf 378341955748773892) (lf 378341955748773892)) (node (lf 15504007335) (lf 891811144321777712) (lf 15504007335) (lf 15504007335))) (node (node (lf 114910844559503) (lf 878297595049787416) (lf 8707863109667572662340) (lf 114910844559503)) (node (lf 106114751783081) (lf 1144037463741677664) (lf 106114751783081) (lf 106114751783081)) (node (lf 14966989007) (lf 123156845822024) (lf 14966989007) (lf 14966989007)) (node (lf 70926083956785) (lf 122054381387827) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 84122774184073) (lf 1008893187278503966) (lf 84122774184073) (lf 84122774184073)) (node (lf 2023615) (lf 94569275457576) (lf 2023615) (lf 2023615)) (node (lf 9076798001593970114710) (lf 1144030862041055304) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056315) (lf 8707800026287440527368) (lf 2056315) (lf 2056315))) (node (node (lf 6509813785) (lf 810743599766863918) (lf 6509813785) (lf 6509813785)) (node (lf 139100906021037) (lf 9371729699350954491928) (lf 139100906021037) (lf 139100906021037)) (node (lf 140202833862815) (lf 1112496869630050318) (lf 140202833862815) (lf 140202833862815)) (node (lf 3482023) (lf 693635715065659412) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9597689991) (lf 3539325) (lf 8707800041680603316260) (lf 9597689991)) (node (lf 6789194545579406164104) (lf 131950724382792) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 127008023044231) (lf 9298239963929923944478) (lf 127008023044231) (lf 127008023044231)) (node (lf 136354878750888) (lf 936852081955274803) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 10403111059) (lf 1135014318682636312) (lf 10403111059) (lf 10403111059)) (node (lf 7084346957107568115856) (lf 1135033563021803622) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1008921229322190992) (lf 1117019162968784998) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023651) (lf 5682263782215928414216) (lf 2023651) (lf 2023651))) (node (node (lf 102815008792731) (lf 878300894658461736) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526453) (lf 864786795630952494) (lf 12953526453) (lf 12953526453)) (node (lf 136354475966616) (lf 9372063007504822370404) (lf 136354475966616) (lf 136354475966616)) (node (lf 2072701) (lf 6493947546356924235790) (lf 2072701) (lf 2072701))) (node (node (lf 11208532131) (lf 1135002772938129454) (lf 11208532131) (lf 11208532131)) (node (lf 9298023808193998979228) (lf 810742501396086812) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1585337444088922192) (lf 135799216537614) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 3375413) (lf 846758102396534804) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548883) (lf 3375445) (lf 7231916395095520575514) (lf 548883)) (node (lf 6641602578041397330052) (lf 1116999922052169780) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1581121) (lf 8265006121918684200988) (lf 1581121) (lf 1581121)) (node (lf 64328745918501) (lf 891811142845382682) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 84122371432581) (lf 107214867136570) (lf 8191291214212866113584) (lf 84122371432581)) (node (lf 3154436111) (lf 1135023663659057236) (lf 3154436111) (lf 3154436111)) (node (lf 1695939) (lf 9372062974519473537064) (lf 1695939) (lf 1695939)) (node (lf 139104396091565) (lf 107760730013747) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 6641530511650192507012) (lf 963856091493089308) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93091568025198314593337364) (lf 1080947483117223960) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308434414017740820) (lf 8855301945472603127860) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7852433461) (lf 7305649318299359805448) (lf 7852433461) (lf 7852433461))) (node (node (lf 12684861595) (lf 1135014319756378152) (lf 12684861595) (lf 12684861595)) (node (lf 138001394393243) (lf 1008922874427998292) (lf 138001394393243) (lf 138001394393243)) (node (lf 15101239453) (lf 792708309194244104) (lf 15101239453) (lf 15101239453)) (node (lf 115457138711704186634616894) (lf 8707655914397899292686) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1597603) (lf 3391845) (lf 8191246166121964421146) (lf 1597603)) (node (lf 11745419399) (lf 1144016569262653498) (lf 11745419399) (lf 11745419399)) (node (lf 106115624272048) (lf 9150666010240467468316) (lf 106115624272048) (lf 106115624272048)) (node (lf 16443547845) (lf 936847139790258212) (lf 16443547845) (lf 16443547845))) (node (node (lf 351306061715726342) (lf 131954482741360) (lf 8707800054874742849596) (lf 351306061715726342)) (node (lf 35737416622121) (lf 1144031966183538774) (lf 35737416622121) (lf 35737416622121)) (node (lf 1695823) (lf 1008908582655885370) (lf 1695823) (lf 1695823)) (node (lf 69276749381678) (lf 135802974634054) (lf 69276749381678) (lf 69276749381678))) (node (node (lf 10671546515) (lf 878294296917508126) (lf 10671546515) (lf 10671546515)) (node (lf 466983) (lf 94568604368926) (lf 466983) (lf 466983)) (node (lf 1761367) (lf 8855446067257749012544) (lf 1761367) (lf 1761367)) (node (lf 974935) (lf 8707709954294892953608) (lf 974935) (lf 974935))) (node (node (lf 122606218043535) (lf 123158389948512) (lf 122606218043535) (lf 122606218043535)) (node (lf 288263915149099036) (lf 7084252369413516525592) (lf 288263915149099036) (lf 288263915149099036)) (node (lf 53332690001951) (lf 74775381041160) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889590881) (lf 891790800135438350) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 13221666949) (lf 3408249) (lf 8191201135623248773156) (lf 13221666949)) (node (lf 11342766245) (lf 1116998270033264704) (lf 11342766245) (lf 11342766245)) (node (lf 954875284410613892) (lf 8486285987109820284958) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16711999717) (lf 936845487502917680) (lf 16711999717) (lf 16711999717))) (node (node (lf 936845489248256136) (lf 878307490654584856) (lf 8707800060372300988486) (lf 936845489248256136)) (node (lf 132504104607919) (lf 1080989267981631588) (lf 132504104607919) (lf 132504104607919)) (node (lf 14966972559) (lf 139649520484424) (lf 14966972559) (lf 14966972559)) (node (lf 16174948529) (lf 129754385612908) (lf 16174948529) (lf 16174948529))) (node (node (lf 10268876937) (lf 1080971123556745246) (lf 10268876937) (lf 10268876937)) (node (lf 9076653869361316282518) (lf 98967590404148) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16711950551) (lf 1144040757645852744) (lf 16711950551) (lf 16711950551)) (node (lf 8523833435) (lf 1062924287440945160) (lf 8523833435) (lf 8523833435))) (node (node (lf 6510092317) (lf 878307492130979886) (lf 6510092317) (lf 6510092317)) (node (lf 106115557073053) (lf 9150593950447406153752) (lf 106115557073053) (lf 106115557073053)) (node (lf 140202699514015) (lf 936847138313863182) (lf 140202699514015) (lf 140202699514015)) (node (lf 3391763) (lf 8707601874500905631764) (lf 3391763) (lf 3391763)))) (node (node (node (lf 10134610055) (lf 107212585435160) (lf 1062939680603734052) (lf 10134610055)) (node (lf 103915728511141) (lf 138547794247752) (lf 103915728511141) (lf 103915728511141)) (node (lf 1035945575395639430) (lf 954857690277511208) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846266603) (lf 999902483382517820) (lf 16846266603) (lf 16846266603))) (node (node (lf 46730922074131) (lf 878288799225069596) (lf 46730922074131) (lf 46730922074131)) (node (lf 8855301943827497287824) (lf 1117024662070427760) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1080987069898653840) (lf 1144046258291196016) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2056403) (lf 7305577260705321746440) (lf 2056403) (lf 2056403))) (node (node (lf 8043618172539944263818) (lf 878307491728326696) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953526441) (lf 98965710766132) (lf 12953526441) (lf 12953526441)) (node (lf 6376087579) (lf 9372081028500401651824) (lf 6376087579) (lf 6376087579)) (node (lf 70926889492541) (lf 8191048001141289992206) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 29139809902627) (lf 878304193998700596) (lf 29139809902627) (lf 29139809902627)) (node (lf 8523358271) (lf 954857689472204828) (lf 8523358271) (lf 8523358271)) (node (lf 1843409) (lf 846775146168942612) (lf 1843409) (lf 1843409)) (node (lf 3506485) (lf 8707745989688981749780) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1204357) (lf 3490133) (lf 8707655920994969059354) (lf 1204357)) (node (lf 8412526040113556504708) (lf 1144021519816441908) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 70922862567473) (lf 9298023790048298139676) (lf 70922862567473) (lf 70922862567473)) (node (lf 13134604257418382426148) (lf 999897533902471194) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 6198790635083801870468) (lf 13087408200) (lf 999895882890199088) (lf 6198790635083801870468)) (node (lf 385039) (lf 1008923973604081750) (lf 385039) (lf 385039)) (node (lf 1794243) (lf 1116988376643207214) (lf 1794243) (lf 1794243)) (node (lf 9298240007368016167084) (lf 936857586157355078) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7822230220957683957892) (lf 1026927927893983260) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134702859493557) (lf 94568470151196) (lf 134702859493557) (lf 134702859493557)) (node (lf 14295916741) (lf 9298167918430513791028) (lf 14295916741) (lf 14295916741)) (node (lf 16712114357) (lf 738665114269679624) (lf 16712114357) (lf 16712114357))) (node (node (lf 2080595991) (lf 107214062059566) (lf 2080595991) (lf 2080595991)) (node (lf 1126003273486450842) (lf 1080987065535823968) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16980287645) (lf 1112496869227397128) (lf 16980287645) (lf 16980287645)) (node (lf 140204243140798) (lf 7674692289463813898254) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 2483101701) (lf 3359079) (lf 8707800036183045177370) (lf 2483101701)) (node (lf 1384489) (lf 954868683447631936) (lf 1384489) (lf 1384489)) (node (lf 581699) (lf 774711505487986718) (lf 581699) (lf 581699)) (node (lf 134706081079461) (lf 1062947929356861476) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 113811198828687) (lf 138551552508028) (lf 1062952874743267388) (lf 113811198828687)) (node (lf 35187660800040) (lf 1035951072684589152) (lf 35187660800040) (lf 35187660800040)) (node (lf 5436465167) (lf 1144016571477246010) (lf 5436465167) (lf 5436465167)) (node (lf 7584194641) (lf 1062963873282097232) (lf 7584194641) (lf 7584194641))) (node (node (lf 1253401) (lf 878297595452440606) (lf 1253401) (lf 1253401)) (node (lf 1515687) (lf 864777999537930270) (lf 1515687) (lf 1515687)) (node (lf 12618104419007622332438) (lf 8855464081656258527296) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023639) (lf 8191237149027105013768) (lf 2023639) (lf 2023639))) (node (node (lf 999903581552459926) (lf 131952939196528) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115557187765) (lf 7084261376612771282968) (lf 106115557187765) (lf 106115557187765)) (node (lf 69825364451359) (lf 806225706689396750) (lf 69825364451359) (lf 69825364451359)) (node (lf 70926889394241) (lf 8707863079980758712334) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1006706695) (lf 3506553) (lf 8191237164420267802660) (lf 1006706695)) (node (lf 97318121808009) (lf 1144019867797536832) (lf 97318121808009) (lf 97318121808009)) (node (lf 1630279) (lf 837756396941819934) (lf 1630279) (lf 1630279)) (node (lf 16711999657) (lf 96765613596720) (lf 16711999657) (lf 16711999657))) (node (node (lf 1204243) (lf 1008889888743620632) (lf 1062958372301406278) (lf 1204243)) (node (lf 132503030833321) (lf 1135032463510175844) (lf 132503030833321) (lf 132503030833321)) (node (lf 61578087612488) (lf 1144030865128407124) (lf 61578087612488) (lf 61578087612488)) (node (lf 811091) (lf 6493893499862860808200) (lf 811091) (lf 811091))) (node (node (lf 1269787) (lf 1135014319085289502) (lf 1269787) (lf 1269787)) (node (lf 3825639449) (lf 116559776448596) (lf 3825639449) (lf 3825639449)) (node (lf 15101239449) (lf 8855446079352376918102) (lf 15101239449) (lf 15101239449)) (node (lf 16980599019) (lf 6936642382528994508814) (lf 16980599019) (lf 16980599019))) (node (node (lf 432380750613151768) (lf 1008901983371526190) (lf 432380750613151768) (lf 432380750613151768)) (node (lf 139100905971885) (lf 774706007795548188) (lf 139100905971885) (lf 139100905971885)) (node (lf 9371954918371161129118) (lf 999877190588547086) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3408153) (lf 7674638249566820237332) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13356032135) (lf 86871083409438) (lf 8191201142220318539824) (lf 13356032135)) (node (lf 103365905588388) (lf 963886877818667092) (lf 103365905588388) (lf 103365905588388)) (node (lf 44535120453641) (lf 1116987276863143976) (lf 44535120453641) (lf 44535120453641)) (node (lf 68177238007908) (lf 103362683437107) (lf 68177238007908) (lf 68177238007908))) (node (node (lf 46732801155093) (lf 107213927710748) (lf 46732801155093) (lf 46732801155093)) (node (lf 483379) (lf 1144046259834699888) (lf 483379) (lf 483379)) (node (lf 6107619411) (lf 7084360467899201519662) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 666607520231620616) (lf 1728691) (lf 1728691))) (node (node (lf 1946378261) (lf 954870334661230632) (lf 1946378261) (lf 1946378261)) (node (lf 16711622825) (lf 105562780532800) (lf 16711622825) (lf 16711622825)) (node (lf 1827035) (lf 639585917299965960) (lf 1827035) (lf 1827035)) (node (lf 16980599021) (lf 6936714440123032567822) (lf 16980599021) (lf 16980599021))) (node (node (lf 234209173339127812) (lf 107214463893556) (lf 234209173339127812) (lf 234209173339127812)) (node (lf 4228243487) (lf 1116987276057837596) (lf 4228243487) (lf 4228243487)) (node (lf 459422144217497634) (lf 936830091722645524) (lf 459422144217497634) (lf 459422144217497634)) (node (lf 3424567) (lf 8707754996888236507156) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 7674692296060883664922) (lf 1204359)) (node (lf 6912548903) (lf 1008908580441292858) (lf 6912548903) (lf 6912548903)) (node (lf 8657575985) (lf 8265096193911231774748) (lf 8657575985) (lf 8657575985)) (node (lf 15906676963) (lf 84670986248218) (lf 15906676963) (lf 15906676963))) (node (node (lf 756688309946753158) (lf 117660831580246) (lf 8191237177614407335996) (lf 756688309946753158)) (node (lf 105015240155279) (lf 1035945571368353878) (lf 105015240155279) (lf 105015240155279)) (node (lf 1925259) (lf 98967589814324) (lf 1925259) (lf 1925259)) (node (lf 9298240007367613317292) (lf 999907980940656710) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5838675991) (lf 1080971123422527516) (lf 5838675991) (lf 5838675991)) (node (lf 134702859460773) (lf 85771571232796) (lf 134702859460773) (lf 134702859460773)) (node (lf 2007253) (lf 1144016568389795898) (lf 2007253) (lf 2007253)) (node (lf 16443547861) (lf 7674638242969750470664) (lf 16443547861) (lf 16443547861))) (node (node (lf 6375596055) (lf 105564660129856) (lf 6375596055) (lf 6375596055)) (node (lf 35738222026781) (lf 1144046256412147824) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135030266031145116) (lf 1112497968739041288) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 70927023841345) (lf 7305793436785970806798) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 565253) (lf 3482023) (lf 1062934183045595162) (lf 565253)) (node (lf 31338833158153) (lf 1008911878976176192) (lf 31338833158153) (lf 31338833158153)) (node (lf 1728707) (lf 954857689606422558) (lf 1728707) (lf 1728707)) (node (lf 6913024071) (lf 882803945067020336) (lf 6913024071) (lf 6913024071))) (node (node (lf 7600842271574581174410) (lf 711652313336627224) (lf 891820486949388356) (lf 7600842271574581174410)) (node (lf 61576946524200) (lf 1117015865977405536) (lf 61576946524200) (lf 61576946524200)) (node (lf 778319) (lf 1135012670757371968) (lf 778319) (lf 778319)) (node (lf 7583965233) (lf 114361222824016) (lf 7583965233) (lf 7583965233))) (node (node (lf 3825410069) (lf 878307491057238046) (lf 3825410069) (lf 3825410069)) (node (lf 1466535) (lf 1026907586123563038) (lf 1466535) (lf 1466535)) (node (lf 14967038151) (lf 9372026958916594040896) (lf 14967038151) (lf 14967038151)) (node (lf 1693419988264583224) (lf 8191246156226359771144) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 2080612377) (lf 138550008963196) (lf 2080612377) (lf 2080612377)) (node (lf 103916399665325) (lf 864785696656195608) (lf 103916399665325) (lf 103916399665325)) (node (lf 4649007398023202455582) (lf 738668412200583182) (lf 4649007398023202455582) (lf 4649007398023202455582)) (node (lf 70926084087873) (lf 7231817312605183361044) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1543626759) (lf 3416479) (lf 8191246171619522560036) (lf 1543626759)) (node (lf 11342749833) (lf 123154631229512) (lf 11342749833) (lf 11342749833)) (node (lf 3763523143490488295490) (lf 8855401012569777553438) (lf 3763523143490488295490) (lf 3763523143490488295490)) (node (lf 16712081577) (lf 882808885621522483) (lf 16712081577) (lf 16712081577))) (node (node (lf 5570256915) (lf 1080971123154092056) (lf 1062971566440939614) (lf 5570256915)) (node (lf 106114751733905) (lf 1080990367493259366) (lf 106114751733905) (lf 106114751733905)) (node (lf 132506252353741) (lf 1080987067414872160) (lf 132506252353741) (lf 132506252353741)) (node (lf 2007267) (lf 7674485120582419595272) (lf 2007267) (lf 2007267))) (node (node (lf 261225272941174802) (lf 107213927809064) (lf 261225272941174802) (lf 261225272941174802)) (node (lf 8120705081) (lf 131952939237488) (lf 8120705081) (lf 8120705081)) (node (lf 123159665344664) (lf 9372026976508780085344) (lf 123159665344664) (lf 123159665344664)) (node (lf 17114816731) (lf 8191020979543525720078) (lf 17114816731) (lf 17114816731))) (node (node (lf 1335331) (lf 1080959577409585198) (lf 1335331) (lf 1335331)) (node (lf 9298023808194401697964) (lf 9371657643955939688476) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 70925010329681) (lf 1062927585371848718) (lf 70925010329681) (lf 70925010329681)) (node (lf 3424553) (lf 7305757411287486660628) (lf 3424553) (lf 3424553)))) (node (node (node (lf 40134926082057) (lf 11543904395) (lf 7674728336952530599984) (lf 40134926082057)) (node (lf 129754989961380) (lf 1026937272601968724) (lf 129754989961380) (lf 129754989961380)) (node (lf 1477224663142137864) (lf 8264925063722461151272) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 68177238007908) (lf 891820490371940420) (lf 68177238007908) (lf 68177238007908))) (node (node (lf 3099287206958601510930) (lf 878304192388087836) (lf 3099287206958601510930) (lf 3099287206958601510930)) (node (lf 1532083) (lf 1144050657881211000) (lf 1532083) (lf 1532083)) (node (lf 14430134419) (lf 1080959575597318190) (lf 14430134419) (lf 14430134419)) (node (lf 8121131109) (lf 7231817306008113594376) (lf 8121131109) (lf 8121131109))) (node (node (lf 33537051025429) (lf 1008913530189774888) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228358203) (lf 1135012668878323776) (lf 4228358203) (lf 4228358203)) (node (lf 14967070931) (lf 806225706286743560) (lf 14967070931) (lf 14967070931)) (node (lf 139104664527037) (lf 8191093037137563779086) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 450388552724029444) (lf 1008905281906409524) (lf 450388552724029444) (lf 450388552724029444)) (node (lf 12953575583) (lf 8264925057125391384604) (lf 12953575583) (lf 12953575583)) (node (lf 15504007331) (lf 1062930883168067604) (lf 15504007331) (lf 15504007331)) (node (lf 3359035) (lf 936830094944108564) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155655) (lf 3547567) (lf 7674584209669826576410) (lf 155655)) (node (lf 125906229469349) (lf 1080962875944468532) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819226783) (lf 7822257242551085383708) (lf 12819226783) (lf 12819226783)) (node (lf 59930162520101) (lf 806241100657721370) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 324281165013917700) (lf 107214061830190) (lf 8191246178216592326704) (lf 324281165013917700)) (node (lf 3288719399) (lf 1080980471888609364) (lf 3288719399) (lf 3288719399)) (node (lf 1794253) (lf 8855446054063609479208) (lf 1794253) (lf 1794253)) (node (lf 139104127639725) (lf 999906881429028932) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 99516071190661) (lf 107212853280796) (lf 99516071190661) (lf 99516071190661)) (node (lf 33538661720085) (lf 783709907710230552) (lf 33538661720085) (lf 33538661720085)) (node (lf 1531287650685304900) (lf 8264979113515059462196) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 8389566517) (lf 693629117995892744) (lf 8389566517) (lf 8389566517))) (node (node (lf 4093878293) (lf 1116985075893731368) (lf 4093878293) (lf 4093878293)) (node (lf 8254873627) (lf 131951059927112) (lf 8254873627) (lf 8254873627)) (node (lf 16980386011) (lf 806234502379896840) (lf 16980386011) (lf 16980386011)) (node (lf 8658083935) (lf 7305703364793423233038) (lf 8658083935) (lf 8658083935)))) (node (node (node (lf 1597579) (lf 3490145) (lf 8191237158922709663770) (lf 1597579)) (node (lf 15503532199) (lf 1116994971498381370) (lf 15503532199) (lf 15503532199)) (node (lf 869299194305118384) (lf 9150593952646429409308) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443613413) (lf 1112496871106445348) (lf 16443613413) (lf 16443613413))) (node (node (lf 42882966872070) (lf 126453502009446) (lf 8707755018878469062716) (lf 42882966872070)) (node (lf 855780697969049742) (lf 1135024763170685014) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1679557) (lf 864793394579767354) (lf 1679557) (lf 1679557)) (node (lf 69276749578318) (lf 1062958371697426502) (lf 69276749578318) (lf 69276749578318))) (node (node (lf 10268893331) (lf 1144000076588236828) (lf 10268893331) (lf 10268893331)) (node (lf 9002857885867424759956) (lf 1116978479159509020) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443416773) (lf 8855392024062220468288) (lf 16443416773) (lf 16443416773)) (node (lf 991351) (lf 7305757404690416893960) (lf 991351) (lf 991351))) (node (node (lf 105014032031887) (lf 116561320181844) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738221977629) (lf 6420169582758764707864) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825498701915) (lf 999897532694511624) (lf 69825498701915) (lf 69825498701915)) (node (lf 70927023743041) (lf 7674737325460087685134) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 11074084997) (lf 3506547) (lf 7231970443788607258660) (lf 11074084997)) (node (lf 10920724719606218145800) (lf 1035935129564659776) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 450399549786701828) (lf 1116987276192055326) (lf 450399549786701828) (lf 450399549786701828)) (node (lf 15503777959) (lf 891809491229130800) (lf 15503777959) (lf 15503777959))) (node (node (lf 114910844559497) (lf 810731505138958360) (lf 999906878006476868) (lf 114910844559497)) (node (lf 97318524493969) (lf 1035953267949748324) (lf 97318524493969) (lf 97318524493969)) (node (lf 14027448463) (lf 131952938975304) (lf 14027448463) (lf 14027448463)) (node (lf 16175177937) (lf 122057804218462) (lf 16175177937) (lf 16175177937))) (node (node (lf 10268893333) (lf 1008913529518686238) (lf 10268893333) (lf 10268893333)) (node (lf 1368215) (lf 783718703803252776) (lf 1368215) (lf 1368215)) (node (lf 15101255893) (lf 1144031961552699464) (lf 15101255893) (lf 15101255893)) (node (lf 8523849851) (lf 936823497874341896) (lf 8523849851) (lf 8523849851))) (node (node (lf 6510092319) (lf 878300895061114926) (lf 6510092319) (lf 6510092319)) (node (lf 106115557138605) (lf 8265006119719660945432) (lf 106115557138605) (lf 106115557138605)) (node (lf 140202699612375) (lf 891811142040076302) (lf 140202699612375) (lf 140202699612375)) (node (lf 3514795) (lf 7231862348601457147924) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134560903) (lf 3359103) (lf 936838891037130788) (lf 10134560903)) (node (lf 376866) (lf 131954482479176) (lf 376866) (lf 376866)) (node (lf 1035945575865442498) (lf 9372080983420424912926) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136355549855912) (lf 936852088599216188) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 14161240211) (lf 1143997877564981272) (lf 14161240211) (lf 14161240211)) (node (lf 8855301943827497320616) (lf 1144040758518464614) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1080978823360118928) (lf 1135033561478299750) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2023635) (lf 6051198663690790535176) (lf 2023635) (lf 2023635))) (node (node (lf 120407194820755) (lf 837761898996252712) (lf 120407194820755) (lf 120407194820755)) (node (lf 12416622761) (lf 95667175882798) (lf 12416622761) (lf 12416622761)) (node (lf 1794139) (lf 9372063008604333998182) (lf 1794139) (lf 1794139)) (node (lf 70926889607277) (lf 7231817309306648477710) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 15235063971) (lf 1135014320159031342) (lf 15235063971) (lf 15235063971)) (node (lf 4362592315) (lf 837764099160358940) (lf 4362592315) (lf 4362592315)) (node (lf 1843423) (lf 1112473780288176148) (lf 1843423) (lf 1843423)) (node (lf 3391797) (lf 7305793440084505690132) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 297256268312133636) (lf 3391829) (lf 7305703371390492999706) (lf 297256268312133636)) (node (lf 8412526040113757855906) (lf 1135006071473012788) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592305) (lf 8412580074508629049372) (lf 4362592305) (lf 4362592305)) (node (lf 59930162274341) (lf 936847139119169562) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 92918464454789) (lf 105562781081664) (lf 8707800048277673082928) (lf 92918464454789)) (node (lf 385063) (lf 1135023667417153620) (lf 385063) (lf 385063)) (node (lf 1794255) (lf 864786797510000686) (lf 1794255) (lf 1794255)) (node (lf 132507057627309) (lf 107764153057348) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7822122132367603810436) (lf 963877533110681628) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93091568007182266614972436) (lf 1116976280136253464) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12544308434414017740820) (lf 9371810779537410097204) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16980582645) (lf 7674584199774221926408) (lf 16980582645) (lf 16980582645))) (node (node (lf 12684861589) (lf 1144006673658003496) (lf 12684861589) (lf 12684861589)) (node (lf 855787295844221082) (lf 1008923973939626070) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16980385997) (lf 1112485874110955528) (lf 16980385997) (lf 16980385997)) (node (lf 140204511772894) (lf 792711608333107214) (lf 140204511772894) (lf 140204511772894)))) (node (node (node (lf 7158066364012550996100) (lf 3457381) (lf 8707755000186771390490) (lf 7158066364012550996100)) (node (lf 15503581351) (lf 1144021520219095098) (lf 15503581351) (lf 15503581351)) (node (lf 106115490054320) (lf 9298239962830412316700) (lf 106115490054320) (lf 106115490054320)) (node (lf 16443547813) (lf 936838890433151012) (lf 16443547813) (lf 16443547813))) (node (node (lf 87420906365063) (lf 136349106659448) (lf 936852085176664124) (lf 87420906365063)) (node (lf 62125695688745) (lf 1026943869671735392) (lf 62125695688745) (lf 62125695688745)) (node (lf 5436465223) (lf 1080966176693944378) (lf 5436465223) (lf 5436465223)) (node (lf 69276078293038) (lf 999913478498795600) (lf 69276078293038) (lf 69276078293038))) (node (node (lf 14429642899) (lf 94568604327966) (lf 14429642899) (lf 14429642899)) (node (lf 93696104730989123072213014) (lf 783713206245113886) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 52232641372183) (lf 9150593972437638709312) (lf 52232641372183) (lf 52232641372183)) (node (lf 2040055) (lf 846751505326768136) (lf 2040055) (lf 2040055))) (node (node (lf 122608365592719) (lf 125355869429860) (lf 122608365592719) (lf 122608365592719)) (node (lf 558481542260146204) (lf 702645109585575960) (lf 558481542260146204) (lf 558481542260146204)) (node (lf 69825498701855) (lf 98415418540040) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889590849) (lf 8191291195521168441358) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 13221798021) (lf 3424633) (lf 846766898489557028) (lf 13221798021)) (node (lf 11879653543) (lf 1116999922857476160) (lf 11879653543) (lf 11879653543)) (node (lf 1026932878448541828) (lf 8855220868584682405918) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15504023721) (lf 1112503468981616688) (lf 15504023721) (lf 15504023721))) (node (node (lf 114361021636750) (lf 83572212432920) (lf 936857582734803014) (lf 114361021636750)) (node (lf 132503030849681) (lf 1117018061242564708) (lf 132503030849681) (lf 132503030849681)) (node (lf 1712209) (lf 963886880033259604) (lf 1712209) (lf 1712209)) (node (lf 132506990543024) (lf 5460875831733246869512) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 12416393365) (lf 1116979578335592478) (lf 12416393365) (lf 12416393365)) (node (lf 1515577) (lf 102266125287482) (lf 1515577) (lf 1515577)) (node (lf 15101255833) (lf 1144046255204073544) (lf 15101255833) (lf 15101255833)) (node (lf 8523833403) (lf 5682263785514463297550) (lf 8523833403) (lf 8523833403))) (node (node (lf 6510092313) (lf 107214061240366) (lf 6510092313) (lf 6510092313)) (node (lf 139101174472877) (lf 9298167903037351002136) (lf 139101174472877) (lf 139101174472877)) (node (lf 9371954918371161194702) (lf 936826795805245454) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3490067) (lf 6936768486617095995412) (lf 3490067) (lf 3490067)))) (node (node (node (lf 11208351879) (lf 85771571781660) (lf 7231970450385677025328) (lf 11208351879)) (node (lf 130304007577765) (lf 138551552344136) (lf 130304007577765) (lf 130304007577765)) (node (lf 8486466157489704943750) (lf 963864889532268584) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 137454793089250) (lf 1112511166368432188) (lf 137454793089250) (lf 137454793089250))) (node (node (lf 46732801122323) (lf 756690508633669660) (lf 46732801122323) (lf 46732801122323)) (node (lf 8855301943827363070096) (lf 1135039056821846128) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 5839167571) (lf 1135043457082949752) (lf 5839167571) (lf 5839167571)) (node (lf 2056371) (lf 7674512142180183867400) (lf 2056371) (lf 2056371))) (node (node (lf 8043618171440365453450) (lf 92368305455144) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953526425) (lf 1008905282241953844) (lf 12953526425) (lf 12953526425)) (node (lf 6107586587) (lf 9372081032898448162936) (lf 6107586587) (lf 6107586587)) (node (lf 68727329366077) (lf 8707556835206096961550) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 55528088969251) (lf 864790093830291508) (lf 55528088969251) (lf 55528088969251)) (node (lf 4228341807) (lf 963864888726962204) (lf 4228341807) (lf 4228341807)) (node (lf 1859683) (lf 882803943187972116) (lf 1859683) (lf 1859683)) (node (lf 3522869) (lf 882786899415564308) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1335429) (lf 3539285) (lf 792718205402873882) (lf 1335429)) (node (lf 8412526040113757855876) (lf 878307492936286266) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8657575997) (lf 9371810766343270563868) (lf 8657575997) (lf 8657575997)) (node (lf 13134568224772871192612) (lf 1112511164086730778) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 684626317392527492) (lf 116557897359444) (lf 1062946277673500720) (lf 684626317392527492)) (node (lf 3154436111) (lf 1008923977362178134) (lf 3154436111) (lf 3154436111)) (node (lf 1925315) (lf 1135002775152721966) (lf 1925315) (lf 1925315)) (node (lf 8855504637150434525356) (lf 936857582130823238) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7822230220957885309060) (lf 1035913685531148316) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101716973625493) (lf 783712106733486108) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916693) (lf 9372062981116543303732) (lf 14295916693) (lf 14295916693)) (node (lf 16980549861) (lf 6936768480020026228744) (lf 16980549861) (lf 16980549861))) (node (node (lf 2080595983) (lf 98967590363188) (lf 2080595983) (lf 2080595983)) (node (lf 1126004372998078618) (lf 1135030261064368224) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16980222109) (lf 891787497708085256) (lf 16980222109) (lf 16980222109)) (node (lf 70927023841401) (lf 8191201123528620867598) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 4630585349) (lf 3408231) (lf 936833393478991898) (lf 4630585349)) (node (lf 22542605918217) (lf 954870336271843392) (lf 22542605918217) (lf 22542605918217)) (node (lf 811075) (lf 810742501530304542) (lf 811075) (lf 811075)) (node (lf 130307497435301) (lf 98417297588260) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 6420178585566483398790) (lf 139647641542782) (lf 7674737355146901635140) (lf 6420178585566483398790)) (node (lf 504438345926295592) (lf 1080987065200279648) (lf 504438345926295592) (lf 504438345926295592)) (node (lf 6375989319) (lf 1008911881190768704) (lf 6375989319) (lf 6375989319)) (node (lf 7584194609) (lf 1062963869255565392) (lf 7584194609) (lf 7584194609))) (node (node (lf 1677910037) (lf 810734803673841694) (lf 1677910037) (lf 1677910037)) (node (lf 1515671) (lf 86871082860574) (lf 1515671) (lf 1515671)) (node (lf 12618104422856248573974) (lf 9371981922920320254016) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2039929) (lf 8707745983091911983112) (lf 2039929) (lf 2039929))) (node (node (lf 999903581552459918) (lf 131954482970736) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115557187757) (lf 8264852997332330070040) (lf 106115557187757) (lf 106115557187757)) (node (lf 69825364418591) (lf 806229005224329230) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926621089889) (lf 999877191192526862) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 1543577607) (lf 3539321) (lf 8707745998485074772004) (lf 1543577607)) (node (lf 11879653541) (lf 1144021520621748288) (lf 11879653541) (lf 11879653541)) (node (lf 56630151028807) (lf 8265006123018195828766) (lf 56630151028807) (lf 56630151028807)) (node (lf 16712081637) (lf 98418102894640) (lf 16712081637) (lf 16712081637))) (node (node (lf 1543675923) (lf 1008913529116033048) (lf 8707863116264642429008) (lf 1543675923)) (node (lf 106114751766673) (lf 1144039659006836836) (lf 106114751766673) (lf 106114751766673)) (node (lf 61579094270030) (lf 1008923975818674262) (lf 61579094270030) (lf 61579094270030)) (node (lf 111830139851395718072385586) (lf 6936615357632695353352) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 32437673631771) (lf 1144001176099864606) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120639541) (lf 117659288076374) (lf 8120639541) (lf 8120639541)) (node (lf 16711852185) (lf 9298239994716249522262) (lf 16711852185) (lf 16711852185)) (node (lf 16980599003) (lf 7231790287708884205582) (lf 16980599003) (lf 16980599003))) (node (node (lf 52780853346332) (lf 1008913530592428078) (lf 52780853346332) (lf 52780853346332)) (node (lf 139100905971869) (lf 7084261378811794538524) (lf 139100905971869) (lf 139100905971869)) (node (lf 9371954918370892693662) (lf 1112511163281424398) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3490073) (lf 8707655917696434176020) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1122313) (lf 107212988088350) (lf 8707709976285125509168) (lf 1122313)) (node (lf 1062952877965025444) (lf 963886881576763476) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 44535120437257) (lf 1135001675372658728) (lf 44535120437257) (lf 44535120437257)) (node (lf 7517085796) (lf 103366106546236) (lf 7517085796) (lf 7517085796))) (node (node (lf 46732801187861) (lf 878297595318222876) (lf 46732801187861) (lf 46732801187861)) (node (lf 417827) (lf 1135043454868357240) (lf 417827) (lf 417827)) (node (lf 5839151123) (lf 864786790799114286) (lf 5839151123) (lf 5839151123)) (node (lf 9224480056518695862450) (lf 6051225685288554807304) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 237595) (lf 963862688562855976) (lf 237595) (lf 237595)) (node (lf 16711622809) (lf 1008911879311720512) (lf 16711622809) (lf 16711622809)) (node (lf 1794259) (lf 806222407751811080) (lf 1794259) (lf 1794259)) (node (lf 139105067180221) (lf 7231862345302922264590) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 450388552724029474) (lf 954862086377865268) (lf 450388552724029474) (lf 450388552724029474)) (node (lf 8523341855) (lf 1135001674567352348) (lf 8523341855) (lf 8523341855)) (node (lf 15504023779) (lf 936847138716516372) (lf 15504023779) (lf 15504023779)) (node (lf 3473719) (lf 891794098670321684) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1335431) (lf 3473751) (lf 8191201130125690634266) (lf 1335431)) (node (lf 6912598055) (lf 1008913531397734458) (lf 6912598055) (lf 6912598055)) (node (lf 96718788228421268288241712) (lf 9298113862040845713436) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15369789637) (lf 135800021843994) (lf 15369789637) (lf 15369789637))) (node (node (lf 756688309946753156) (lf 123154967126112) (lf 8707746011679214305340) (lf 756688309946753156)) (node (lf 855780697969049742) (lf 1080981567642140758) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8634058124478226382986) (lf 1008905284121002036) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 8523751527) (lf 999907976914124870) (lf 8523751527) (lf 8523751527))) (node (node (lf 2080563219) (lf 1116978478823964700) (lf 2080563219) (lf 2080563219)) (node (lf 134702859460757) (lf 954848892573876252) (lf 134702859460757) (lf 134702859460757)) (node (lf 1745045) (lf 9298167921729048674362) (lf 1745045) (lf 1745045)) (node (lf 16443547829) (lf 8191147077034557440008) (lf 16443547829) (lf 16443547829))) (node (node (lf 6375596047) (lf 107215270019136) (lf 6375596047) (lf 6375596047)) (node (lf 68723839311931) (lf 1144050654458658936) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135030266031079580) (lf 936823494652878856) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 70927023808625) (lf 7674728318260832927758) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 2483200005) (lf 3359091) (lf 7231916400593078714404) (lf 2483200005)) (node (lf 89462576903014139050622984) (lf 1008913531800387648) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1859779) (lf 963864888861179934) (lf 1859779) (lf 1859779)) (node (lf 6912794663) (lf 882802291974373424) (lf 6912794663) (lf 6912794663))) (node (node (lf 7600842271574514024582) (lf 878294296514854936) (lf 8191291225207982391364) (lf 7600842271574514024582)) (node (lf 106114751783085) (lf 1135030260728823904) (lf 106114751783085) (lf 106114751783085)) (node (lf 6375989263) (lf 1144019870012129344) (lf 6375989263) (lf 6375989263)) (node (lf 70926084186193) (lf 114357800198224) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 31337759285257) (lf 954849991749959710) (lf 31337759285257) (lf 31337759285257)) (node (lf 1466519) (lf 1080950781652107294) (lf 1466519) (lf 1466519)) (node (lf 14967038103) (lf 9298276011418640646208) (lf 14967038103) (lf 14967038103)) (node (lf 1693423836756623416) (lf 8707754990291166740488) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 4362330141) (lf 138551552737404) (lf 4362330141) (lf 4362330141)) (node (lf 103916399665309) (lf 1135001674298916888) (lf 103916399665309) (lf 103916399665309)) (node (lf 123710025195735) (lf 806241099852414990) (lf 123710025195735) (lf 123710025195735)) (node (lf 4759827492747350900800) (lf 7305604288900155785236) (lf 4759827492747350900800) (lf 4759827492747350900800)))) (node (node (node (lf 2617368583) (lf 3441021) (lf 8707755005684329529380) (lf 2617368583)) (node (lf 12416589993) (lf 123158389325896) (lf 12416589993) (lf 12416589993)) (node (lf 3173191301036161646598) (lf 8855446048566051340318) (lf 3173191301036161646598) (lf 3173191301036161646598)) (node (lf 136355549855972) (lf 882808893070671932) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 82814444134824463330082835) (lf 1116976279800709144) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 132504104607913) (lf 1117019160754192486) (lf 132504104607913) (lf 132504104607913)) (node (lf 132505178579089) (lf 1117015864433901664) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007251) (lf 8190993954647226564616) (lf 2007251) (lf 2007251))) (node (node (lf 405340461017030674) (lf 783718703467708456) (lf 405340461017030674) (lf 405340461017030674)) (node (lf 3825541145) (lf 136350985748600) (lf 3825541145) (lf 3825541145)) (node (lf 1117015867253227672) (lf 9298276029010826690656) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 17114816699) (lf 8707529813608332689422) (lf 17114816699) (lf 17114816699))) (node (node (lf 303139) (lf 1080971124630487086) (lf 303139) (lf 303139)) (node (lf 9298023808194401697948) (lf 774711505353768988) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 6510338129) (lf 78073915924494) (lf 6510338129) (lf 6510338129)) (node (lf 3457321) (lf 7674692292762348781588) (lf 3457321) (lf 3457321)))) (node (node (node (lf 180157179838382084) (lf 11543904323) (lf 8191237171017337569328) (lf 180157179838382084)) (node (lf 1062952877965025444) (lf 1026937276360065108) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 745551) (lf 9371729708147047514152) (lf 745551) (lf 745551)) (node (lf 139104396091627) (lf 1112497972765573188) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3099287206958400159748) (lf 864776899690758172) (lf 3099287206958400159748) (lf 3099287206958400159748)) (node (lf 1466531) (lf 1144052853146370172) (lf 1466531) (lf 1466531)) (node (lf 8043744303020015894674) (lf 1135002771931070510) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121131093) (lf 7305604282303086018568) (lf 8121131093) (lf 8121131093))) (node (node (lf 4093878299) (lf 1026927928699289640) (lf 4093878299) (lf 4093878299)) (node (lf 4094124059) (lf 1144019868133081152) (lf 4094124059) (lf 4094124059)) (node (lf 16846151899) (lf 693629112828510216) (lf 16846151899) (lf 16846151899)) (node (lf 16980549821) (lf 8707601871202370748430) (lf 16980549821) (lf 16980549821))) (node (node (lf 99517145063587) (lf 1008913530995081268) (lf 99517145063587) (lf 99517145063587)) (node (lf 17114341567) (lf 7084360458003596869660) (lf 17114341567) (lf 17114341567)) (node (lf 15772442787) (lf 1062947928283119636) (lf 15772442787) (lf 15772442787)) (node (lf 3391803) (lf 8707863083279293595668) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p41385 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xacc89d8f1d1e3611c478c5159911e45363de889ea28f0a9435880a10036004c06580cf013644fc17391472296155c8a65157a2ae1ef43d88a50a2af28f43d98abea29729343de8abaa28f0a94358848b004e004c2ac85550cce19a4526844d0bee1ecc57b87530e2e1a443c1826d0c7144f615286b12267124c245847ca1cb1c5c2fb8733004a004c16b8649067a0d0437b84290eee0f2c563c20d0c712a762048794914703cc184c0a302ee3b92152c49309160c2415286cd08fb17b427142a586120a9423e88a293271f1c3eb48a393ba220c16d899288fb0c2423e88a315d506ee2e581ba95030bf487249a18a361132467c2fd0e621d7c37b48a3915e0b6c4dc447d86120a948a3847d10f20b6c4ad447d8036124c1528309228e1944235848b0026009c32b844f114611f404d913d119e268423880a10196224a4d0c0a1052a3b6a467c0a1052a3b6223ec8a30436006c249865108d6122c00980270cae113c3a082ab0936008c2a885570ab213fc46789a122660d6412387d90fb61f843e587c30f8e206441a880f101611f45408ac714fa2a64557872b09de11642ee85309503452c5408a9d0e12110c8aac4ef0a0d452e39585f10c8211642f18a94a26702845228a411472452c51a49a18036124c235848b0026009c22782e3013244ca467c027093a009432886570c021cbc8aa48a38036124c328846b004e127401286570c02122c009844f0e821cbc24d80231342233c2a885570ab213fc451915594ba455451882e3112545563da87a914da29c43a991538f22454619d86f6914701dc0508adb1136225c45388a32297116422182951f39233e467913b05b623024d0c07d11260b6c4d0514985f60c92194c2fb0651451e00d8013228e15648a45147a296155c8a3914fa27e453624d848b014616642cd819107b20f44173514b8036004c8a4c09b228f2b6c455513d81420a5476e4adb8142032a184c2a506122b6a89bc4930916006c0098099013644bc2ac84e28613028489b830900ee44f406488aea28b152c2cd513d80ee124c24580a1227a0324272513d89c2224c2ac84e1227644f28a0c8d511c61ed4465513b80fa21aa53ac49b132f122c2cf4309a26e1b1c012801322760c243a186570e82265c13d827904260f1c1ea83d314ea25ac4c587b512f644f6270887894eb126c245801b0026450489e809909c2167a23ec47b08fa29d422c8ac708862a0253aca99088629d289ec01b092611ac89e9145055a28c45228459147215248a1514581420a5476a51438936122c2d05141939627943da89d509c2220a4cbc99312b60a144cb49af8792167a4cbc013004a08442458027089e02844d78997052a3dca4cbc1f3132e0bec194913f1e32183c790513f8036004c56fc14d01350c2689d91370d8e133c4c38adf14d219944f0821b061226e2872c75f21c90c2613d8279073207ac1048a0b05e60d4c12287db0fc21f0c3e387e710160c2c184847b0e0e1c3422c8af715122a8c1ec854b123e03c446f513ba26e1b1c328864b137244ec55d84e1115d44ee012801304f609e410983c707aa29343da8af6a27309e41e38212a26f44dc328912f115d44de89d80a10036004c89b91390926122c05080270036004c04a8883115e229c32b844f114611ac449913d08b2226c2a4889708863b641418f18a27b028476d82831e3544de249848b004e006c009912f115e195c2a88557089e11ac89b513b8926122c05080270036004c03b80cd115e21e444186570ca2113c45188a708d6224c03e886b0aa2155c44d889708b2110c7ce828320f544e604d80cca26f026444991339146229c44d889708861164798512f8142033a56dc4930916028400d801315d62b6c04d80990ab2138c0674adb814203244554acb8f522922152c49b0926122c05080270036004c1518adb054a1ccc11782a907f61024203912f13062bac5248af312961934899844f15962adc2ac85530a9a026c46d8a85153e176403e84430b6e3cd2897c2cf0ca222ba56dc0a1054629941678892854b028415182ab054a44bc4c18aeb15b60874397872b11560b2c524835922662adc2ac85530a9a236c5428a9f00fa047422c84ef048e14d43ec913590d22062899c7b50f522bbc579840922631d4c3c8512f859e195c45742a58cc60b3c161887c85470a8c1a082a4a25b0794119512b8af605aa191c2fb064544a617e8759072910be17e838e885710bc199842aa24f34cc6ae87b91ac135a669c8d690f3a35aa892ccb70f463382891c3ff0f25448629e8468a23f0d0421345378e5a14da235c43b08d5447657d8abb0f52293288dc301025a439a093c129024e174424d802e8177028405d51198866183c0218446a22f1c5c37b51158d9613a2889c4c705514446203834ca21f0184886c28b0151442e26384e6a21300ec0fc51078d8e1a5a882c043047611cc02d8082a2070a141335101803e005c87fc261013143f61b7842ca1f7217442050f98d6e19da87bc8690fe143d612a8098a1e7018405450f184ba0262877c40b0ea643a2276c4c7017513ae275848309d943b63828770904f20a441350eb89de14ca874c7310b8a1e4a873c733044e0d32872c405072d0e4e202875f0725438e39890e1845e1922095c5450256159286fc25f049e0d3220fc3510736107a39cc7270e71) (ReplayFast.packedGroup 6 0x25604a80771f7616443ca82a50146028408c85ed0bce032c0d981bd10e9046603b80a1124e1e7c48d886f09c2032a04ac2a506c647247dd8023002602542c8811901d60434087814307960d942a3842907fa46a208ccfbb23920a941b180950b22028c05091cd11f2050c08c811b239e06dc47551cf8036004c04d830891f33eec2c880a3014223e48e5c5e7036523e68e588f901ea162c48451cb81e206f449b4095854a0d8c39387d70f8e215404a86ff0e7902568e487951f760a948e58a910f3e2a142c880a10046006c009810f121247344fb80f10bda0c248b68094a39b0bec1e583650e360c9a8e5c58b1f752996538879f14c947263ca8fbb054a028c05085e70b2206cc8e487a311ce070c4ab51c9814602840d988ff119606f449d47959f7647143ca51c785b609e28e2c7530e62179c3c751c38ea61cc42f39122a36b21a442547958e623eec8da83ff0bce1e528dac2a5236a47068e087af0f5629228e0caef0f7229428dac2a5236a46c28dfc1c3235a254a8dec4090551464e1b08727232546d615291b5237722cc3d7888ea37320f43ef51b781420b0c15151b59f7602848d9c4e105b6033a8d8c99d0f5e26f24c1c98b0f56260a8d7ca8d0f562a128d6c0a3014217140d951ab941e1eac50347f1865e1fc43e5884b0e7946a608e811b128527764ee87ab13c9469e16c827b004a004c16c868b042609d28d2ca550f762b0a427c851109d468e20585390ba1466e8cd8ac30f2e2afa8cdc7ad0f422bfa8c5c2e3116545a655b879f15853eee152849b0916008c0098fbb0b36466c0c781130916126c2cc871b22d2465c8ce89ab147a2b0c3dc875323162ada8b4c42b06ca10a41ff916923431edc3d08af3233f0b644e0519b854a3eec245849b0b32166c051919b0321467601280130f7645dc4ce871b0e2e1dec109827ca3370f441ec9180a333071449d499393262152195c2fb06553eee152851f0a3a3eea8cbc7a10f4628f21c7c0a305fa0e3a8cac7530f05464e123873d231f1f7c41e8852a3072bcc8c189c0a31b0bec1b28326a2ef46348bb51838d1a09ea7ddc49b0916028c8c181910b3e44a48c78fbb0f6e463421591910396246c16c88f2a323230416c88da9f77028c0c889fd11aa244450e80f1074205dc7dd518f8146064417d832706ca463446a8911039228f28c6c7b70f421eec52a899d14921d4c8c5c68d0f0546163448782a30745d42ca918312f61eec4b583cf12b5460e1cc872706c2460c8c289fd11aa2444179870101e2462618691878fce1f0c426873ca30b1eec8c283cf11e6072c46051859196072c47f518387960f548c0c99d0f7626aa8bfc3290c4208428bac49b0916167c8bc83cd22e945f639e830b22f743944265179a2ee2afc3d78a3ca2ef1eb43dd8a50a2eb26ac3d689bca2e7102c0d851718a3e04520dbc3fd036106ce0d98343036d2bde3988af6a2df13bc3e388150a1506ee20581baa2db0b8c067516b87fe10b28b3c5ed0b35459624d848b014602840c880cb07ae45662f68598871f0fe41c741bb8146028409881baa27b0d9439082fb0796147c1934839907a20e23eac85d0fa920fe3e5883f0dad44ce89a87d2a1cb21743f34adb8ebe1e4a4f0c7cb0fe20cba3eec8510fb9261e4348834914702842f580ca854b0a94451898713c2439456d8878a1cb1cbc2ac855112f61ef43d8896b13162bde1ff87531de21e4a56dc6b1226602848b249e18142263c3d2897b0ab2456443c85ed0195228e15286b1227a27844518afb0f4a1e9c3cc8abb149a2bdc457849b0926122c05080270046006c00980cb019e4564333866906de15542a7844d09fe11a487248a38142228c8a78adb22d61e9c8b38a3ca2d7028456191678ab245968ac80caa29f1ef43d28a5495b7223c3d388b69147228c2ac855715b644de45b87a5113d2b6e358912f15b60b2c8a748a381424564065886b116e1e943cc889f1166154c449807d0b22225c4358023002621bc08788a2952b1bbc1a649e1952a45644f09137227a0a948b2916722d3227c16b89aaa2cf0284066889ea2cb456405087b122c61d4c06588b2a2c70ffc8ab51598036004c04d4a9593c244dc1ff801b00260dbc54a8099085a0b5c8b09159137145863988794952b44f489b8adb13c20ffc39882a5115e154477887930ea6227c3d888b294bb2a54559845914b93bc624d84930146028401380250036004c2e881270361278689b83ff227a0a9435884930142009c00d8ef106de15642aa854f0cce19a4234842d15462a242fb82ab21c6278410d9161019622ba8b0c72d0e62028c0508077227e05240d8894f024645843ec87cb103243ac2d28794a2c3091c121835303d6282c8afc71f06513bc600d8013013644dc89e82a50d62179c05080cb07fe028c0db88af0e863bc42168429153a0f341744ef18046004c2a9810f10d6224c44b887510de01f407980a301423b3c77881a31dc945762ac88aea2b71d4c8abc7310f2145362388d98a28f15442e851378e6244f415291370812451c8a591570ea61e4c8a691598936124c05180a10036004c04d81490aa206c42e8514d8142032c8a680a10196223a8a3d1370bce2a763988a9ca277179c3c95137a27a0a94358914705da456445786b10926122c013801b002615642a9854d226e223c22684691126)) (q (ReplayFast.packedGroup 6 0x18048a947c3812a126c249802300261f0c88e85570a9204342e7865d0caa1f9c3ef8a3d0f8b1e9c55b47c3812a126c249802700361f0c3e285570a9211a42e7865d0caa1f9c3ef8a1d13fa244446a8a5d074203c47ee47e78926006c0138469145a284c4938aab14e2239c57383a101e211647ee47df8f4a236c54f8a071236288c07885ab07423f823e2c36d0936124c0518abb144e282c48f8afb07421e9457582df084e0ff44a785d50b5e055c80f47c3812a008c009810d0aae2aec57d842b0f4a0b7c575438f812a1c643e1838f0ea61dd43e28ac30f3e2adc16f827b13551f163db87a115e60b7c13d89c0871f1c643e180950f06458c1c787b70f422bcc16f9182871f2b0c3cf838e8f871f5c3a9878322ee28f43dc838f956e1a344d54095854a0c343e2838f012a467208cc49b09160bec38d8369112e0c9a04ac30d054a04641c787d70ea61cc43e287bb12d61edc52480950936122c01280130f8627bc17d871b06d20f5c1ea859b0a26147c8bf86f68f870e641b0872705e61c0439e899d109a1a343e187e7061607ac13c82db111d0e3e15287c5061a046404a838f0f421f7c1e789c091131c9c37f90eb0e7a20d68da8818871f0dbc1ff838f07a210a21c7c49b09160e3a3efc36f085610a41ff91a08f8b0c3408c8095054a1f1441a8ac30f3e2adc3ef8119012a0c343e2849b0916473489e81050b351f7e3ef91a7135520d61b783ff08521f7e1e789aa8f8b0a9408c897b06c20c3404a87270fae28f439887530f722adc44488c1106a1cf442987c50fbe09040f589ab0d1a09e416d889e912f0414084859a906b0d8439386d10df21bf437f8701155e29e44fe854b05f60da4084889703d6144c12086f70fb217dc3e58ab314ba20d432048f9848223be19790f70fb1230615689d5236e26aa44bc71b065122260508219043646f44ea47d7a32e46923e4ca1301ee2a421c7d14515ed0c36152811922f2466c1ff809506de45d42144119812a0a9400d80130aaa046418685ed0b220e3c3eb91c10f92222403b8099225e0b3c15588972326086c4e587af13c9225e37d86ff151922268b291ba871f0e3c05080cb014606448dd87ef879a21f23e4c98b0f5e25aa1c7c01b002601dc04c912f05560e3c38087c9130647041659193043627723e4c2e305b646c21c7ca0f23561ebc17189ee861b028c05085e70366153c2aa80eb020a053418686ff0e0227da186c38f0e4e0c344b988f912ed0c361c784930036009c234872701420c3449b89f713e627ec09184ef0e7a212c42687cb0f86206440790eb0a6a14342db847308b2110c5098a05140217dc87189c50436464c15580c911110c3639382f3061a1f241cc91888f930bcc39385910f92461c18747c98e4e07ac0f988f9154e26a454c87ab04fa1a2c54f430d85e61c9c39e884d0f861f9c186830f073207ac0f989a514fa164413e868b235d14c63e487ee871f0d841ab896286130bcc1864119854a02542aa811912121bfc2a7890d09de0c2447783610e4e230208cc309012a153c2aa82a502320e3c44b814d0a6217b405080cb114706fc4474531812a0a942aa854f112e053448b85eb1146248c43a85c5127e14c451c87a3155524fe54887a31469248e495896b0b8a1e8c4c745318b4a21d42e2853114e21e8c518453186c213bc37f872701461cf4425884d0f961f0c40c880f0a621434239847102ee3c0248bc0a3014206cc49d87a312ae1f4e39887d2912f1c9c05180a10bce06cc482892b127e250c1b086ff11f10e3e18480950a9e15541528727014602841c785e70366225c1b08905127e1bfc39e884d10ba250c277880f0a152416051890502ee3f0a482c0a30142067c0cc8f4e912f17b443c912f05ae256a1c7c09506de04642aa80130916009c226854f0926006c234849b0146008c0a6811507960e3c21483ff07fa176444b896f12ee259c4c7892b02ae16dc813902d08e63c0a44bc023002602542aa811505f60dbc38d83cb064a07ac21483fb08560aac0a683090a9e0a9405085ed0196225c1b087270dfe1cf442688530f861f1440787df0a160904277821b13a123fe05082e3019123e627788c18e7a142c426879590ba203a184c309030223ba184c0950a9e1554152872706c204640c08909120a243437f873d10961f2c40c84ef0e4e0c2422c89170e661e54475812321d616942db89270fa71d4c3c74795814602840d981290b8a06c449383fd0f4623fa184c0a3014214d429881230b4a06cc4754119812a15548a14095854a006c0098fbb0f2a025408c87d311821e8c3cb8a51131623e4491809b14da01f40c0830891f3028c0c883cd1379230608c898f15fe1ebc37d8a5511f223040c0858d124d23e6051914303220f344e047d781460f240c847d3854a1e5404a81191f76008c00980eb0fa6263c57f87af0f561bec52a8af30fae230408783c9233e10aa460c3630e4e151c5388aab00fa047439e899302851f5e01180130fad1f4e1528795012a04647dd802300261e7c3d1879715de29443e987d7821a163408947d38046004c3e9810f0792462c21547d3931603ac1b187270a8e29b4553807d023a050c3e987d70f961f1c40c88550e7a1b4c37e853515a611643258ae28233238c3cb88e6812b1e5415291c9012a239c3cf8119079e230208cd1910855) (q (ReplayFast.packedGroup 6 0xccc0d848af8146028445748698142226c3d9879d10d246b45798923019e22da491d1ad09c222da434c89b0f66248c48d894b09c221d2433c86910cd248e48f889b0f5e17ac0c980a1019e4574482491b8142246a48fc0a30142247c80981971f15247e05180a10332067c7b2491b819e21d2484d179149922f62b681a302bd225e1a1842c8faf1f5c04a865d112e2ada453c0d902bd21e643c88a710e921e605188789137229c0508f8f0146405c0cb889b052a24ca457c3fd085a0cdc0d848a7832602847c784c1100b0a5405541278f0a02843588127012a20147c784c1052a1ab243cd0170142065c7c74805824e028c009801b014220141568879019e0324270809b12f605240e391731255201644d80a30026006c050895f100a033c06484e1013627540a481c722e624ca44dc0a105452016156887d236e220a154c805100e2192093c8bd01420aa42068025235a24142a785590ca6124c00d802708d2028444988831136229c45784592376422c1418fac804b028c01380250026006c24980a1121206cc2e5840b0362049c44f81cf10d5242643a81c7113d241643a81c310d522f632e88bc8fd321443f448c781ea0c223fec8690ff922f605080cf01921384049856303761f9c46a88a3838e22f23f3c1c3039e251239fc7270e7d1f26203829e82330c9408c8095014602842f685e70b2206cc3e487e7114621ba3f3c2df0fce10aa451c8a310e91f2617080ce8f2313848974325864a025408c87911492028c05085e70b2206cc48d81bf12951e462c5879108560b744554791950a164448d80a30142008c00983cb022a281c07b85e7036624144a543258232162c1ba811923860dd404a83250cb6193c3e480a1012a1e4421582d113821e7c48f47c9879e26e43cf89c0864b02541ba836d0232164424580270046004c22988c70f3e249c5488ad714ca110c3e4811505f61c6c1e5832504ae10aa3e4c0a3239a1f2446fc1771f79231e2c8849b0926028401180131246064c46f893f0f22043c8e6891f0a9a17644a188c712122a424a1c5911212249a463c90501e603dc463491f92122bea46fc0270916004c229859101460284011865515122b3c48f8a690886250c08788df0bce03cc7f58fbd03463d5a4a1cafb0326126c24980a30a9e2a8c2ec85b702ee409a491c0a30142250c32a8922928702843c8890913d21a84573493f8ab2197a491d1cb129d242634f86a313b11e4616282a286eb0dd408c80950f2224ec8778a550f3e293432a869f14891e461ba8119012a127424d84930916009c01280230036004c0c98909149a19542a9854d0cb628c4234844d148a28d451c87911482116452a85d9088616dc85c490986ea04643cf91c514a9239e30e86f69183048c2778534903345ec1844375823247141ba47cb8e6217043c983430a891f1e3f687c58f8e205428347918ea61cc4300865f0e1e154c2a684ff0dee0cec89d43758f4e1ee408c809515f619542ac85530a9a196c5388ae711ce2a445558ad70e5617c438484ef08b20474221853510321acc3e5882b0c2504661ba81190f8a02541ba811912121cbc3878655004e1274012865b0f2104661ba80950232196c4918aeb126e2302491c0950232196c1ba89371182248a49bc73107fe44c208cc119079e0dd44da8119079e24dc4dc87b7135524de04a811906ea122c1e783cb07a2124c27189370026009410a809506da126c24580a1003610b4067834104ca025c2ab859a926f1cbc21082dd226244da491cafb0f4a2aea1c7c2f30e020e3a48bc53d0ba1243628986f68fbf0ff4216437582321dfc1ba438f8e4e0d5c8be4375804e127401280950cb2194c300865d071e0ce41b683750fad0e3e04a865d071e0d1439887d705be10b21c7c0950cba04643ef838f0fad236e132834108590e3e1e882df0cb2009c329849d004a1804216833b11b6126c245838e91b71de437b47e78f021b3a3efc027093a009404a86590ca61e4630083758ea61e441ba9150871f144c2cd43758ea6126c24987d323461e42154c40904460aa208cc095071e197404a837505f60d9c38d832702321f0e28f8564871f02541ba82fb06ce1c6c19282070406127424586970f061d4c249848b09c61f0a1bac095093a126c249848b004e0094011838f0fce0dd4387865d0cb6138c3ef88db156e225c48689b491b7124c24584e311b6243444b8a3d0f4e2b0a3efc70f0ea61f7c27f85390fa524361688275084e0ffc3e148db8916127434b878313561d4c3d289c08fcf025446d890906da245c4868abb0f4a1f9c57d490d812a236c484836d1219245e04a88db12120db4575890d91820ffc21382d1121924264848ab715d61eec5244909a29624243db8a3c921b236c4dc89ab0f6e26d2484c7b90f762ada46dc09511b6242448682d5230226e2488c717230924361c7849b0916166c46d809512120e3c48680a1019222bc44f87bb111d24360518023002606440a6811292130db41ff82df084d236e04a87d705be10aa3ebc7d722390e3e2ca838e918345a43db87a115e51f1644b8a3d0f8a2b0a44bd14f15962bca3e1c0a104ba095c066889f116e1e94455438f8e32028c8948095093a009c012838f0f861d4c3c185130fbe225c34689b8912f2bac8a5836d0fcf0ffc21382dd115d1f7e39886550cb6) (ReplayFast.packedGroup 6 0x19c51e4a45846a18ec3314a418a36157251ec069069923e6455808106be23e251cc7650c0619f251ac47109a928c629681350ab928b623a84d4813f098404ec09d0022027a513c439094e146c027844c9447016c4554a1d8d8242ba509c32f0dae43ec3f94a0f84b60d3210bc27b041f085c00b820e941706941a64a078aee1bda407c4b9101d2816131834c8ff70cbc40387fa94030dfc5b949fd8052044a4fdc6690cce17dc32449f78e1e1e0a465c8cb097227da4d0c439094e01244d049f78d6e12cc86649f388721284226495f883a257a4f7c43d093d27a621c804f089d235605188d487270bf41c949e5947e295c3d08a4e93bb15d42cd49d992ba267c156899493ab147c2cc49d1866a0a824e5c4130575232e25c88ca938b18c410949c189f21bda420c8410dad058e0b1800b04d526e61bf90369353007c108495f9206127a4adc6030ced232e46590a9123710744ab40878042127a042c08700020212465c8cb123612f486848cb9196246c3b6895a9237246c46589a90826257c15d49a98eda13047d6481d90a220724c7c2230541246e4658765131e17a425185750b32167c25689a908260aec15e8281123608d47528ea9014215d42f484a30ba2175405f84f90042127c3ad85490a3a1bdc2fd85f90cc926a64658765131e17a425185750b32167c48d88cb0eda02844c782ab095a104c4da8f410cee0aec15e860313510e4617e8390936b028403280c3017124ee050893a93570e7c13449a9850208d411d80bf0022007c83089a584f6084248dc1a9123526762158b1a93270c5c1a6498f919612cc866876d219d262e2158be8901f12cc25e90ca8fab1f544074957850a0aea465c8cb12ad260e015849e92f704d4087497785062d2a4b9c7190ded25be3ac839092d7127c4b3c43f0ded258e14182ba9197232c20982bb0cf2257e1418faa92b712f4869494f86da109a484c3170225229e23f88a69197232c4ab49058502099a465c1851212104c4828193119619e40eb85e121a92426050894f02e606140bb818120363f740d48908929f253c4abc679214d253e4ab81930352104c05084b308fe19e415d82bd07660744866902f05020c0c0af888f01aa3fd44a78f3f00ca030c276494f826a08ec82f804b129d255e20989058cf224124a9c51b0b35253e28f8112928b15d42ea493b817a02fc03280d2924f1c643c1491f81462426070912a920b028485382ab095a0aec15e8281046a02fc00e8011003e019479f823b20be24140b9817f225640ba482c3b30606238e13d820c91ab03842c0816a919719e486848b38e6a1cc42e748af8606084a455c0310105228e1408268911f05dc45348798a3e063c2ce486b86020bfc0174869846a0af23f7c7650cf11f9e01e84448baf013425385290899174e2eb848f0ba51f5e24884990ba11e4e398840515b51e4639887928bb30f141bac7590f050c960248450861b0bec0828369064d0a960ef91088377126c24581b78a3e1682093c37107fe109a012c127036e00944578874824f06dc48f8127037607042f3889e824f06dc012812711660f4421541bb90de06de15281bb0142033c2f480a1037603240128013003606dc8b5836f06da026a0ddc127014602840d98790804b049c01281bb054a294455f8aff0f52226a0ddc1bb014602840d98927024e22cc152c119113506ee0128127113606ec152889b024e126c249830d123e176405089270a9e2412186c11912a506ee44d80250936124c2ea891f128a24ec3d48956804b0dd40dd8025235a21aa012c0250fce049c192830d237e238a192c89b0376049c1928a5086eb009405080cf12b6223c8d68904804b06ec09380a1004a033c45588b306ea226a3c8c91f12a5009601291ad024e0c344a78952861b226c19281bb8026006c050830d0f221f9c4ad81bb0192257c04d4791a35a1e44482888e861b226c09380250f22046445940259136049c1868025054b046452840259136028401287bb0192024c152430d9136049c08c8abe824f1d9443487ef0fae21ac1868a3d024e1f5c434830d147a2b0c3ce889a861b21e418647d7861a1f5c43cc36f10f11f5e186889b0f6a1e6c3eb88690eca126c249893b1212451c48f47d78146028409488af0362102c52a430d8fde21a443586b1061a258c3eb889a8fcf228c51e87e711a9228e4b388a31195259e0e7919892c721a43f7886b061a256c009801b0142032404d895f03761d9444d81272282466451e495f8cba158a4adc025111d0c36434876512b6257c0db916b11360db4186495f814602840d9891f10e906de24d80a3092602842ea81b70b9d256e009801b0142032404d836d10f345ac43c41b78a7e06da48dc51f032121e6434849b0926226c45785d5123e25143cd895690d7122c24984e28fdf21a405080cf113e21e44ad895f10d6071448d88b707fa1fbc212495f92be21e443487650936122c4b1854b0b31258e24d84931de20ffc2e7495f814602840d9891f1235256e434876514e921e643480a1019e227c44787b510f1253e2f5891e90d321a42f3891e924f17a406748699136249c434893b123621d4270894b0f321eac4ab894f12870ffc49fc371085924ce19a842c87130bd40ab838892570bd41c44927814602840d98869115e17ac491c0cf111d22de05180a1066e)))) (q (q (ReplayFast.packedGroup 6 0x129c28d844b0c0618a456590ac881f118c851912f1f2a01c426584690a8210ec0508e671cd6412c207817302ee060480e8fdf0af6147c02580e115ae043c01781a7029e07941a6440fa096289c84d843308c6428c21d912f1f2a01c442290ab099611a42a0852d08d600c47338e651cd239ac3f385010c8e20f43848ab7000e015c02c9141203a103c7ef804b0316038453e810f034e053c1a6440f827603e4042835306161f943f589e123720684120840f03a145060cc856d02bd2ade8c080811fbe04d402585bd156e40722dec4bd033215b42de8787215d118e23184732136129c28d9141089642b43018acb959619da0f6c1ed001d118e02d91dd21364754882911920e642b4364805b086a00c43f38a232302020441e82350272180c38486630c76118423184b71035475682591d5203a016c21a80310fce14048c080811fbe04d40258ab6a3ab016c21a80311cca39a43f39181010220f409c870923aa42b48e786051036476c25b8480a3bb00c42eb91811fbd24260a789089417069c50551db8ade15c48ecc50b23af205441251d58e1219c425c845f08c213bc2f8850b0c2a474e4178812a3a315ac24051cf8972117a40dc4ef0a66142c3ca881aa3971c543a19148a38b025c8e2809aa393148c22651c584c2033a8e1c01f042547064f087d9048d46fe0a78147069946f656d8170a377067c40251a782e605dc0c091a7203944be870912f214546de0228ade956f062c55b51b5808e025c04d8255019d44be21d912f00a6211485591b1833e12fc40251af80ea0d32897d1a92156132489785e70a7a17440c984c1014d229e0cb88a7014d46b606c80faa3571acc3b851a98982067c05351a79fbe469607091a3808a468628f814d021d467e2018390a33b1b2434b519b8a7213fa8ccc0610976465e0cb80a6a323146c226518b81aa05c28c4c4ab0ef614ac2d051878806201a8a5d14b0ded460e02a8080a30304ec040517f870a0e1c509517d8c8e11b20f8c1f101fd45ee29685010ac1068e0d1888ea24712a48915179908a42aa0ffc1ff005d45de1fd8426a2eb0d9c8a451698cda459633586f695d7077c5755163940e1bdc336849ea2bb180c41e5153887212a424f5151846a020a8a2c4a9228944be2ba857b2156407425f912ea29f18ac25586c904de095c7f5869d0cd2083c24c866d0cd61dec1b586f7064e144c29d914b81c613fa8a3c0290421451631b89e8a28312ac239909b0c52146c225411794920c9a088c117002a0442898c4ab0c6a1894898513d89561a4c89dc77b13df1dd450389ef0ded44de31d8460a263281c2cf859b0eea2432897c1a3014d44ae0ef9102a24718a45444973887612a4314849f08d611a422586930c8613e43ab897291cf189c47351218812455a88ec70909720a14881848104d2078c27887510c2a20bc3fb50fb8ada120253ac4c114e943de24190f389221a5a875c8390fe9438614a8a8ca05b130442d4fbb9f761486336866b0a2b145429086f6a02718ac1084feb8d9218ac34b4fc38a0203ea7ddc4a90d9218a434b4ef18eca19ea754c06b005d2bfe074802e95f711cc2224af784ba412a579c1df04cd2bbe420883695d70a541334ae7899601c414080be95c707940174adb86f609aa56bc0e102d52b4e253804d0a52114a567c055014d2b2e35990ae83e307c40074ac380aa02a2154c2a90ee12afe2658abb80e202fa55bc0e1021d2ace14180aa955f097404d4aab8baa2a9e3af8405072122f60d188bd1547001c0534a9f85161ab254cc4cb00e202e253ac05514e92a463fd85030dad28b621a848092df02a447cc00904cd23062538a8890bb0a0c546485b80aa4432428c03111f1111e01e844682571cd40954849895e28b2423c72d1181211626491208c831cac320444588661112224c433089120f621984468a671cb429948298e5a43aa39dc7270e751cf6393873c8a6b1cb429a478d8e521e3222ec43508b9118e21a846288c310d4230430b85e60c2a187c2f3061d117e21a845e883f0f9c20f480785fa25ba3e8c8070fa1200e40388028fc7201c3f147f990a21fe23f9c8510fe5204642888108ae720a42b940df9052037a410c829104120564148814901720a4405482f907a20ba404c83d1011210642e88408f9b21743e6484390ba216a416c85d10591ffe42e87fe8daf212436b4825908e1b5a3fcc8430dad1fde42286d68ae720942b9432f8ff20cba3fac7f7065d1fce3fa832e8f9f1fcc19740df8f9e037a3e8c7d101bd1f363e680de951b12ec8794a898092113a192c43906492a16398912294fb028c895416d814605b20b4c0a302d105be051816e82e3028c0b8446f887611ba233c43b08cd02de05080b6817f028405f478f8e621e3a1cbc2fd072d0e5617e839482d7028c0b544ff887a13fa226c439089903a618080e8864f0bec1934a798e664382324c7330c9111b621d846c88d310ec2344601887e1802225c4390895114e21c845288a310e4228444f8872113a0f4c2ff03d102f605080bc8173028405c44ed814213b22a2c7350a89175e21c85d6936b131c4da4a75852a02a2538c6430ded281e2bc8a0694db10ec2eb4953894e254a534c4c9122d2996241848f0b35297614d912c94ab0a6c1a64a518c3e18b437b4a4d8f0e1ab20f6c1ed01f129260258210947b) (q (ReplayFast.packedGroup 6 0x1b0c42452378ea61e4291ac4c308961134325801108d548ce3639231894a138a917c40b0f2148b627f9164a457178c269522989221f5e3eb85cf0816455a913c1df2437078c0f0921aa44b0d4c0f9922386160904910d1b90fd5399e7338ad6a437090490d8614a43f016c8c080370866020422f84d30272177c3f3881b0e1220f2903c575240d487624c8696a43720b43ed52198932166a90bc5130a3a45a290ac57b02dd484e3978660a2cb1a7434b875522c948460ef826aa41f18a4569520d83be003a229c04f0c62114a3e6c7cd0f9d482e02d918180624602904c1df03f1481e26685d0a40b067c055509b8506426a901c01d013548062c081b8915f180c45751ff850a09a246ac1a911a945e638f9178a3fb064c0e8514f8502453a8fdc14d012d148e2918112a3f328740d680b8a3ef001c03f51f58bee1bda8f9c0430c1e11228f8c0610976029a8f7c54108d125ee01b8445010214044bd51bd8bb615928d3c347037145e61049148a25f05bc8c3816aa15b097410950ab883a267a851c06b1cd5426e47c907389824432825c3570e7540761a382a09f2b3e5407d4fdf8b3e166c38c87550ded3e5600380809de301c4735c43b108910163af840522ad39a620682ec9ccf100c0b74b9397062e3c22c8b929597180c0fd4ab7832e2b3a52ac0ef03f5238e11585fd03d118d630790f8829f44bc7ca814f099618d20a7c14f234e238c31a49a58bce1662482c5670901238e0a789a5008a428c48288e3203924168978f95099a42ac256843521f518d631a8905225641ca482c63503be44bc7ca814f00ca030448280ba934b2adc84d8a55134a18d48958aca940b09445024e6582a205241a64acb829e42b48978f950c6a019483980c104c21b2404e815103be241405b82ed034e10a252acacb0c6926967ef901d0322269455b909b23ba42ac8978f950142399c7358a55215a2bde2ba84ab0bce166c2cf851d0a2625ae3ba916912d5295606c86350076183c8a08449215614042ba85e71de216724d2d12f1f2a13348ee90aa8c6b053c825863514aa011c471c0e10316468231acfdf225e3e540a7806511c6132c82580471cce479c83981810072295421d80a11cd615ec57b809b026a269485684ab093e39a407391eb0c6a45a24d2c14f2096011c8978f9500ca2bdc04d813511c6479c8398181007210ec05086b70cee180c8f589a495ef2bdc0a74a5594aa053c0a6912f1f2a053c825804700ca2aba52ac8e3203a05dc7ef80d9225e3e5421d814f00ca45048bc4a1d8172295405d495f86d20c9a471d0a3029e412c023912f1f2a019455b909b12be28747ef8181225e3e540a7904b23ce41cc01e804700ca399412e809b026a05240a888e30c5647ac734802d04260c0c857842b0202107488ec443148539a68978f95029e019405089a5805e077488148e3829e09742bd8fdf0302011c47191eb1349238e0a7825d008e18bc1938e69237a238a734c02911c539967ef8181225e3e540a7904b23ce41cc01e8435008e01947328e690fce20f4301825d013604d48f591ef0ce210d488e51ef829e011c8978f9500ca097404d8151029215ec8f389a5934a46f68978f951cce39ac0ee81e5069a069c8de51eb80520354109830301f12b7e367866892bf412c8518ab72136257c0a78047225e3e540328a1d84ba2b7a4afd01d02ee3f7c06c91412156064421a91eb225e3e540a791e720e602847338e6b0aea179c50e84ab0b3614742899169215e10ac4af4a1d9fbe00f480e817701b2450485585e70aea06448978f95029e479c839804700ca42b412e809b026a03ec280859d0eca47bc2218a1d0cf947be13d8beaa3db14648b451eba25e3e5425684cd21f642aa8f4c1ad035e0d3252ac40714a9479e0238065018243d28f2c18b01c205ba8f1c49f02de1d841c851e18aea16628a7c193017d3ca6226844f0c3e14522dec6b10ccd118e1a687430cd1103e100802e829f3ca48978f951cce39ac23190a30876132c038846908d6211429685412156103c0b98177030240747ef857b0a3e2b5c0c981a70c8e0d3425e814f0e8615942ed90af0f0e16ea207cf2908c6428c21d912f1f2a01c442290ab099611a429d852d006202847338e6b156e426c2de901d0af6103c56590ad0956127c8b481df2256189c3bd851d0e821c8c83983030d9207d411a86689597183c565440fa25e3e547948463214601c426584690a5a10ec42290ab0b7a407423586471cce39ac825840f215a453c0698a990176069c150440f9e52118c851843b225e3e54038884521562adc84d84bd006210cc7328e69090215a42b5840f0a02147c2248fdf0c0a182c09d80fb020220fc00387e500fe477e1a9830a881f412c8978f951e52118c8518071099611a4296843b108a42ac2de901d0af611ac32385411cce39ac2078fdf031603840258ad7022a069c4c9440f9e52103c55b909b006204ec8ef807f000e03ec2218acaa3bf3ca409d8463214610ec8978f9500e22114855840f156e426c01884bd086612042b585691cca39a456584430c0a182c080883f06a61f9418551dd833215b4447440f9e52103c23190a3087644bc7ca8071108a42ac26584690a5a00c47328e69156e426c21987e7097a20f438486090b7a12040ef826b04ce15a42b583ef23ab24ac40186d6956f) (ReplayFast.packedGroup 6 0x66c05353098bc64322983c14d01394c1638a830c935300444d4530389724b52980c4c300d611aa97fc4c309c94bf686492fb8bc6135a97cc06509d94bde1b38322a5eb0c6c10652f384960794106521f895e487a90ec48724394bc617a83f10ff54bbe10e86418be21902976c603088d4bae25986b509ad260e0518585071a260a933c4bb24cd4ba636384a509cd4b9e02d84b9010228c422f52e5894227a2971c4b309a90c76108820f03ce0c7437b52e188260af25d4c5eb17514b7e28d8b8ca5bb1284225526780c2497c053852d24cd4b6e02a80a725130714944447d894611f296cc4ab093219fc2d052d7898617b427252d580b61182969c75b22ad4b4628092768da718ac34a45438b02150c07384fe8a23108c12982ee8a13144436985089053048c414517d80ea45f28d7c073235d4b3e049837302a54a96967841525494b3e20b9076a59b130c2628544a59706a40b852c98f0e1a9a963c4b524554b16257922aa58712cc91552c190ae1cf295fc3410c914af62f185e121ad4aee2ba84c90b9d253e16e894e825704ac2ad52b980b611cc04049fd809627f410a52b784824ad68c7873ca56714f42ad52b18d9a138a957c2e308554ab6277850aa54f0ff460052a5883a41da94cc181030a3f8a8cfc5f11425303e03884cb08d1302e2db81231035302625884d6980b1e1c3df4c039812302c2218c0e98030dbc2144bab8a9e11a25c1c41703b52c8e39e882d10992c7e0f983b29307260c0b749638966134a228c47709a5085e3bd84511e9a2eac86d87170e321c6c3bf90b516462c7c09a870f042e06145c18fb912c6014c02d90d51532064c0e985df1cd643725d9c01123852eae3bd870f0efe1c5c38c871b16462c7c22882170dbe4a625d4c4c509c9085e09a8f4d17562ea486d821701922aee3668668842f42d40c280c5098e425c20981d10326085c334844b0d6243244e5847305022aec86a4ba99e9a2ea423b92a697573d3425184a721b6432423b8ba9896613543588668842f021411d821720d92e9e2598b918d7a13525c1c05512c74a245c84451963e1dec228814d200511463bd87190e2e2e44387877f0e2e1c643bd871b16462c7c2288135216a1b7c020818712c63ee40328099008e41b418380f90202002c0fd844316d9258e5d38b8288a3023422890c90cd2258c7dc80c301821b3a4b1d0b50cd21ac45d390db018e425c2098962974f19a435884b509aa11c486a90a30cd243743588ba38bbe135a58fc77f0ef642d438d87190e2e4a94088900303062c7c6018ba9180a04ec7a683252192110c6004b1f8efe1dec85a87190e364a94088900303062c7c59187170e1e1b6c37c8307060a41b41078bab1e9a04ec5d18bb30e76301c4298bad2372104c120909704360b045d34c0785ae10aa5d5d0b50222400c183906d008e084c0148bab0af605bc8cf816a975742d481e839506fe301c07a8baaa553212c39d52a788964322952c591253b1c6494e529f801209aa94dc5df24952c7e38c877b0e361dfc85a92a72536400c58f8591253b1c3c2b2529b8e321c6c387929e96471c3c38b87190ef61c6c591929d25363d3294ec7190ef61c6c3bf8b230e1e1c5c952929d20060114089801d23f54a7638c8b230e1e4a7495452ab8976497a954c7190ef61c6c3bf90b516464a9c3878717254a2c7e5818b1901ea2c7a952d29b254a3d32953c173030e044480152a5846a42d495290db018e030c84b8fb908260a0c15a52a5846a42d413090970826425c35e82bca5372e3494d90c8a547016c00752a1896a134a94dd29b253e04ec801529f82224a762c8856496471dec38c871716462e4409a8f4d253700dc11a808500fe11dc239805321b6435425185ed098611ac32984e2972343245c6c4a708952e0e94c90da96471dfc3bd90b50e361c6438b870f0dbe024c94c90db012211448648093029a400c0c18b8d214643742ef8b830b222c7458f844316452e3686a847116da0c1c12e906c97072e0c5c6844317214a6625185ed0ab6139426284c302554a5e0c78110a52b1714949c40b22c14a461a08227085a0b8c04c528f8d861afc83c4c9999324a345f2839b17d14a3664c839d0742326a653c07108d532665f38c99074e329a651d28d197a328c1cd8cb2a51b4a3465383a319354a361cf83a919314a060849280a5173bbc4478f00a51311dc01b8080a50f12d4054528580aa016c6e348bd897e22f2941c12f005d4a063908328a4ff14c436b527d80c212ec056527b896a1352825c701209549e63fe8858a4ef00f42225275895e1352939c055010549c6025810c888f10cc223526f8876428c4228071019149b62598480a4d71b0c26b52698d6e19e2933c1930ba1499622284d30a02176c2ce45a380c211822cec59d090e168a931c4070541025e04b809904463992930c4c709c9497e030845ea4bb016c22f525b8ce209e292cd1b90fed495e04d855108d1495610e82448d3b195c10846958d2a122434e525380fa464a928c5c1150944462c0816c845300bc435822906991d5e37786e3045e44423aac7550eae127a927c011003e0852926c19d026e074a925c47109a5492621c84a7093d491e380873ca48b1d3c4955243879210a2920c071099602ea91fc70506b60ea4463523d8812456a544c4a1151148ee1eb830ca473))) (q (ReplayFast.packedGroup 6 0xfcc922519b8afa466a9dfc4cd035e102405f52f981864be29acc3cb26b14a061b49280a4771c6c91d53bd89221a629ddc7810d294ee6138933389564cca08bc117041d4ede8dc8860a4af12ac13086c9008e3fac315821103ca079c248801f0cc619a492b8648a76b0bd417b826aa34b062c8d253b3825206e28cec60323394ec620e82baa75f1e0485953ad84ba02729d5c19302e14ea60639100813f053404f53a7818e43fa9d2c2f905ee00f40075355808e4d5297ac04b25e94e8e17c82f3274304ec07c491f8316247a96bc413075947ee257847525a9443e25185ed24c143d62558781216606d44d2c575134942ce2bd818d0b412b8e0618ae2a15f128c96b50a9894a1b2c2735079808e43d27cdc4c508f93cbe02280c300ca47ea73bd399014a3cbc73b90af221e42a403584c3214611ac859864720f23e6c902c0c3136a498c97c5079897a4e6483c828b2409443e73b90af014a3cbc88780c31f364e6442e9078a73f0a2c15c510f9cee42bc9cc9079094617b42729261095a443c7cd5399814a3cbc73b90af2627031c366930b8bda13aa850c6490cc539de73b8f9b209e4e8c85080a51e5e11c485490a32166067c947c4b510094686732809a9cf705348d04e77a09e029479793a11cee41e435e84b3273d39de0528f2f018201948278e7b1cee098485a809d214211c4854815102924c4a85ac04921fd413e0528f2f1cf639dc94780150026005c00c80470092413c8508433223242d43f38447095614043018e79216615d485185e7233642a42cc84af0eea1dec37b91690c02127c31d84cd0b463e6a947d30b216a4e8c8509119209e4e647cd84cf014a3cbc73c90b323ce428c83c88cb251d4e6698590b50d6a49ea985cba720f212cc0528f2f09a613549cc86b12246098485490a125da198c31d85a31f36030498553a3814a2684797528f814a3cbc94784d5273e4e868548471134242829cfc4d72733029479785df214642ca9c9c4c9093d44562529114a5b7040c017474d806e20f2052c0a521421d340a784771cf242cc25984d325b6487c9c98f9a9cf312c49be499380ea264a3a6ca751f36131c3a6847c9ceb131c23e48458bda13a23a6c6c70d62029485084331cea39e485a86cd0cee19e483c860b0c0a40b47cd84c7273211cc854843b00e2211423590b30c7612f435384810e9a4e762b4939b907e21643b853998946029485084332732159c2ba8481097a42ca9ccc0a5214242d493b85010d621b3433c87650b32138413d8b52a72f127c4b3c43d12cd25ee029897aa7273bc485451ad827629060ba91ac90ff1ad442440a590fe1ac452090a9014a4dde261847c90ff21fc052939326ee290493790a8a6ef03149bb8f9aa72742cc9c98f9b272b01548d45393814a21fc06290792716413c9c8c23b271f0a1415c538da5be4e1e30190f8814b053c52090a9270242d497580a51f3601c473585df2165029643f8077014a032a91ac4b320471ad426a4fe580224642520c03100b63f940a78475095e497404084d30a5a04d42ed8a409fcb3f9483c805b10fe03147cd9377270d3f9602d9381216a00c491c90af09424e2c827823b00fe43e4301844f009a04ec7f2487fa70200c491a814f271a42a4513904f04fa077c43f826b04ce0dec14092411f3612d402a80a70902003c0c981590ace03540b89022a71b48d40a784752702289c13e8b52a713013c253844ea46b48d48549389209e4e2e31892e4a713128425c805b270242d49c484e70d621b3433b90790c06443c11d82b9089e3e6c140801109d94e2626384c51f364e1e8d490b2a46b12849c084c309ce1b3491a9079270e194c32592e5209e09fc11d8b44a70f130c27293858a8e119a9c1c60308954e0631492dea6ff18a45c65191894e46429bbc077014a032c2629376a6fb177c269537b8d9a11f292fc47324bd4dde05284a30bd24ddc27153798a7a15729bbc5e9094601dc27293758d9a03229b9c6cd09d54dc6250804923214dbe0cf84bf15652b8e03289b5012e4be203ac43b00ea2b8a29fc53f0ba14db63a58770a6d716b441453698e4204244af5335820a4cd29b3c3610e751cfe1b0873ea6cb147c19353638aae04329b0c07d048d4d7e37d873aa6bb1c1c184535b8e020c2a9acc36526af1c6c8a4535584aa08423c6c79d0e8e1e329a9c74b0e0e1dc29a8c28311054d3e25a8acea69b1d1c298934b90ca1dc29a4c73b0ee24d1e421884ca68b1d3c3c6534386ce1c7c1038328a6830ff4214533f81b203fa99ec36b064d4cee0bf837f07614ce614082eca66f219c3ec48eb82ee065c475533581460642999c7810d31227e450889f005d025e2038096a6631544466532f8a3e1572996c3cd08554686022920323414cae15c8359057544b6323912ca6531dfc37b53218aea1314990531b80fa074297ed0c925fa420420e931aa64f08ec15e532580e200ba991c31104b60832990c5e90ba94c7e0d380e123c54c7609d841303b54c6e97e90810d62255a98bc0d324814c261b48322a03b0d0c80e52fd8d9a43043589309217612bc97e53098d9a430421d931700e2211486284b126114c6629e92baa62f1b348608fa3096a1b3486093098d62135c366930921814c560358098a627132c50e531183860eb2987c497005d4c3635892e2a617019404c419b80ba) (q (ReplayFast.packedGroup 6 0x232ea1181d0851310cca55847708e20a247218f1b1e4201c4265846b1cd618ec78f84b31195390e1448e430866391ca2584b109960194235863b11971ad4465544ba1461ad4259948909ad391e8519093290a3022721c289295611c484486b5181211c435a843324da390ca0b90409c87390c7238065155e04d40a68fd3030200f433b94b10cf10a2635e8288a8771c5c31c48cba4da516c97542898512034ca5788caa85312cc35548cb851251dca55847108ee232ca0b8f0c91970a24a55947701a611dc2388c091e7a1334a1d84d7119619dc301942905760af414082350176004400f89a90bce084c1e38b76a87711c423b943a851351dc144944b0966302485184d70bc618d4835544ba9560a24265806508d618eca3b847703d6512c2589412a8b7169c3534e9f8ae23a6e2b7939a85130a24a2d803d28ee52ac2388c09287a4172144d45b28ee52ac0328aaf029a07ac01e847108ee10cc6048e9f1d363fcc25984d724d249b487c870308861814144545b807a51dca1e94b28f8705343e14289a4d21d240c0948b01f6073c09e813705760af4144828728b552ce25994ab28ee169423b943ea9631c0c3a484430c0a03eca45c0db01b2522aa3bd4ab08e211dca3b80d31e7e52be9208071099611ac2598281295b18ec3555477896652b4265806528ed52b6a5584710966135c2f190d4a9572e9c91a84b3290a1352a54c5e321a5529e1b2834ca94b0794a51c1e70c9152862f184d8a1e3011c878549f8e86158aa4ec37f23fd517e038945f2481174e39a87310ba5526e265846aa9331cbc2b1549587f60a829f9c4bd21f50e0e0cc949482f340d40c9891e81bb05e48a093f3070603748ec5497830603eaa4ac17903a149c60149270a92712e42405491904220a24c9c51f1325523e5bc8b9d28fb0ffc8b045178a2e51f2a24c51f289152360258992a91715cc41254898bc64252a43c5390ded521635c9096a90706642dcc56d0b7152060bc947f86fe4fcaa3ec0e3233551ee9788822a8f3079c3005477a82618ec2354c05883a3012a3ac4ef23ae4ab2a39c21300520452a38c41312ad51be08a8029042903b6076800e994f132c653545f8996498c117846a862f012ca2f414b82960c5aa36c3d304252abe0238aaea8d70394017473ba31e1ceaa34c2fb05fe084aa33c6c52761096612c824b069924ae1f7892a8a5f035c03181370a5e0492a32c28115e5518e0f2804728b951860c4816ea8bf0844109831b04f544de1338603001244dca2c545d92b6084aa2dc9e10fb20912a2cc6cf0cc5515e31d9412862f0c5c9385455831a05baa29c18f0b35514620082a0a89f1af4a095425808e0964a12544d8576064c573544b896650faa24c31b252d264e050818b123e038408a81a5034e264aa23d4471b4a11cc74c544788ee11c46ce446f899611ba96bc30725ad5116a2184730c6a416aa1ec60f287a19da9f3c4cd03524f9c0b854438c6a3c3aa20c4b9287f1adc14286790d5a1aac15c82bb26561e3499b9254a87b48241578af2a877178c7a054398d6a3022a1bc2850d5950d686684731e8950ce505891ea8633c742399084a85f04a40728a7ca2ff418c80391dd1f91056625c828523fe440c24086ab2656056400481e10ade1164092917ea85b10742f081d6a8570c0c0804a0f849a283aa14c41d1e81509e2bd85a0a84b0c5c1065423883a436aa10c6b321211ffe3ff87cea83f03840c49270a83b15ec0b6541b8a8e1682a0cc2850d6e12f435554178c1e19da931ca9924c64902a0ac18d02d9504e14286aaa82306342ce540f8a9e2fc2a06d40b0b361dfc503540b8b3e167428e8a06a81306140eb531f8af64c7a8f2c57b23c9501e20b81d6a80b0284032804710d5500e86c8ffd23ba40da207c20b081d4f0e10791cd05dd451e00a9146a2a3014c8a889a8a51b05c418080e722d1382603293c29bdb00740b8417b82e64a346f6817b1c11500624384990d3111be399873500e211ba96cc4ab0d2a4b6434d53ff86fe09aa9ddc27127754f7e255878127be4ee29fec73308dd458e2559162a7f712ac34984990b314ef624193bca7f312e492e53f79dde3c048ee8f42a49f12c487d49fd863627f41078135046a0212164c20f249e0b8416480baa7eb04ec8c0800701f14f5636486d284a7094c9ea51f9899a019406091f8a7e715b40cc8160a1ff0194060804521fd4fc617d82fd07c54fbe18082fd02dd04b6096812924e14fb605c81a514394fae33484eb0ab202729f4c5e31ced4f9e00e80b8a7cb281c8ac53e38f0212940c6857b27c317b42cf52e981864ba29efc4990b3d4f7624384990d3530262ef8c08a63f028448f818b263d4f6e36493baa7b30064016820ca7af133405f53d58622083a9e9c48309221a6a9e8c48d005d4f3e38f9148a79b144c2d053cb8e6a04c41a652138e66484a9e4c5010891293625e8a4ca5d3131c97453c78f0e2d8a9e2c31b041d4f0e06080baa69b1e6c9a6520d80764832453c175114d4f0625e92c8834715b40d14a9f8d6e2a7a92bc26f24ad4e8e01993a2a4bf12ec92f535f8f564d7a959c6fd0e79490e2f592b29fd70d9492145f584de3faa21bc4370be9037e17c80de8fa30be43e8535b86ae4d6a979c04725e51e361f6878c8b4712ec2d1534587e64d128e4c04d2391491e1ab9246a48b) (ReplayFast.packedGroup 6 0x50fe01e85990a021112a1ac7290e561a9aa18c57b031a167aa13c40d03b550860228ae2a83f0c6ca0f541983c610da9a5c065018643c28f0c7410642149439149d5894617b44ea51378316509a847c4a30bd2478262ec293051e284a4c9c1dd27fd25ee00e897a927708ec04246a9a5de1e343544909923e40aa483c37b23c923560c7859c862f062c46a4289846a0c0c107415985120564483908f062e3f5449d8e4f1c9610cc0258ef1211a4fcc4c99010862f0a240ac8907211e24ec0c080710866526c778863b211a12f48ee84812022242478e80d302762a64920819305020c5c0e949099de2423425e80712936191c31d8e4f1c96011c12e91a1034e2afc14094210d55241e1448159210a423c21994931212241c49d8fd5007a42140f58a0528623c74223930327f249dc511805b0c1618fc9568081102605048dc8240920f0a240ac908f210a10cca4989071213393c7258e491c9a0074037806528622424223911924ee3f543058605208614048ed845d28664042502c14d155d241e8478909120e24ee821860f12752426842943124163c72483c28902b2423c842803d008e2abc12e8135120e2424301893ba84219da484d45927623172483c28902b22abc09a81810866524c0c981d103a6241c80881a9211a1784848490783262abc09a825d03d606041448159211e393c725803d0142477406c8571211a057407c80fb035e0c0c3868351073639940a7830b28c6241c29886b3269619ea412cff927e63f020d0c4bd21b105660ac81a10b63034ca2f43178b4e1aba06fc0df104906860d08159051210cc18b9443288a111c93b91190c16181482d8e2b1c5e016c9fc949324d24604277874923b10c5e1448159034224242d886b721f20a1488186030572002400581dd046a24ec18b8ff0927700f409d81812302110c07d45b1851205640d0890908e6111c305803d00b6020493b843309724974240811d2302206c35b82850b621ab2484c1eb0866368c6cf8f3b0972524c87c92690e92182c30286b7050a504ca1f82b9265649542b492588c2b11cc51140ed81da02022dac03d2232020409d8fc888bb012c48441a182b20a24a1a81a1219910062b5883e83433d1402d9181007a441493b930327f220f42f887090c2a45bc418415982b2132c032846b0c76428c14481a108ba10022d4ca0b157d11760ac82890342428c22e893b21f111761428e4721b11006a0c913683b34fcc80341a182b2428c144843321ae12f45028135029a3fec0c0845c82b30564144840103b206841448159080207642d4843304ba4e1c2da54238bc24f4620e81da8b6b169440794590c7616d435b92c8a76306048f54c5d814231743248a7903ca4ec262ec43f03ce00ba2dad4590c76169440786cf219e19a435b94930d4e15442d885b518b93a7e35385a70b6a074a2d4c06505122abc0d0d0f90b4a203c219860f0c16181482d8e2b1c5e1adca4991d121f615a48038841123e3f240c081a1285a419a0ecc15921f210042d2828902b216a44078193026a07640a684330c1e182c302893b20b638ac7178fc9292647440c092690ad220fc0e8885908261dc249dc60304ba516431d9418919706047fe41d98bc210740ec45a9880205640328289155e43e42d2880f032610cc307860b0c0a416c7158e2f0d6e524c8e885691082419c42685e1083a1e1c3e081d906c61cf220cc2fb022506860d0819d0b6a16a435682870f9e106409e81da8a0b12dc87d4401807a056403b82891196100489b84cd12760a04a1e850488030a240ac88cb1d3e01dc0f58401101e50fa9d8d3d112751006266893b270e09740238149029a019405094590e6608bc53c86f10de610fc0f38e65005e0844109840101d209ec1e99110a66f3ac47578e649d3f019403b8aaf226e133449d82810c6a1416282905a9c8f1b049d848cb82b201dc14481931c8e04d40a6927f03a2104c20e88cb101e18d4a1f48cb8512053c0a68065086602840d481af11963fc46fa8df91f8243e4a4992690c16181474f48cb807a01dc87c89070c1e232a483c603008e0974a34825d008e04d4301945923d61ccc73281e504260844017830307a6241c96bc443020149fe0c081771ff206a47e04e479c8e056289bc63520c5391e0328aaf00ee0a2489588cba882416a2b9d27f0615141635b84b90c6a1ab4934932b05761aac15c878d0c7e4cdc1224159851214141448159219a12e40328433236e3fec0c091dd206a15cc465813508bb508c2d2845d03b616a424048cb8af646dc7fd8181155e026c832801502e229f41bd818d25ae053a22ec45d03a515ce144815900ca46dc7fd819303021694723845da57a436a0acc289219a435c266845d119624ec0ac850584ba44da0acc2810512435c2668065219a232c05c84b91d6e3acc01e8433236e3fec0c08a05026a023489591ff04ce41942408751001607740f180fb01f2140c2828303104a084c2f385730c42481c0ac8a790aa216f2502c28900ca2812465c065035240d40bb88cb026a2812465c19311952816557913688bb1334144845d1276281489bd12b20c9281614084b904ba44dc223445d851212e475c8eb50866064c0d681a9035e40d450281770fce111c280860328b218ec2f3845d0a5a157409a88caa89715ec0b84e47a846075a721c1772281))))) (q (q (q (ReplayFast.packedGroup 6 0xe169bb8f78851309b44fe40a9827602a20b0c4b523062b3c0e292a08153021414493f480eb00f491a807502c244647878257070a02a49fb883d0c061abc0f1c26d031a451c53e40a980ea48d405481e3070a2afc79d81611e8610cc282891f1e010e1603a923522323c3c0b083851dde06049fb86af04da06345f54385832601d491a91191e1e095c01e804b2982053c0c294b7088a3c0428080e103160454181838483c701d491a91191e1e095c0b08f431b3e368c054803d08660a0414d84bd0ae23bbc9fb857b23a2120413482670ad220f41bd81e303c2180c30588410e4a05c40b68015031a4ec40a78137027a0df43e747259b42369450582530d5f053c2e8d4bd1e8d15c67a193f304d211764838f00860b47940ecc37b2421058691a80750152133488c8f0f04ae058418280bf03b2111c1818603135209b40a78185070b537c7a3430580ea48d405491191e1e095c6cf8da31b42369401e8193035a06bc0d48f0102ee20f422286030c16181499c814f04da094c9e2820f069a3bbc945830304320364281857102ba03e44208385026e04f43e741d9803e004401e915d04250586054923500ea446478781610502133413380090aea179c77885d11e7614b48e7416185360a046d08da5007a06a48f48f0128b2053c8ae825280eb00f4054844702c248d403a825703b2117455f86050c1649dc88c82ab0866203c24084f1060a060409d918127464fd4042800900b601641a9826b1d2e09043a89258860b49dc219803d101e120427884470c0a182c3019119276a1abc8e883051bf24762182d3f305564f140a7890926061cac18246af807a432c02d8e2e88bb00f4223860b0c0649dc88c843308ba0a042dac8f92301117614082ab276a099c134800903ba07844558081028204e412087db0f2a11747fc84bd090215a4285445d85020aac02593c50422053c160837d1532214440787290e561aba0ecc0a9246a058403a8257007a49dc223860b0c06169426681d9157e02fc008801f00a626a41099181010209b41818139029e0614a6f8e2b219d076691a80a902c207640a782810b4a00f4223860b24ee446415593b504ce09a400481e106fa4604040813910a238ac7788e9683b30a042d28257007a111c305860324ee09b49e2820f04ce0c0c00494b3010204e47788e2b1fe101d612b84470c0607646fa814f032600f493b84470c0a182c88c82ab086616d40d381a5276a4a7c2809119055600f42198075060a1c943958d731bf252349818e9680eb02847578eb11ff2012c070845d069a01bc52e80750c764c0c8654df584ae00f4219826d278a094c8a8820f05f60c0ca598ffd1bf63fe441286b314164f0431d8a5c8b6b06149da93391c220c1481941d9807a111c3019277035216940c986050c1610cc8ef85b50352169412b826d278a07648a8820f24fe44b418193f51bea37e47e094e51fe1477e01e84470c0649dc12b81a90b4a064c305829b03b216d60a781850b6a016c8c08e2f810204e471545b5a6723bc481541d98b4a09b49e28253041e49fc17d830323d24fd46fd4161815248d4a719119007a49dc223860b02c22afc82d805b2302020409c8e2b246a446405494e302c22afc82d805b0b6a10cc48f81d89c57206c9fc4161a23248d47178e2b007a111c302860b24ee02a4155843302c2418c18291191c5e38ac01e84470c0a182c93b8433097a12048e885690dae20fc298880d0a16060409d93f523be02120b0c193223238bc715803d088e181430592770352401c0bb8ef120b6016c30a91810102476c09c816102be0e1400594b910a1539602d94932302476a182c185097a12048e88569108220fc3ed880d0a1604ec8c093f5010a01641828240a9c744647178e2b007a0aac140826904ce0dec00481e10b6a020409c8851070a479480354e184da4bd2a60d2ed27894a7e0c0813b27ea4a7c0e854b98436099aa5bc17f267152ce0c093f4a6730dfc135800b02b902a691a80a929123b72054d23501964ce4a5980a9007a0154041823522320aaca5c82e904da053ca5e94b6a9730aac35894b9296d52cea598fb316a609b4a6054df8eda537620b83b2a9431afca505339819648d499c8f4722323c3c5a982bf04da53745ba5339a46a032ca6f8b5305860afc260933881530aac05454df9f662d4c16186b3170d537620b814ea9b7536c86784731e8d536e23884771e81536635a9066a9af1d94a1f425384da094a95bc361256d535613682e6a9a718e433254d18d6619daa67c67b0f6619daa66c7790efe281c37b85130a76299427f94cb803a11a2a64c5010fcd19d63598674a98f036400754c5863649c2a61c029002e0452a60d4bd029d0f6e17d82fd07b549c693892f4a97f15d49334e6982fe39a2a5ec76d297539a6a2c837f050239a41d754bb8d6619e2054c03d223238ac71780a8a97319e45a9876d04da053aa5bcf471d763afc05453c584da4f1214bc76d0cf102a62608055014e02a414b8080a96b46bc73554b3a2323dea94fc0f507364a7c04054b18d6a19e2a55c6b50ced52262609485852a25baa3bd45b0e2e19a2a31c62f0e36083aa2dc6690cce17dc31c429782360fd414b8850a8b30dfc134533980aa22ac5618235267113a6246848509d151162cc890d8a3a2432a21c07108d151060bb81992859) (ReplayFast.packedGroup 6 0x6145008f6d248639e490f8edea4873ebca3f8f6a9edb12ac8f2891f080636aa500cfa71cf23ea21cac03d107a180c9dd8b53019612ac93b85010aea179c9fd859b0eca1dd40c5839514023db476e92c51dc53db690f8a231ed608d47344a019f4e3eb47b485e314012d4e76b814f243e3e4a449c0cb0d9200f441e86032776224c5a9826f1b72061458e818b03662cdc7b68e79245b06647b54f6d9eda3df4759c37f242136e60a78e791f2d224e21d86c9007a20f430192770a0212ac2ba84c90bce224c5a98db927f521be25585a1162a21bc6dcc687093d36ae9dd8391100e19b43494cc79b8e372437b4909a7fe36e4135450b893216820bcc50b12120984663817924ed2fee2d1927a82f309840338bfb02f246dc03590cc97f700f441e870901d6019c25a92a11cf2066c2f1881b255643541308e2e82f346640bc91f09213142c1308cc700ce3ec42598261007a20f49868603236e198c029806b0c7611847d5450b9b5624242858bfb0a16019c82e8f449bbb134c2f18f4c8a17019c155803d230649dc219805503d649cc41e835f0e12486c00784f301d6142c1af921b102646e4a5c8240921336ac12b8067007a3b8448486cd107a180c331863b08fa12b426192d51f5524260338ee11b56095c7d892770a0239e47da803d107a180c02585e7243e3eac73589092385376601e81609b5737646ee8eb317f71b34033922c922f36a46d584c50bd6138c24392671e7e490c735853d122e1d0c5fd522d9f36477c7a48173031622f47824eb7898a17a42714eb38d9a019c75949178bd6130c48b4eb3807a460c93b883d0e12015407581392352206c95591df08fa062c25684c3156e40ba6eecdd901d6019c01e80cb1bba3d1425a84d324ee177c7a4819b107a1c2440d92ab1e7e2e0629e8b809bbb03ac033803d0866460c02a927724e620f41af870902c204e4832823703de003c6ee84f31d663adc285880d053227826eec4c115853766033803d1efe20f43088609245a1b3401e84451bb2377407591df0316063c7b78f9901ba3e6c7da522d80ce3ec48f4c06725863ee28efc51f23b317b4532847c93bb17a44ee5187a43a48b28a8c7e7088e14043018f54a25b0f0408a505da58e3d320dbd401036d3fce3c084ab0d35322e36490f6990f0a0411a82e69903321c64587a719013d563c092d8870b067c8f8406780ea098403380c70d9a13ac04e855925da2aea033c075070a479c0334eeba7560742033c067246a053ca5e94891f653a5e20181b8870b446403a838501823a5c26385718d9a15c274bc067246a37d2718c181030a3d52717c06b236d38463668df5829e52f48334dbd830a053a663c0c7260d2fae26992a1095e3de220cd1cb02250ec6180841880cf01d403391e7007a20f403a826100ce03043018beb0c1e331c1d8923500ea09840338065018200f47168e31088a140404e809902a2052400a8a1d23f2120c247917f19ff06340b783c52165331e03a90ff00cd0ec6307860300ea098403380c107622fae36693ea876301d4033923521fe09840608e2d1c623f240c0809d17d605440c691f922fd019ea4492ed070a01d412a826d041e0c0c4d483b100ce00f46638181246a2abc5f58135031a03e406c8f6a998f3d6ca508f6087630ec41c24ad783122b5a1c2c07519fe031c33884410d9a0984275809d198e0e126b9c42114792e1e399872f0ccd0e162238385170d33fe88c8cff29123dea67fd11929423e04a6c927a99fb0bec17f820c8a2313340d480b880cf095402380c70d9a4ea49d382ef0a2213ac04e820d00d2019c21082fb069a15643998666998f1564a3b409f818e027a357c83d088a180c28086ae8763095ca604075876223e403a4bfba35e102c2e745a3951a1a842d146af809609b418d818f28dd0ec6663825700ea1b3414483b11ae6111c30186af1b7a0a5422384a312de2fec25684e319fa16443398cfe9b7b128c3668281120e2a344b784ad097e138c2f48f3c8d5f05cc0c2817703023b94775826d0d5d35ce01e883d0c06198c23e863b098a3b8c76f86b327810ec6663825700ea0a2401e8d73107a11143018501278a52240258ed71b7a4794768947f06fe3b7c135908f03ba1d941098303076136f676b837b04d60774109830329be3b8a6dcc37b23ca3b426b9c0750946331c12b8289030a05dca608efb23ca247c201880725a244da663c07511f244641448b899da60a5476984c112dd118e86f846294bb130c273497b923e47948c39136921314f4735855d020a25ea144c07511f20a221c2c67317110a261c2825700ea1b3422386030cc618ec1448a5d121201542d191a923023e6c7f9490984ae111c30186cd0cc618ec01e8cc7030202a41368908998f4c0c7ac4a5d920e01d2144c38500ea29d448384470c06095c93b850105121b34331863b121127f608e881a92134c0c7c994bd1f59241e3669376870b01d43668751070923e63668751818a131c2b8438580ea111c30186cd22320e1402a91a9115608d4331863b0b461d42422c5eb26f11d469bb8f9b20b90e163669119108a1d4402d83848ea300f488c8dbd1b721b3415588ab01021d4409c8b8705820b5c67e8d2104360fa442848458d9a331c3a8d1190d663e02392c2fb294d1abe251857b04ae083c8a3816f07824f822b8c4a31089)) (q (ReplayFast.packedGroup 6 0x1d5e01e8b1316322c9c22486e383e60e3a341c59f0eca0e4433c92bd280511ee0b783c52861106e3588193026a176c94a85590aaa153c3418173031a0e4426b940303aa106c3d7879d1ab232346828d530436110c1238d650fc2192c4058d6708b211ea341c5a10eca0f140b7839189ae19e481a8ffb23ba435a05ac0c100ca098404e90ff23ce110434180b508de132c54c9241288611ac14d8129080e09f41308e6b02a215442a783911cca0c8c3ab86e1245e516c1668783193902d634180c100ca098404c8015013a43fc8f381510292337c14d829d04fa342416680b5017212b4241848f072205c40c8842f1a223522217c6e315290e4617e83910dc639920bdc42f193102d666f80c104c2027414e91e70d0609f468482cd0d6243fc0a883230292019404c8015016a36e44038173194610bc0bd81b523f215d44594ca380ca03042bd8dd8900f09f405088070352064458a480784fa006400a880f036a15ec40381651da6328c0a793e909ad3b4e2cb8755093e1e0c5f8c6dd0cdd201e4038bf11bfb4fa40a74db9a3ce019406085e7101e06d42bd8db902e637660b793ef07221b8c50e4db98af6176c13e84d7029e201c2c881651945201e5f2816f17d2201c1d48bf699bf0304130809d0d06479c0328cdf016d34462ed86b11a22135c6de4d49891e120c53289270b3d344635885db0aaa16843b289111806135c0a78d11082e436a688c6b11c22183c33e4d0998020bba66fd2a704fa0b9264ecca32732053c9f4912519bd1a0e060806504c2026400c809d01421b2464e84cb15324904a218407025239ac2a8854b0a9e06d433484ab0af6127c3418598993b1b240608261013a019464e84ab04c21b245c380c1013a43fc14d829d13f639942ac85570de6300453c82ef0cc61a442ce85990af6064264ec0b7254e0bb2645c18f08664542641c417075d3206900816e97d70f4c0894b1f8a2613fa55dc57514d12a8e251857b108b147c8b3413f86562d32076c03d108a1b240768261027e031c275809d22ba156455d49178bc21e1c6a5413fa91204fa437c26f154505e6257924a827f03b44228179007a457492b82610d9200f49dd8917088a140433491cb027e21bc2ed8559013a36e44b18f7b1f660c1c20b8c9d05ae3422437c6c9277606049fd8b1f0eca2fac73c8fb710de3df209fd2570d924eec1308917007a060422285012146179c9fd8765163e04fc5f5cf7b1f662e0618394dc827f00f40c084450a024fec3b286630c7604fc2f18f811f5a0c1c25784610766001c0e780f8827f04fc5f54b1f829e3dd44379398922f3d6c7a88e791eba179c7b0886f8bc604fe3348c831a92472c0f98d1081db522401e8179108a04fc41e860324ee140425286c9277621bc0768ed70bda242423e818727f63b7c275849119161d9416b82d30bea3b8c3e984170bc23b4c58f8c8081db49dc01e883d0c06211436493bb0a02019c21982ab122e09bc076818726ee17b49738dfd1ef103b607693771f25245e01e883d0c061b24645847c90df1b24767803d24ee14049bb85ed25ce3d6209fd48910de00f441e860324ee140442286c902f2019c21982ab1eb63b746e88dcd2776053c0c380ed1f4e04fc1378dfd1ef504fe25586c919161a543bd891681db1c2402d8a2301da02040ef813e922f1a5c8b4853b2996461a437d48910de4b0c771486f9bb22e04422817910de37645c08181108a09bc48b803d25863e0418393f49bfb077c18380ed00f307d4003807901f121be255803d107a180c93b85010d92322c90e86950d2e1dec48b8497030e032c551886f065616445a68b59060e178c7c04dd982f24b0c7b04b81807a20f4301884516a709c49ed4aa38d92095c31593c327a9245e96180a4908b2114a44806723d24c4c7d8484582f2019c2198b81108a1f9c280905d1e8a1b349bb89171e7e0e147a4484582f22e04033803d08660aac02a8dd9230649dc041883d06be1c245518501026a01546fe8b5323523fd44228ffe9bb301540bc8067230237647fd4b8180ce3d7c770918100a6016c7d58e6b1f6a39e44838fb09547489c076413f827e486a449c0c72615198626184e2872b0dfc0b14179872a224c0bc447f94f219821cac179072a11fc5c084a50d9224248ef847d031e062c24884c30bea452c1c28aa29cd313142f494be954739a47938aa31dfd452e5758f109cd33c9c0bf8efe970329d41ca4b53807a49cc1af80550976497c96a91f1151a1cb408e821d07ea0cbc8d4949088ff0e540bc803d0196457423f86c901d63db45a9814f030a29d47808aa386fe065c0b18aa302b92d4e364803d096a2fec26992770bb6140441e93fb0e121d949f48b53046a49cc73c85e303363d2c7a0881b17012d4e25a84d31bb2178c7348f06940312ac8c485a10eea452a23fc4ab0d9209c40c7878128024b442d0439582f2224c1ca416388fe058a449c03d24ee140441e8603112609843648045029a46dc334801d003e044c8e5826f26a9224e93b8501007a20f430182610d9209c434a8045029a46dc00e811307ae043a1cac17911260e52484c4c50bd648ca449c6c90bda477c91984eb02e6063c0c584ad09861314223860319160b4c331863b1126118496a800912123b5a449cfa91f2651fc7b4439582f21b2401e883d0c064eec4498b53072a) (q (ReplayFast.packedGroup 6 0x35668eb850695b710bc56d93811ab136e64d2919b05c9359e3c38bf89ab312e405a8d531ab135962ed92ea9ab30c147a64d53a956352630192de95b710bc3f0851b016a4dfc7a24a9184e218a49ed487986f6064c8c547e1816a146c5c687d18c062b6a23fc18100760c1c14d8101001614045a48603171910be05a842f1e16414c0908fc6885f11fc2798475097249d40ef842f04cd13ce742806288ff12e405a8f3308bb3ce4182c5e303df1ae426b412188ea482a06fc4732415020e3a1847e80c7018c43c83050142037c041818f024209c43c093f10701048602d8043097210d40ef800f090248440ad837b23ca40d2041c0eb0106053a06ec1210f99020e02d8473008612e421a93b50fce111c308860925aa4fe404080830e5613bc956813903de205c40d800f01ba1f4206fc063060a02d40508da11e8a037c0a783818f02063c13884ab0d924f6c9dc9401277a187431384970b4214648b140df816a3acc22e921080c721e4182806308e6016c06b80df0f0212ac2398435241649dc28090b30fc2209206fc14f03be016c2398435276a48349ff84470fce482c27986110c1237e490893f90702048406f40d7a3023fea031c043097210d405a8f451dde12ac03182710f0212042b393db0c06112428090b30b32179c9fb4063816a06046cf8da3008612e421a814f060e077c9ff921115e612045a481f51e020dec1be8381051e159c308860901ae483414d80ff00c604f454840d781aa036c06b817110821f3c0c9835906be074243cc30521821b2443c84ab0a3e354c2558d4890f30c1486080b51e66016c21a8fe90d9200d474084ab10f2053c9dd93b90f02189c8b4851303be42cca6390249aa7063c9dc87810a1535260a7897b242234461bf902490f3060409d80351d060c1c03f829b020208dc11e800b01b6035c0fd87092186141c20b881703a24bc41d64305860a21e447c8d4890f323e418280b50c1e115403a86770d66536a217c6a125a90c16217830511f2414a182c8f9086a524c2b38435060a42fc2f390c3297a52ec0a7876510f10c169f983052049320e3b68c82885f10bc47c8d111a9302d4787847300cd344605a8d0508e64462682c60f15b719dc3598f46885f23e421745bd8d9a139a217cfe9016a3ccc09d805b20a600fc21a81812926159c03f81ed01aa002c06c902503b22b6ca2a439186c209020a8c71b065503068b48ff2816b479c0608065216a054405a8e27072210bc744439182a202d41c88e8504c21cbc39985bd181105460a880a100ca3414684c439009221aa682c0b51c4a341405a8e811a123a1c217c4cd085d342605a8c090d723a3a682c0c1221d337e721800d249d054687f815099471e041ee4c9d933207cc4d84b858dda1e0a0bdc19102f50a6e01f8183060e03e20ecca95029d05460608065216a0e4414d80b504c205448298fe9085e123c26690bf23ba409404c8015152a053c0c681d902dd2a56a5e90c2885f519470441518182098404e815123f20a6c35a84b3016a019485a82ed89ae30242f190c68537030403290b504c202d41c8842f1fda430497e8181152a027409a81511cca47e414d90c505da177ca13442f84c21b2454a80c100ca0274732829b085d2db601d80391f8d2d2618381fa964f38046ff834c95ff011c67e442f885e02da54ac06501820a7405b83fd05d902d622083910169284e3ba877b0d0e4e5a2afc7350abd202e0c791a2900f063c9ef47e1895615d43c085e7287d1a0e3048a1288f707a457f441b8f0250c205ac0c104c202748f380b500ce00f4220841b05360a7423d86c9170e3994379915d0cd2198c2a88c0f14f111ee04e83bb1cca0bec37086f31c6a18e45c28b4903e62db220dc0c104c2027403280b708361b24217c2e905da09c4953441b816a019c06080650176133425690ff08363fec9be8ffe883711048f38261077602d403380c100ca02ec26684ad2482027409a91010866106c23d842f20ca4a6c834447b8182019405d84cd08f612b405b81511cca282c1fe82ed0d62135486b93f3206911ee7618e791d6910be01e8181107a08cc31d8461000e03e40f98b488837433473c90d0816b110405a8391a5f20a6c06084c72152479c13086cd013a0eec275855913f6153ca2142e58ef24ca205ac0b50182098404e91e7088201940a8814905ca11bc2658a992482510c7358a1d080e15442a581b521ea1b84a2d82c3059a06341ed42e58182098404e80b505ca09c43648b8705d20a6c4fd85590aae12ac3c094010b310b960608261013a05240a880b500ca026400c90ff23ce110405082e505360a7421783bb1cca0bec17e86e10de629e431c866f0cc61ac416182cd07b60f743b2818d0b2e162424f841b099a11c41c8441b8cf23a921c8c80f266e3af42f0839087771cbc39986d90dca534a172c0c104c202740a480b500ca026400a80bb016e120c24784cd05ca10840da841b031a05bc1dd859e883715540c690b3077605ba172c0c1016a019405d84cd091e120c25680b704c202740a48099002a04d487f91e700ee0aac17282ed0d62106c23d817307b206342cc85010aae1a0c238875789ae3024a544683836a102c0c994030d064af48f9917e8d070e440ea87af0f3a358223dc39908f61a0c23887e10b36140494085570ead1f860c081771f7d) (ReplayFast.packedGroup 6 0x6040f1918127ea02147ca80590e1a0d4c91141e39fd204ec7408071099609b412b846b0c86078c0c6902523ba3bc485f41e38996510c23782c9174a176c2a594cd0b39076621981e3070206040ec43819de220920ecc0b5051200c413682570276076435986770c06110ca15820e83c701c426580b5051211ac323846f006209b412b857b031a4fbc0f186030cee19ec22486b30eca14042ce85db11960b265ef826900fa074a134c4cb288601c40c98a99017e0b041658bdf17d201f40e3940f174906860a780b503421742041c53b010506860a781a1006a1004a5e81d99de2500a0d0c14f006a0e0420081a103b201c4265846b029e00dc6de94bd04d21ac432582db059219dc7fe8303088604ec0804269829e52f42198071099611ac323863b288611bc12b8ffd1d7e3af475d813b1de2150486c84bd23a212042b4845d06661d0c8b086690c0619eca0c876f1082213439c851705020b041658269073e32ea28bcabf032607440e9840d0752169c17382091a2d1176505834d053a02fa0d0c035029e095c2008071099611ac2378a992482064c14081d90a2218ec0a78dbd297a117435881a10d55117601b845d0c06193433d84490a0226ac0e881d7026a46f222ec6691d7a1d0c9f64401a97a433a1c0c0b5006a035c144814f016a3fa40188dbd070204ec8c082810012001c55f826b01f2064c1cd81d087030a242da8fe881af0a2485b4063831e168201ac85100c6035c25c80b50702115401a80d700c6100422e86c90972145c36484d30bb6178c40393988a2f02d49618e790a2e364c0db8f348a2f111c3018f6d1e0e3acc78a445d89561b243e64401880202d479b847109723772200c4b9016a408c1c0c47108b90df6238806680c7035c01a8063009602d46d08da50142095c1be8f450d920e04137862b029e3db410889931e010df628f837d029e063c230437d816a17420dbc0a10a2d035e42880350802035c31f837d04e21b24255818f0f0206da1bec0d7080218fc2008035095611d407582ab0fa249d49da91fb06fa1a8457990468fa31b2422a87cd809609bc12b862b0fa217d231fc475246a49d435c90c888c3012c13682570636118227bc48f0b41035e01a840109ee18fc90780d68c7f012c137845504ae1b243158211294a198a27bc401006a1f9c27b85d701ad13de0c7831b04da012c28f825708c3045401492f486fb00c402d84b9086a0df49fc8461144602040ef8af324221cb431f823d0272003c149837f09ee1f32428c5d700691f9e2008035029e175c54a90c086fb016c25c8031276a4b54040872b0c7e04e4428829306fa09a23ebc13528911f46108866b03ca428228bc4cd0aea179c4598252880300dc239805b006a03ac25c8435274a1f9c223870909024b549fc84f101021cac31e92ad02722034200881a89e71334129c5750956147c28b89a50ef625aa06bc4f320a5018e05a8f0f1b4a018a041c0e7163d01d60d480be806b01d401a8455016a094c06b80831e8a036e3e880da8a7312442f385390fad036e05a8eef04ae3d1ca5e814f04da019c05a8d9f1b46083c18186b3030200f433c86770ed21d9c2218605020203fc09b813d0016036c62e82668107095c04140d784a600d412b8075016a11cc02d828901ae09bc437862b0d924f541079147243a1d948e6830305ce0a7405880df09564f6c6d5814f02e24cec7e04253806a01d405a8253144e3cca129c03500ea094c01a80750bb237ec49586030c625344861492b886a17646fd9493030204ec01882572712430c35986770cf20764a5e87030ece09b41078303020203e4278850700160364406826b04ce1ff44954dfb944e43022ecc25704de18ac36493d527b6083c334877b2679094e5138fe883c7094c50581e2810709bc31586c927aa12ac9ed820f28c647342fa832705ce19ac04140758bb200d456d84b908e202d403a8435146a111c3f386b90c06140473c8f4d04ae1ac490980b504de4f54107914728c60bec255916523363d2a2ecc0350bb212e405a8305144e3ce22ecc4752416176451392351fd9176612b826f10de18ac36493d5041e484c17d91cd05ce0a7405885d90c56095c137820f06064f54a3187650d92487490984ab277636ac2fa8fdb251a4cec7de4bed8c6219a201ac0b5006a2fb46fd8fc901be3c3a6fdc0b508e212e456d84d50d723c525f6c035088202d45f680631b4a037c6fd4bed806a2b6c0218471016a01d425c84d509a61ac435c85db0bbe20f43018f4d24ee140405a8ef5016a028425593bb27f61d943ba877b1b5e36cc73b8f4b12ce0c1c99d9211099a15d4783837b093e06a49464adb88e2487a217c4ab083500d6217803515b64e0483292df0c0653448334adb816a2b6c25c83051e292b6e0188bec8bb33eec9bf4035885e2b6c01a85d89bf31e044d24035806a2fb623a84b909a6176c28d92e6858f02fc16380b88bb32b6c2178435094e146c6fc814f0bb237ec6fb92df1522187c22686031ff600546dc88250cf61d9485945d99522060409d851b006a016c21a807f03da2e3406a800b01b2180c0fd80ef0a362e3430184a70c5a187c7008eb51d7240d4503818d216605bc2ec8bec9c0319ec33b87650d6642cc81b4df98a362b2c9bf8ffd297a3fea565c03502760c1c14d800b15962e326ecc0152335)))) (q (q (ReplayFast.packedGroup 6 0x4dfc30194ab164d11fe0b985df03a6075c09d8d91082e36ba154c5b51ca21dbc6f582a91b16477473c8e070fa211fc72b47d186760cfc17e83010372512a3e6c2ff060210ec75442a98552176c2da8e510ede37ac73c84751c8a04ec03b84cf01a606040e98193033e2a646df476f8b6a394425882a90bb600943b7843b0f9a362c3e8886b009a114471e47d18ede16d4728805300e246a46df47cd88760bfc18080451d511dbe722876f1b16106e28f841a8edf16d472884cf0dde0cec198833f05fa01dc8f28e07036a06642168e570f22034c4248b350f4e2d0a3abc58127cd19d60328d088c7f064c2e8c58102e116d62f382a88a2f063423d447f804a01946848e3d08e239148518e51083f1ae4604441b808a05341d842a986760cc4216841b08fe16d471c82fd05f6145c5b98b6f0ba21d2c383863f0552107a31fc6ef06761e748ab8b988ba3133c5cb87811cae394c35f86cf172911fe20d847f0b6b145c5bb447f882e395a23dc57b27dd106e2da8e510bbe11ec267833b067e11fc255841b1c0e06d40bb81990ada2f6c447818f1bd516d623d84cf0aea034c23f89a1214612ac3c08e3d1c8a16642198471299111ee23d85178bc6395a23fc0cf01a605644d08e3c88f738e419d8331084a133c23d8517147e11fc65b451785fa145c50f847f1959145e17d839b193e27fc23fc27f019e5014069447b9c720cec1988425004a133c17e82fb1cae105c6858d19147e0e841d18c0d196e34c42cb85950d221a1c0698589064a3494695849f1c7a110c25684d285131b2412b826f0c564f54107866928c60bec3a186f70eee0c9a0d0c4ab22ca1dec34a41118c4e458a06bc03501ae04440d085d7051202d4164c4b305910a2625984010511117619a8341085100360bb800c8343035c536811100e239ac0d0847a880311dc03341a18d6a12cc26a8305181211dc8634111806a044406b85d7216e10040a7818f0a3e11840d0400da7e600348a043db81c20e34a30431985822afa0ecc45d153104460388e6b01ae29b406b851f03b204440b9818502ee053c18c902508c2505c80343198a3e19e43b2859d0cee180c2bd808323ca0e3417e851f00e2132c237949b0c8e190ca2194330dee153418987228223076423f81110a3e01c4265846f2936191c32194430a8214ec18c854f0a2e52f40a7818f252e0bec189831f05ca0d3437b8a070b420a741c58489157e102c3b1431980e2526c321846f0632053ca5e85168633147c0c78c2516421674a6682e305b60f6a088c51f0316247c2da819303a6075c09a811108de147c8f282fd291a247c0d381a500e2132c338949b0c8e437ca2194330a9a0c4c18c814f28b6105c70886770c1e430a0ecc4cb288601c423586b30d62147c237867103b215342a78ebd0a2e191c0c5948d2866044412f831928b511fe28f85db03b216d426594430a7601c4a4d86430bb6147c237847f1d5e145c14b814f031e0b942ce447f897a178423f45b583161fbc2ce41d98d661ac40ec8517a1b212f423fd0c3206e0bb621990fa83b3147c338818b0b3a11bc28f91e505fa523448f81a70996510c2a0807108d6191c86f94770e8650ca06bc2ed006a035c0ec86b508fe0e06253851b0702269223fc6b509661d5a23dc6b5096602d41828c091e9511761678abe85db076406b8071099611aca21846f016a02842a08d6505d90e0651c8b8c86230b942cc42ed8c860bb2163d41b0b3d076606b87e101ae076496f8ffd0c0653420f1c71f0ded076606b81d9006a060409d81e303b64b7c30194cf219d078e01a81e32196433c25392df0a36269430187650ce9078e2f090ce83b3060409d80d703c612f403884cb08d6191ca21846f1cd6150475781d903a6064c54c80bf058e0a0414e82cf069a2bcc3a18bed20c5076626594430a761504038846b0c8611bc05a80a10bb607620f1c0710996035c235863b2886060409d81e30d560a0455f81930262074c2ed8071099611ac321944308de02d405082ed8a76076621c84a725be146c316864d03b1078e06b813b0d6601c473590d90d66477425392df0a36289c301906708fe38040a741d98aca054c1988a070dee1d542cc40d781ae00d40ec84b3016a078c164c3051e81078e35a84b3016a30241828ef11e95076606b84b3006a078c0ec8289860a42f2134c63b2781078e0ec86b509663bc417641d9816a11dc14440dba92e03e422183a90cf5035e01a80d701b642dc0d0d05b0c1e0b2206dc0b501ae036c7998d051e1d036e05a80d700a2036c0ec8fe9030204ec018843b014201c443584cb08de526c7788643288642fc29d91dd05ca40940c681a11f2a2ebc280854f0b3907660ec8fc90c1e19dc3598ffc83b301c426580b5051211ac321843b0142510c29d85410c8e11ec0d0c46f00e2132c23586430876028443594430a760b942a081810276191c018818d08ba097c13481d303d2176c017859d01aa3f0a06dc43b014201c4265814f01b63fa4829813b0536035401788e308d5036e0a794bd1bea3ff4018813b0c1e0a6c0058b4881af035c05a8f33016a036a06bc1a1006a02d401881d91fe242dc06b813b1fe2060413681e32056036407d8443059319dc35990ce83c70e640f5818d174a50bc0a983110e862f941c78bf483b30684018839903d60aac0ec8fe90276) (q (ReplayFast.packedGroup 6 0xaac19d8331085a029417e82fb28ce2bcc71b878104e60f723e8c091011600ba0bdd0e30ccd029602480a508260aac0bd827506760cc421284cf05fe0bec4978047117a033c3e8815c925f01240528413055605ec19d8331084a133c069815d0d1a2de435e8048917b012420982ff05fa0bec023940513e2285c1d18a530fa31a4485640a580920aac0bd8275099e02943e88e63117a02840328d091cbe11c493a892b8d8a39da45ec85d1b811f4602382ab067a0cec21d87cd280a033c14f93511b8102960248d91014a398c3e88dc110b712d442d40a58092212436280a48fa3012415584cf01a60cf4931417b899e01240bd892f05560cec1988425117a034c6c887d116a122f645e892a925f0aac19e833b019e0a7c4bb8dc092570bfc18080a100ca1f340178d091cc6397c23889a2917b0124023912b1c4505ee267804905560cec198842505fe0bec1808413117a2d444cf80d3019e0194017804502f6201c0588285191d248e21683dc91c712ac0c787810aea168245ec0a1124521d636286c31d991f4620e80a48ba31a4431c447f8826267a154c1751c150a2614481c5037a3032144cbc703822eb20afc1c51779057617e82fb16d62dc41d18b7c81b7366411d8e28811f0e8c135404985520a240ae80490de61bd437086ef01b6057c6638ddb011e24ac93a415f9bb601ac35a8e6b1812374a06dc0491bb635dc2008d531b85023e35f8de080930cec19f80db02aa06c40bb8197096a22f405391f1000e057c2b3847f0092134c07685db134239f45348e868093036c0bb847f096a065c053805323e222f419d833f02aa06c42e880490ba2011c02286f30dc218e43e8808f165a2c4459e82d503222cfc1ec892f0ce62d023e8c6f30dc21744023863905f61f445988b3d10ea2caa3e8c6f30dc21744023863905f61f446218c37186a21d60f988e28fa3174404682db05ae1f4443a92eb125f3a947358ec291c738a47358e3290eb13440e78c588fa3074c2688bb88ba30bfc18085d10fa20b6c169809b026a074c268894b129a00ba3e8c87710ea21aa2e8c931125e21aa23fc0db032e05dc25a80a700a647c445e934f0fa2366206dc0db00c2174423f87e1806211d40b0447f88fe36022e8c0db00c212d405380db10a226842e8447f896a11fc05340db81b61f8470c8d811c1a1004705805523523854465cfe51cd51f8606d84b506760cfc4658d990fc2014c4038e6b03711f8617e83010fc1232e9a7847f8326201a06dc0db08fe201c25a83051c35201e17e8301289511fe19d833f214606e206dc4b5099e0bf41808e0d0146238c8f2857b02e606346f981710072064c0538053000e342473e80ed1cfa398c75280db026a46d4714827d08fd036e06d81d08a47077c20dc03f1691057614482a9100e0cec19f81550362057420d8d7719be374c2ba852308ea371c2f38a688a47106c6bb8cdf1ba615d401886f30dde1b8437a85e714d2331c942920b243e02046da8dc3026a0134291441b883606646e988cb12c6178c6f048cb9256232a20dc41b12d60dfc6e08271187525ae17e8c54883724ac20d8dc6925711c44d08dc28837106c8518db523ba374a0aec17706760cfc0aa81b1096a065c495896b04e222f48f880a7000e05741bf8e6d2146398a4b5c197096a05dc0aa82fd05f6029c029892f12622cb45ea886b008a30ec0c88ca3081a0b8c0eb84d1188916d60c785b49257065c9a7833b067e05540d884cf05fa032c599837f1b2209c459648e386760cfc17e830102d248049f748cba146371a403c2a905120bf418088070af605c40c9928f09660c146f0485188e203b2412c6f30dde1b8437a9489198d201e6db8a7515d63604702839584de0e522e8c2fd0602064c0cb819f1c16174474347e1a352029c31fc63f1b4d11fe33886f30dc20bec0f583070c1e18e4650447b85fe0bec4e2439584aa2bfa144c2a908f60a24267839525be18a406b8ec2872b3bc41ca847f08ea3a7425392df0a36269430186290eca19ec752447f899e11fa1cac4cf08fe1f841ca47e7899e00d226cc04d09b11f8621c80a1009a21ac02984d98062020409a8522872b10e405082ff06020e5426c8df3027646040298007005e013c714829b1cc6133c06b8a911d4913661ca84af2416134c2f18e02872b02d46cc84af10490a2623d82a9016a136414487e1072a2b6c428439585fa0c0474e857525960e523f0c6e91b2637bc9058e7c8dd31ba46c984751cf91ba623b914c8b6b1e049f84289816a10ec05082ff060201c401780510de61bd43748ef105123a1c2da8ec289b311ec15484d90fc239f47788e868fc302d46c984af08ea134c2f18e8e89b30bf48f287e1072b02d440387e710a211dc56d8e0d02ee111c30188cb08a2136435893bb072a398a465c5e31d55214605a8d99095e11c4412d22b1b5d201e200914d00cd1f9e7528adb1b511f863b7843b01420bfc1808071005e012c3f0847705fa479419d833f1de206d47618e331c2a2a6455f82c11916077c9ff8e6c8fc301c405a87d19cd6369a3b7c4cf01ad16d62008da68a470bec180852288f70aa423d85df0962337c05a8d8109a611dc705851b26fe4bac70c447f816a00d46cc447b855202d419e833b06620cfc17e830123ca15ec23d8171031a064c73c847f1afa11dc6f7851b171a) (ReplayFast.packedGroup 6 0x14ec26580a11ce639c4536851b23223f8c5c680150276337c5959021032615ec0b892490ec22942682c92b09aa427c4658401033e4d3a495d0a709aa427c6828f2d08ea482c4954a318a3628c2682c4d51342427a495c4a723923f8a26ac92b1e5a11dc26a921f214d13564958f2d08ee133c26a80ed1cf2331e77884009257133c2278d05214e331c076892a9a0b341485184009a13064c0b54d059cf2331e267844f1f3212d423890a7214646ec2004ca38d7a3022495c4cf089e3e6483b8061096a443226ad077029e05647cc84b508ee24ac26a4ca18d9a23e4076847326ee429a645c6b5285123ae21a9492880310044759075016a52247cb4c5988e22fea475c40111d6053c35e8c5918ba268484e4c5d88e249d262cd0a511d6053c35e84b329123e5c621d457194d30de0e382ba949301ac878461d8c3a0442200c40121623cac475814f186e11dc5244c3791d625ce435814e90df0c1473b440191d6053c4bb88eb029e3cac4378401213a23ac6a9814e90df21bc47580cd1e56053c42490a520ea329c31d84b324d24bac353879b1ced21be6218c3720ea3cac475814f1cde39b4437847508ee429484e86c926fe036c8a285210022004c826897315d6132c7cb486fa0ea21bc0768a49a7024272437c8eb029e4b8c62c8af3209a099c137862b10de095c0ee8a4898b323ac0a782810d4249048fd90a4988723ac0a790b112ee310a0b0c03102c1310e61b8f2b216241d4621909d18ab352433b4c4391d610040a74c379e5630dc475814f1092429481694af1f2d30de47586bd029d300e20e8e7697db12443494baf8a5229f602689f291d729f47cb8baf203e065c4759199214a2fb4795804500d64e9c83a8ab389822aca5f6cbaf203e29f47cb819709822b3a53ed10f018a41d4263847d0d62246c73b48eb975e407c5f68f97032e06cc7f08175032223ac47685ed175e407c0cb84a3111e46642b390a50b3e130c9bb8a7d093d2fb65d78fe1032217b45d7901f02ea03642518bed213a30dc2808c03016a031479590af01be429261bc039098e03ec09d84e501863caa601d07517da42742f68baf203e05d4251859b0ace223c0c989b51e56037c8529377194e192c73b842b083a300a5f6c5ed098e128c28d847d0896167435886890c061d9433e90b097d303142764baf8af6128c2f68baf213a146c22585990c061d949bf867b21612ee625185ed0af6146c2cc844b0e2e10e4051847d0eaa46125d7c5ed175e42942518be916623f8406f8f2b1772128c2f68be916623f845d78bed21492fa65d790a50a3e3f845f48bed898e3e5c06f8f2b10ba4c4c83a4be98a3e3f842f68baf214a128c06f8f2b17731394063907501be3cac061885d1f2d2ebe2bd80a3094639bc736843b0986127c9bb85ed010629f42cc851d22d242c43668e7720ea2eb61428e4694fb1ac43b2867f0cf242c2072c57b14fa03940b74a7d8986128c051843b0af6127c00e80e708d617ec2f68fde81cb130c07284a3014610ec2bd849f175a29f423585fb0bda166c27c8fde94fb00740388a7c975b03946078469003a29f674b8a7c81cb01cc0728469026229f25d2c47124ed2df6a368210802f007c00b809896e325ac1504b6f968235a45b5cb4116d52d0e5b78d6916822d0a5b7c79f0f4e1e6469f4b6b8f6635ba5a0c7b90f462d025a1c79f0f2e34ea5a0c7af1ad92cfe3cb87a11a612cd665c8ceb0f3a33b2599c03d08912cc62bd818b0b352cbe061910e87b716141ed4b2b8302074a548ca9121652c9e3c292ba92df0a0c4b74b218b02028c21d9392963f148492445118bd2514a037c51103521d5c037945101792c160d485d495ff1af425984d6958714049734a9580ca4f5a548c18f01c244b48f24a3982364bc49604a2386164884122430f86aa03d418749c5868a0cec8b249ab9356271469787a71ac127163d287bd1a8126ae3dc87b70f3e34ca4c9c04b063608524bbc6bf1ced25ae05d84070171258e02391c301350966023821106ce096451e946a825f13f409780e892970124740493187fe248e1fc8762917b013c12b847a8953011c2544875896a2b0a435d2c3209d1ba613782570c56083a26cc0a105fe0c0421d932489530bfc17d862b2159113e05a815881b712a4314844e80f3002403c40a58476288a024c4cf067a0cec198833f00920aac05288750142056406d8e8b087219d40698da909b221ac027804d1c6a09945938153047604ec58244d9814a036c43a80490556133c0ac8e8b0cea36a402980711d4a11d490584d91bfd036e02482ab014a133c43a815905fe0bec36180db0dd219d4712804704ba5172374c0490556133c06986c310ea52bc02480db0d861ba445e8a271c5122f606d80492472289c6c340db80921b0c43a82ab099e519445e80d324821ba406d923918120e046d340dba8ca21d402482ab099e22f4069924103d61b0c06d82bd083a3aaa374c04905560294267887502b21ba493a8e7c917b519402481eb0d860aac05284cf10ea056419d833105fa0bec032867518123a1c26680bf032606a470582790cf252dc3b289231cbd19d6050867490eb01241428049014a21d402482ab099e033c19e833b053e02945a5827b067e0aec49888bd0a2e06c2498c049083a3784497c4b509ad22f615d81c7165d029602482850092))) (q (ReplayFast.packedGroup 6 0x10020b4cc8102d13086115823104492f761fc8c0097b30e4437d918f0e7116b65ec85ad184216dc61545ad8b5e16b46114bd997b62f642d58bdc92e71adc35a907c90d711ac2a24583881e4f3a112c10725b50886112822084d325cc838858320de09a4435814e84d309a48878c4e8b07268478b897320e209a42eb8fcf0242053c2c1910f08024e547c1497384d242bc437426998ce0324069826920de25cc628840092e7034c263826920de175c5dc8fcf23ba402a134cf17019225cc239907126ee1ac473b8cc704d2329a633c86f0186313ea448f82989b337c200486f829e12cc437486b88e221aa4b9cc4f20e231344b94c4fa4163f3c03b8c4f006e17b428f92e6989b31347e7803700ee128c2f690af26ee147c93780c916621004653900b1c86001c0408c53826a19442b24c4da302014c7358c4d080131462ba84c517723642627cf1715b6053a626d1b11f064ddc65386b104d239da595c0c5098e4452565ccf719f61ea46804ac384060d9a110c221005d284e3ad878e913712cc182805e83fb179c2ba853d1cd629a495d807322e507de2449218800b07f400281f68dd740e40cf8f6e89e734541cd8d30888b1b6c37586388533319462886a318cd094e2e281b4810f131c04384ec815310ec05440e5852a314c626869f189d02a6261849e80bf039484a844521220a6484180a900be094c845405f80be3f642798f8f2332405c48f819323e113ce22282992106039484a805f1fb2395c44d8e5b09e60562129c89b01ca4254264805f1fb2395c72d8253088a424491a909690471dd433f877b272d1116509908b01ca425441185e90889284e07290951de2208e07290951c46168e0648582888b017c7ec8299210600f47978f2308e62b0c222429980be175c7ec40e58b46422c25e80e52122177c14c8a131e450a6602f8fd910460a62509c05f1fb229b484184512121208e0728cdf2121039672d8e5700be3f642d285a32116039480b8baf210616ee21993f281cb062c07245a380be3f642d190910a3e128c2f68b310a0a405a2d1c5a31e4611d473c45a38bbe12dc4d0924b21050a668d2901680bf017c84189a1053239dc02f90831e46146c5138acb20890a660c0805f2106129c14c90910b4642542ef91dd202e15ec0c689a10a363c8c226813b002a34240e945a38532424402f90830b763c8c465812121150a6614c8583212a16ec14c8f23272a443c7c7429980be420c4d080d300be420c14c85a28b77017c4d090828b4726847914299853201dc73a80c88533017c841851b171a180c35886290cee425a10bc60f2955044625a85a3146902a623b8f2308e2381202fc1810082044479180df0276017c84584472302180c003805527423e3c04284cb03e6411405482171de2425210bc43b1136390c73c9017212215ec25185ed26ee50fc24f86b10d021d9433c90968223044484a805f1cf242445978f8f1c2a46a4030908a8223395c44d8e5b0aea017c85185e721160444848927724ea111c28086b10c06168c7c784cd02b212ac9fd87751426068429c86968223428c8458b2f1cd23e3a02fce110222425402f8e09202d044602f91dd202d017e21980eb1cb2395472b889b1cb615ec7088e23212211c4845843b2146020c84a8c090d621ad484b84ab00be3e3c2658ca7093e17ec8b481110e82147410b866921661c8c12e92f680bf06042ef924d181212c48d4819f00be2cac055813d05321a8c3fd84810b76208c2b485349c472cbc7c78e1521c2422a70cc51d134938562f684a321464c0433090950c761ac425f82950d5538460c084331e4611dc239813b2122422c2f684a3215e1984064926f0d62329c84a863b097a3a7c2404e09a146422c238919921222cbc7c7409d813a02640348e649c0b428c845436786ce4d5a701c36b26c938061fe81b89bff080c8e54dfb898e138a6fac48f09221d8a6b4cc4719e216dc66c4cd78e0220648254c41987e335c62085b719c130fe6b48c3f0b56312a6b4c5ad0b5e336a5a0cb431ad22d0469e4df38bae054a311c4390c46458a5a1c78516852cfe3d18b3e9bbb0e8c9a9452f8c5e4782282c4350a0906760ce852e953f130454f4dab81c2399a23dc04f08f50c3e386830e8b07128c5d440838b06020a6d1c26f27a9367e1b0935e9b0f012475a41f1807e07c20f6c03f03d935f611892909adb028c8f1431da8d20c7268bc01523d5328624c8fde89ab345c6b69077016a3cb426a814f018a131c6be84e70942328484f4d7d89aa053c6b686cd20ed35b626a814f1a2e443c0618f2d0946131c2f682ab014239dc21592a51ada10047788575214e12e402d8d870baa173c0d4852d1afa36462f685d70322254a6c3cd171de2429c2ba84d5029e131c0508d870ea61d6c4ea92491fc6037c84f4d879a2e3bc4853805b097213540a785ed094639cc7389157035e4efc90380110a5a3ca46bed09f08e6117a6b6c5a50bc21e1c51f8d330f1e15e4695c75b093d345e26a814f09463e6468b8d2b08024dbc83b4d2b89aa053c5d48f991a2e41dc937885d214d345e26a814f1a2e1004692c4c50bd64ac268bcf991a2e4e547964d1789aa053c2f684d5029e34160639372925717b49974761847600c4884800900fd135626a909f0ec2268479647619256135484f8d051f323bc420085df181e) (q (ReplayFast.packedGroup 6 0x26f41b4873107fe1cec21682190556464c03b8153020e040c610822919ce1a8464b4739811605349a1422f8ffa219c117429997ea367c5fb422f844a0f2c1cc874f071249149a281550b4a16b414c8c65045e1a7c6314621a48a4d140aa85a50b5908b6382862084530fec11682288dab08941e483cb0aae15642ce41e5808e0792322c0c3089d18861d290ed0e8e32d227bc7050e960d843cb93488917034c22780ce87770ff41fd8bdc8643214c426882f0f2a186436a8506863b1d2c1c49279074907a65ab8b61169e2d640ff81e916c621642d58b3a849732541178ce48443056484041ff8f5a1e6c67841e996c22d3c5af86fb26d906ee24e930e8123126c24a802e811706ec0a681e90af615d42d68495044a0f2c1e4808b0aaa450c0dd84f70ab2092c0488665045e07fc03280be83ff0da411283c7011615641e583c90aaa06ec8a181e9092a092c048866909ee17b42bd85750b5a19941178c2306521be42bc8a850a9e0c9403b8221011a07fc10c8341085a0aac19041ff8e660f1c0ff422186d208941e3808b0ab20f2c1e485550376450c0f484950496024433485ed0af615d42d686650e6615e4542854f1afa07fe3928421063902461b4809104ba08843e88621065107a60dd808b044a0f241da836903d205b42f3825883d3022c2f382250796022c2aa83c90b420f1c0dd832500ee16b42ac854f03d20aac21082610cd21994171873322c207fc39286f904320c865b08b5f16c61e5c1908cd1199235a46718443218d0c8639c9193109630d46368c7918de44d441441e9811616b40dd822507960f242aa84f706d207a4216806507f602fa0f4c4a3011608941e381bb019e16b424283cb079215548a18369029a15642a78c29085a0ca41a083ff0dbe1b7407481e90fa20c760678b5f165a2d5c5b18b4519022d5212cc3fd19823802125c57b0aee03a20ffc369029a30ba0ddc2250116330c1b482fb02a60c6c2ac85ed03fe2b7c17d8369044a022c1e583c90aaa054c081831b15a615642a781bb0bce0ed40ff831f0a16330c2108665077645843928c210c8a125463341ff91b6108416f90e70cbd022e11283c907960da42ce810902a608941e483cb0b3a4a041e380470116079612581e4811708941e483cb0b3a4a040238109078e144c2ab81ff093612542bd857901d2022c18e41ff844a0f241e5859d06d204242ab85130a36152c39d928119860f1c1da82fb0b3e120c24584850912128c2e7876303fe05bc0b6801d0052451c1fe81b908d24d5412c92cf223605647448e851cfe177c5c941ff808e08941e380e903fe0c76190831c83ff1214245808b808e022c0ff4c239352308c05f916c998708941e383c907964f747aa84ab0aaa167a660c0b5085930ee0678089017d30be611832898530974611c9a921e1302e24284970d350e261f88388874b0e949b6473f909e1cfa5eec065016d2eae42c936c971f1bfc3828c329677219c9a24b25a31e2c5e1b0821b048928060a78f2508ea42624bbd1b904890896112842a90fb15ec2cc46d987fa507227bc48309ed199e04986648c431b740f445ad87fa06d2116c3fb045a1c92249c7ad185d0b463d58c2883cb07941084225a6d20894249801b0916126c99a82d105ba0b8c2cd8b870ab230041a08bab13f50b46112936909164cd424d859b044a4da4245933505a2126c1b485a126ae156431042d185b221f2112c2d105b20b341b4822522920c3417181eb05be0aac9b492a70b5a156458a8b5903822cb22d6cb4516962d7c1c88b548b07086c95b439184360e441b086ff2569119639783218e661992112c71f05a20b7c16c82e306d2089498489a920f2054a112c71f26d22e3438a871b0dba1be416882df059a0b641718bdd01d6041c082832123ca4a9c600834107fe07a458a86cd0cca36f4324843b262a490411281fd00a611943338b170802160c23b81771df5160e8d48f908a17122428542d197ba4da417d85830db21c6c38a871f0b5a4c2408289770cd20b741688b1492ef1674334862505ba0b441fe83ff0d2a47642f3854f1b7a2d8c5008b1712ee135258bcb61074a2d3a500ca0119d60e946574a01880239dc4e28c650b6e355a4e2c79719d120a62db88288ccf30ec6608ccd1816330a312d0df0cd116b62c1871f0e2a0c8431092cf0cd1160e1b491490c4a160c31085510ab216b2310c2570cd2199c104822f05d116b69b4830d14ca16748ec92a718021e0c1ff83fb0af2173c2d68c230c4206146fe462197322e3c2db8b3a8b5b2c9459486a3162d160e1b4914904ae4da418689c523b2189416b80cb1402160c2a885ac8b074da41868b8706d20c9c081914905f619a43338621140e166c2428583184201c44fd45ada3b2303c9538c01240e0ffc2d68cf7038233740c284d512ee053a67bc18509aa053c73b93e90d7e317a2d6c5ad006a035c8684a018ab2153c3348667181e300431092be938b0da40a683268c4b0da41938103061a45249b482fb04de12ac312921d0b3630042a784ff138918963128c01068a281c5009130998f18ac3344c8186c2048c2db888897b32f7c5f18bf504362f62614cc330f6e30a2500c54f140131461fe8c5098cf13fc3b186f68e771cc41ff8724847f0d8439d823e845f0fec399822f0e4931460b481b0989f512c0c84c23830a) (ReplayFast.packedGroup 6 0xcf415386f30362130c233846b0022006c1ed866f08f6137405485bf270a374c1d887871b6a04ec5e2447b959611ec03e8bc517821ea45e1447b98fe31ec3d48c7c836335dc6f0812f0d8e0cec377915707760cf41538dc707b6124c2708acb08e6370c084847b047606c2249cd7716ce2d1c03e8b0687eb0fd4249912b1b75124e0979301092644ac714449387b62a32210c21d1445103e37d8b170f2e1f8c42b936687eb0eec105804719fa1a2c30186b1291219dc6ed43db850a0a546df43bb8d62093c1c8c285046a0ae2127d4891b7d04be024812f046a1ac49c78e4a84971a343cb8a52825f0124097423f9b7618d46e1420b808e51a20b6c5f1106e20b430c412f840205b435882fb025e368411d8e2d08f63a0410581590c563af41078273050a053c112c4150575082e6d0902d1b9904be10082251b9a082c0974225a1360802105c4a9225638b2100c0491c9507a6710860f1c7906c613c8c6882db0cf419d83310d9e01247258ebd05420a148958c691c5a09cc213814f082a31ea0b4c8b902cf1e8c458412f889e19d474041099b8611ec6dd4103896a25ba04ec5cb081604c43c886ed0a8902461fa811b13c1022e1a2842c81130224081822507920f2c1b4859d0212054a044c09d03d2031c11283db025e0c6c04581030c060f241e582fb01121cc42ce851b2262140459981811fde3fa47f685e325d5022604e81e9016a0b8c1128421076a0f6c1b4822d011204bc18d808b04021ce408183c9079602440d88c510372059c0738b87041608fc3b1854b0a150246100816d02d213dc048416d82da03a4289859c82db039c0b68585170e082e38f82fb23ea093a0f4c09d01120da411283db0636040c04583c9076a0f2c216834507fe02442ce84fb0db203a2048c20b04020e440488996813b089408186d5078e0f241da83cb073202741ff859d0a9607a204ec369077608941e483db025e0c6c045820b0e720ed417d809d02d20074878409d89ee0272097c225078e0f2458a8369044a0f6c097808b0416080439c81030daa0f1c1e483cb0112092c04882d111e6103a168c4850b3d092e1da822d063607ac1e483cb09f603a436c842d05c6092c2498c2705a23092249c49318661ec4616424b85560f1c1e483cb17b22fda11fcdf50b9d04be1b4822507b60c6c0f5873902061b54045871f078e0f241da83cb05f6143c11680890ab61cd411f83fd07fe10844798391025e13f4888816d0b0a092c96691f510d50e4610582010e3e0bec20781bb0122081a125c089019e30ec55f8a95091a151427e840e847f08b403b83c9085a1c9415582e3043208fc6138c1d17c20e445fe423f878e0f245fa83c907960f1c1258493047e2f7a249c7b70925143e11283c707922c521ddc0b5077610b21edc08b06d205348af424f85f61c9451e8232840f1d8c4b341038116040c9a1814d0116040c1b4820711b6093c1b48103044a022c10388db08424d0c287871f0e4a1b941ed450f844a0f2c1e483c70aaa022c0818659053113de0bb81811bcd0f6e2eb8638874b18ac367431d8872121434c86388533142c999424b971e1bec60f422990960962081c6d5044a0f1c1e483b507960da40818bf517ce2f7c3938361162a08b45f1824b05c62fcc14c82291095092e1168be317ee2fd421683ff17f21e5c117c28500bd08b61fd82cb085908a617a86a307de086c5fc89e10a9e08a45f7812317a9041e1fd82cd0859040e2aa86d5044a0f1c1da83cb07320da4081810719d631dc6778cd319662d8437f82e3085a45ac1fe8cf318921d3c18e410782061b5411283c7045a041c674822f0a9e3362117c6d5044a0f1c1b483b519621d2c1258399074a0ff4117842c874b33c4623838910022074414424ba2d608be1718b5e820f08b40818225078e0ed41b4822f195e31ac0838cb522d60b8c5a74107844a0e643cb8747020d08be1168705020608941e383b507320da43a5824b18e60e9463c8797045e43b442c87fd10ce18821d2d16b05c62d12125c74b0e0a08941cc824b063b0e24400884f04b30d8439e424b844a0f1c1cc836904b213dc1254259844a0f1c1b483ff045210b462282e31659092e6768c4b07fa10b41718b62820f041c876422d8aaa1b5411283c7076a31b46688ca906c21d2c1258cd50f2e08b2125c555044a0ed41e38ca905ea1b54668872707320da439d854f045208646678c3d07e20e2409187fe845b155411283b5078e32a436a8cd10df60e94083c73f10bd040e2aa86d5044a0f1c1da8103020e31b46688ca91b3e1bec3d593470749041e1b4822507320ed41e3810301161c1408383ff0e76153c2168219055608a411687ab045e367c1b08853109a46e43ca884304820e940f58cab22be03ac956422f98d60c7461a422d820e1cec10c87050daa022c11283c7076a0e641b48c751962336417a874b0e5a13bc62383891002200c3ee88110ff221942f787730ce208b48af815303d601dc121422d8e3e03ac18d850f088218e2114c3ff0b8a09643c885ad07b6054a083c6d5044a0f1c1da8399020e33c4351869f0495041e3d5822d10be216442787fd10ce367c63c8c6b0e8e18841c48c3482071ac42aa86d5044a0f1c1da83cb18ee33bc6698cb306c21bfc0818cf30f3e08bc9544103844a0f2c2aa83c719a61b5467786ff137e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x358c3d78d329007129488347ff866e0ccc0dc47f981ee0c221bac39906ea32623eec7dd197a1e5c65d47dd8f461e7467747d199e632fc3d78cf08a532fac087404d809a129c2948a90893715dc24d848f0c391f361b2836d04251e5637286988efb44bc89447778dca09cc605474f84e6264a39fc35719ad1cee2ac809a8e734a5451f4725892e12543b18a5712ce1e5c38a8a4e8deb10ac4cf46f3892e121436486988dcb1ddc3be89668dc31d5449346d9807a1e048ae86928dab04149844675896a5212250c4a10c7f1b3408446218a024e0a035c06b013517be3a583888b97131426f849e8b7f0f3421445198a76303a071c0e30096063c18d8519022915f6262857d093d136625286c70c4e136434c4585893246248f6450f92d606d227dc6c318b9137614a9286812f025c05c44d98eee1bda254cc3b01a5124e18d804b28e511ee37f84ef10810fd638383a90615045e1b58715022e472a1ddc4ef01ea14321cac57f0b9d0cfe38a933c86031c541b58328826704cc94142f1820a0f2438a895e828704740a1423f823a13bc07a85352266050a11eca130fa61a62105c6cd14b908063018b32834711cc07640e58346012410081b101ba0bec072823d1b0e1ba410582f1029e08fc17d86e91c5a0bf48f28eb31c1d0bfe23992d485e3068c11e8d8701ba09c42da81a3009208f46c380dd05f61ba410580e5040206c411fcdf700a2136406f8e94841708f40d1804901ba361c6e682fb0dd2082a11ec0dd11f2039406e812f098603b42398a751b8d03960d1804904020374043833b067e36846d484a5121204246d38d770372067c23e80870de61bbc19e833b0986444c324879101c9068e06e8067047a080406e81a3047e366447c82fd060235dc8cc80611b0246a431f91f0847f11cc41280c5047d068e0d1823c849f1304240423f810e4c2a11ec2010092368406e80d71b9a13045678ab70326201c707420181ba02d41008237809252246e64201840203720d8c9a1036108060438892836306c4198833f1be506c60d880870dea0cfc2f6847d0a364b342ae41b181ba06c428d937f01ae361a0d8c0dd009236846e68055117a38b40d88e0f2332229c74a8a6d1bed06c606580491b420cc419f82fd05f6479428b81531bee053c09d830716110426062910a81bb080406e8e21010e1bcc377833d06760cfc0848d8b008e00943e6812f098a131c72881b91b7e1e441538649033e03920d1c08726ed04260848e3d01ba388404381a3009637ac06f93771c89068e0848e3d010e0bf40d18e4500b611cc25191811bd63adc8f28e510a0a381a0d1c07709b2128c04380c914b9042606e938b1c410376084820101ba394c974824e81bb03740f5925a8213080419e81eb066209946c580dd010e1bcc08484a5034618a411f937f0cd2154c33086488347021c71e93770dde0cec48487911ca2021c379833d0662391432484730cc61a4402f87871aa2353c3d9842d1a45056e5a18b6f1a85042606e81eb04f1037608481df01ba056c6c580491c9612940438a75221636fa0adc0491c964ba41ed826681bb012472580dd0186093a06ec10903d60cf41988d8b04ca06c406e81a31c89037601d81df1ae2021c379833d05e2115421a805b0972192411f8e3d01be49dc30a8237047a12040078af32422117c278815b0526037211fc6290cc506c604386f3067a068c722864908e6198c3148e3c8347021c02493771c95042610081091b7e08fc0d18603151206c20d1c1df1b7e128401d80871d6e175c7288deb03462d24703851704d108fe19e833b02120a7c72981eb0de61b8431c8e3d0c1e0f6c648412f810e11f2084c4a3010e17b46fd407b80f607b2043c0870d9a021c08486c91b0d042604381090d9a035a084c0870d9a01246e68109010e1ac4097820b95d638b2097c39504aa361c4ad820a821301240848dcd14ea3682084c6cd010f04bc3638109010e1ac448d8ecc83d30664054c7870bc23182043c0a9025e021c26f833b067a0a8437786f30cde042426386b10cee180c198833b085a028419f938f046a07a424f85670aea15ec47581b5157e3a7475594411c1907a600c89d928d209e2043c0a906760cf4150812f098e02f437786f30cde028425180870af60cfc11f4109821204bc35886c70cee394a084c12f02121b1c7294109815204bc0848675269607a2084c12f00be180c05486b102120bfc710860f25be38f217fc671098e028437986ef067a0cec19f94690022006414b82690946145c150866f017e127c11fc575036904266c5812f01520cf419882350ca6099465392e51c8a185471e40a9815236fc08481b194ea362a084c3db015236fc260833b025e1ac4377915702123914a5693008213017c93e8a4d03264c8472840a981520eec19e833b025e1ac437986ef0c92194432586c722ae06c46f08ddb047e35dc17f82fb0cf21db46e085171b6e0fd46dd8109042610cc00893f31cd6374a1fac23b264e1e743d78c8c847f082c544823e836318ec358828b09821aaa054c3f5077604bc3588331067e02a40d88de10d8e376c33c87650eda370433b86030cca155c2ac859d031e054a0d8c28507ea04bc358902d1b5e1b1c0d88da881530fd484d80a8836319e415d879d153d02a619d8331085a35dc6f0812f0d8e0cec37791570776) (ReplayFast.packedGroup 6 0x295c315840922b61a4a274c6b1087e0084246843b168e031427680b909d229e494a8b5791521a7c45c4b47887612142468fad1672031c2734b39887612147a08eb7272a434a268c43b168e134459bd4891f59134659b84d118ba134459b84af168e2ce402f8439003200847d287e11e7209848f884d70132071c60382db1495134659b84af168e2ce402f8e770872006401088511d1a3a447d281850fc23ce41c28a8d0336431c5fd84d104c2026c09a85e703b60fa44be4b498e36084a5a3cb371cee061459e842b00be104c44880d3003200842468b470d624b8415d82350502026c05f813523f92d1e59b8b3d00be1af455b4b3d887210ec05a8b45167a00d485e4b3d887600f4a6d883d00ce2cf25a2c021091a0b0c16d80ba967b180c0248b4515b636cc59e4b45892e10fc013848d08763ab489e90d4967b125c21f8027091a44f47a64b37966e00ac21d90cf1f6647c40c98495233240dc0b88061235243642468aab8bce2aaa59cce770556104c21580cf11212cde21c90c31cee061475e8ec100421234584805f02b210ac209889101a62cdc05f819303a204d45578274966f125c21f8027091a0a0415d86b1227a2cb63158274961310ec01a90ce93df10ec8678495005646648f88d09206d1df634b89ef0d3111fe73b842b08fd0eae24a802b12060eac3be8a52960f41842398f14960b43542398f4c95bf1c84195425184a20262569d11d146d2b3e00c8021274d2b2e4cf839b13312b0e0e281c3147d2ade1558e770856104c52549ef8c4e27ba551c891116a0ea444547778c561dda27dc05f02b23eb427d8fb88f2b125c24282710f292a5621f8439087a3a3c74982e4912f0cdc44b46df8dbe2e12544c02b14cb05ac1e1817094bb1664085859e89ff004400a853b09fe123c23445878b0e164489749f78e5e156a4dec1130a52472a4cbc6b7273d25be3a989f6924f0db416f916a91ff279c3d789e291bf5094014814a8fab031401a450d8b021334582414389de050c3ea850c828f333447f814717960dc446f83cf079a0edc1e38d511836347468980f10b921f943fe85ef18b60ff45c5892708590b161fd82c5085923fe46d89271715236e1cc842a8aa30f248c641478ab2154468982f10112155c0a391cd0b39154647f88db190a0d4c4b783710aae10a42a88d450732351c386830922de1fb247fc8db190a0d4c2ac8d4b07f60ff41fc8d0118b6347410d85570aa223fc6a28d4726d61cb4a3d48db8cba353c1b886551a9a265c46d842c932f0fec3508d0092df155c6a280f718362e2c493842b079a3332493c2d7199923fe08d8123179615446a348f387aa2b0a46fcc071715236e16e8b8a919315d42cf48bd8e5a0cbc4108536916f34ac8ab45cb80fa17322e4c35526b903ce07b80f31191171e47888fb03e6245200dd47d05c60ffc60383cd079e43f4216836d06e2172400d85cb0b8e13842b145cba5a6172a00dc01b0026026c47f45cb89c20b442e545c987fe0b8c21683350b92034c067947d05422a5240cc18111bd173638581f3144517261ff8c07079e0f34a3e9157252a17342e482d08b9b1d6c3ae83ff05c610b445b947d0b9a2062422c72b043e024240cc49f0b961a3c36747cd92ce18bc3e647dd8e0203c440c924687d30fa410d835923811f462b2855d0e82521a368c1290b5919f60c58aa28c2f128c42245858c2e1b4430d404380864822128c23504a2194c90293010d6219f42c287d1273e142c7d247d195d63e122c2c585271e5224a0b8f8c8cfb1ac433e9041207e12e42c294851ee519f633e850b20b119f62c2850b0c7f52247c0458580ca19142638b7125f1142e20e82bc897f1f743e8449b8a8a4b342ea44878e6a5262170c48f090e13920fecef103f9093e139869483ef126c7808d851b0206047728173030a3bec127831b03ee3c143c0827307ca0f8c1fc82990d9610b41b6836f24e10a663c0829883ef07dc2eb8efd007a43e477c93c904da0c6c02584a3298608342f691d914ca0b8427241f78a3e07da060c2730181124e3668ef9175a3c1a0fbc603094636146c084930bda477c0fb881d0ca651e2127cee51df6175c77e84a31b0a360477b824f097e183c78286c70f021a4c2c2850a897f175c77e84bf1e0a10dc8ec86b10bda16743b2867c897f1e0428f88bc886f1404599424f9df63bf477b86030c7e3b4401e84330946360c6bf8b330a02277478184bf033e46a48f8800900a63bfc88481fb098611ac1a9870d0c760c2412791d1086e1f942b4883e8c7f128c46d863f1df1236e3018ef71dfa2ccc28088db0c6a3c1246dc781117b17b42ce48118af21d542d0449b83023b940b981851df6204424d8f051da23c1c35f88a78bc624ba24dc811099e032c3c085d71dfa147c2558ed11b0a36042d084950aea06cc781819f16722cdc221849b16790a669998585053120462eb8efd114e20444538781007a12cc93248118f0202846c28d8108e23bfc28f843b099601c423584b30a16204431d8f0704e21ae4a098ef8914f133c78280d702b121ae2bc85a090b31b0c62a484f8d72017a41bc501040120a636384ea903b502ca06851305c9119e39a873308cd2046255849f09363fca300c6c7098648c2293ca5125bd112e25385770af229442258527091e126450386430c02007c23548079ac2)) (q (ReplayFast.packedGroup 6 0x121421c843d21863afc75d8ec11d7a05e4440848b03360e6437289bf0d32302c3018b330e0a0c447fe850311ce192c3a289b30c7a4e6a188c0630872430c0bc888109163b0475e819b0dca302c24b84850d32008432c91b68337017c031847e82f302d47d98061233240dc8d490d913de47c40158495032605c4246818d155502961b682c480c7066c24a84850056018c052850119fd0296031819b092a1214015818d02de0f142cf85ed08ad025e242843f087a0b9485940638622029404b801900c613a40bc84e524ee030c28084d11e0d13a60318311014a025c0cd8497090a40dc2578adb146a11c478386b10db2113a272c0630622029404b801902f22252268c0630622025c01e819b003200ac06f92b91f8a04d429441799c3e386c2398ae31e0d018e031851f02f1115e04b831124ee2e94052819b0876536c2278b0908ad05e604b80630a020c445d28177007a066c242802d00320084246802b02f221cc1e6858d1122227c27281cf14823ff20bcc0970a020c445d280a5033605e405a86450186115e02f82732256419a0bcc0970622140493b8473166605dc052803d03360e64218848d0876536c77a8db31b6236b46d7847d0a3a031406c89670d8e017c07f8745160a1c2c30294931d3649a2031c177014a066c0bc845709a2034c59e806289a3125424291670336125424283d922b1115e1cc8495090a008424680b910e622640c983d907a60f341e18599116a222c448888d0bb61c141a88ddd03a6217c3f488c682f305dc18880a5012e066c24a848508ae0f642cc85db02f217b4031c0630336121421f802b1d823af47fe91dd1b72436222bc495090a168443987810c89018e04b803d06220064015819b0a5204d495c8495090a10fc21e84571b6636bc0314457803200ac0cd814d0a51018e1728062862310ec18884570a3e3fda22bc311033610fc21e843b1d563ab41728497092a121424684570b3e179c86991dd2062260c4864457862214040cd843b1d563ab40528097007a00640c69031148204ec7a080b515c6017c0ac827322564182188c19b087e10f421d8eab1d5a0b9424a8485005642cc2d09031031e3fdc8ee8db921a5071621d8ead1d561254242843f087a176c18840a58876029459b40ef803200848e240a5812e006401081c501da11cc07780a5274e3b8a052c19b090a01848d4919923e2064c0528d25207503be04b819b038a09c4076885104da00f421880210876436c83394db1f66077c30791f304c246dc030800f03f603bc7fe41c580be21740e280970336125c242843b1f6612bc51a847109f61ac436c41c5838a1b1c25d41c5838a017c1518285139d071602f885d012e3ee413c819b005a006401084731dc609745028f61030212ec35886770546180c1428b7d11ed029624a8a88812f10e421d90bd014a064c04b91f11f49025e04b843f087629e40e280970c7600845f4805f0bda10ec21c90bd090a37ec35884b92825071621c90c3167a0712117c4391d263a3c242843f0bb620720e2c05f087610e485e90c3095e025c31d944e814b025c0cd8439087610fc010848d038a0f0c0528439005612540b890290876466485e41c5812e066c2768439092a10fc010848d005610ec0b588ed2052065c052cfa514f202fa04bc19b09da10e421d90bd092a008424680a509a2017c2748fa50fae40a404b887312321f5422b822f017e23b40cc90c7038a24a42ea869f0bb6247427084d72185071620485c1122607140e388bb21fa240a117c919087602c404e88f70d4a24a204bc43909a2017c0cd84e91f4a0294749843b217a3a3c1cc8485003210f4010848d07b20f4c1e1856d111e1164117890f0162025c44e8f39026211d42a28ba92185243e21c8e931d1e125c24a843b138e274c04e876312ce1d04895838f13c508be268822e911f15b421c84d100be13a47d288a901620a144ed456d833610e405284d100be13a47d287d70ada243c0cd83cd087240a401c888f0a0216345208ac3128e073c49e488f88723a4c7478485087e00ac6dc456d833610e405284d100be13a47d287d72052431c2b68199111e243e0c78fee8faf066c24a802b14ca10e40cd84ed087642f421e81a9034a15140c687d59232116448744ed88723a4c747848502ee060427690291fde259c54a852b216513b621c8497090a12340b98177130640a2052c4390336134402f80a5219209cc8959058814b10e40528f3909a2017c749843b217a3a3c00c86b709d23e9493a8ae3218513a621c843b10ba42f2052c43909a2017c21d90bd033600c402d80a52302020482c87d71fdd134621c843b217a066c242848d04da41645758fa5006a1f542de419b89a2066c35884bb891a11f20cdc4e909a22adc02f84ed168e22b460382d30582031c525898513be2d64274805f034636c46d68ee30976066c1f44b5988723e9479c91f1272a071c86385eb15712d1e36684d0956f2adc15584d10d8e09ea274c4d11cee0084246843b030a13a45a3805f0856104c970889105760a04519828b1f5a030c05f8f4103264c6a5a3c4ed0d9a2d1a276c0c5168a22b2274c43b166e134421d8e7709d210ac02f84131122030c7a0843f087613b44e682af0d4225b45238227844e1922276c43b0d6e43543588497090a10fc1408a79056a291c11d869f20c2) (q (ReplayFast.packedGroup 6 0x22344c288f507f61a8c4b048f5812e10b2447c88d107a025c1ff8427079e2572446c83d012e0ce419888618dca10aa422c68d12b920f604b8063087e10ec4c6883d13121e5c3d6899112fa0ffc8ab92950ebe24b44b482f522d60cd41a7836f06ca192445f89651302491c42588450542258241ec063012e22344c68671092e1214328865706e2260434d897f0be21c0c309882f10c2223c8bb81271079223e1cc83b712d21d2c3b9488d931a26143d587991312250c4c84827911a209c4c6488d930a0db452548698f5e1ed455e486391c21ebc466485f8812263a41ec9610d4a2642413c7ab1311200e19a911e8faf26343ce89908fab1cc43bec75312cd0fd61a883f48eef22d445887af11211dc65358a6f0f2e29ca379c8ff139917d623f898c89cf196c10644e593be278c3d589e685230a44572447f92da1ebc4c4429195c21ebc523428d946629ac3d78a6e812f125c36493b9012d026610b8af515da1e8c52540978d92018c21c809701320ce41a2872f0e623a1435c8af515da1e8c2148a4a823f0b5c4564099812e018c04c8439092e12144a5843f004e123489d8439029e10ec84c84af092e12142fa90470d921a4c301811f14021394273411f83be00ec21c843b2132398472e82ab086201dc05a8f9100c2442400781fb151a47c408f8353051a0a448e040ef892e121423f40998872025c2468485129610fc24b8027227610e404b894b0d92125c24285f500c610f434c86930c4e239c379832b013203bc32d864d0ada1ddc24a84850e86154c2d0877103211dde24a84850b3e06443a18771954600b4010848d01960b0405f823314151cfe24a84850db102660318495090a006401082610132179404d86d98aae1b6204cc2610032008416b80988de70084294806301de125424280190056147c4de86d98ab216622b6c497092a0dc4498842881df03bc2b685e583362bc457687af149515b6010848d057e0b5c05d40ef819603bc456452984c246da274c4e9157a2b043d58ab889f7249448e84ed8f562482274c4e915e21edc57c44e98f621eb457644e794be29bc3d88a6689cb176c26944d994e629bc3cc8a6689a3085c57a87a315d9124e4ff87a9142911fe21f8027091a44ea10bc2170f4e1ee457e445788ae1e9c3d98b0088af2bd43ce8af0862301f446e421794ae1e7c52741c580fa23920cdc19b14a61eac527419b8f721ecc57c41118f722af2077c8b10f5622d204bc6c90975018e24b8485087e10e4013848d00c604440e28e8f1d26432404b86c90ef9025e21c81c5012e3ce408890c91d263a3c0778063092e12140cd86e50d321ac442486c72185071608880ef012e018c016843b038a3d34582920b2006085c02f819b220a0e64836899325ea0c6c32d89f50e7e29aa10bc2170876025c08881c5160a03bc18880ed0d9a00d2188c111038a03bc21d8097160a3d34905900300c600b402f819b220a41b44c9865925e9071604b8063038a00f4077809700c6125c242843f087a10ec34b8603042e20f423994db1b6636bc26c819a842f03bc10b84cf04a311c4117c03501d9085e03180ef042e11cc4d14217890a03bc04b8f4702123b8c03091a91d6e3d2a0e2c6c90d8e05e606988808223018c4d180ef012e10e40bc8f390222123423a937b218505e60888097091a10ec033937b29b5044602f80ef012e018c2428439086222040698111099e066c1cc90f9097613844d6949324d21d243b287030ee2218ca18882720524fcc2f24111812e018c02f88810192034c088819b270e025c07784731b5e36cc21d803d00c6121421f802d003210f44d8860f08862c1c4c982151dea0c0c0c080ff1cea17b4172943101b2124a088c063134503be21d8439217a00f40318497090a03bc02f811100ce20f48ce90d4822310ec21c90bd00c62204077805f012e536c36680c516723eb2077c43b0556066c7568eab012e018c24b843f087a220406980ef21aa136440140ef8876025c7a08439217a0aac0cd803d00c600b400c90f90c06183c8308993042a3fdc181818102764b5c9fa4097887210ec08890bd007a025c02f80ef20c205e4a1e90d482f310ec0888439217a025c02f819b1d5a3aac0318497090a1b9434c869b0c062ccc28086c7219e071457f40ef8876044404b819b1d5a3aac077877721a903be031809700be00b400c825d270e084204bc43b022210e485e803d1d5a3aac031802d003202d411780ef04c204d40a68ff7030205e48309355041a180c317830312be112407c850101b2025c81841798876044421c90bd02f208bc86a8217219d08be03180c7110105e621d8111091a1214755843f092e3ab4013913b00c61bca088c111159e08bc08892e902f108be0888179090a10e400c8021091a030c9a5825109cd05e602f806305460a144ca4111845e05e42578495087212340158111033602d47d280612352466405390c72052064c0b885e7154e2512117c02b101605e42578049090a10fc21c8019004200ac0888e931fde00e418886b109ae302411790c7031a36e48148501233229047d28135039e02d404d886900bd0c460bc84390222018c24b9333219226dc276806308721b0c02f80b51f4a4664814818d11e904460bc8063092e12142388c5d0d62044422386030d2e113c0768fb90d86017a0bcc063092e) (ReplayFast.packedGroup 6 0xc44605903f04e610ac04b8439032a121418884970d261b1c83e86b1087641ec08280ad0ce2290c2c288330fc62124121c249065a090a188c439012e390471e80ee832b10e404b8e411c7a04140ca86e50d221bd20cac439012e38f4720843d11ce10ec83d8105015a018c188819514a6136436386570c9641f4527829108ea1bec10e919289b3294c03185e5149619343d88a4708b728fc208c4590a9a28ea0cac439012e125c24a8485005610ac2088699265a0edc0b78763201a0ffc0bb842d123a0dc40ca4411812e02b411a8439087641ec24b849500320084363907d08ea3c6404d836f21fa45ac491431186221a2c4d1431180c6041404b8439146638f4720843d11ce125c242869914ce13641ff893f03290a0e0b781772019065604b8063092e121421c848d08564cb44c1900d02ee13b4492412594ce195c14641058872025c3ef843b20f60a0c0318497090a041434986b10d8e41f425c92fa820b018c21c80970fbe104420b906f1c7e390471d843b20f638f414180ad06b2103411a8019087a008447383110d8e195c325907d051a0a4423a821d08b2116c78c8247020a026c8db87d9071a04d47e889e1201a03640ca81248623025c21c87df050602b411a8063003200843eb809b1e3207143d9831114cd07160e28a6e8faf018c141840d0e7e1792082c6270c560064010868b01360f741f08369020a0ca23bec6fd16021ea456046fd8f6a1e7456244d190d22be43dd8ac085630a844ec4283812e018c21c828305621b9420e8e3c85631074720424d887209343728e411b2a08ec7134283812e018c21c86fd121e025c0318497090a10fc21c8027091a105441e424d9c7a364c11d8e24833700b400c862b042502b604b806308721234126819b0fae02b414185532466252c446428389a21cbc158828312ea197432a8a8714b22a0c3de845914f6153453b44d18e1e1cbc01682fb0dca259c8e587530c56134408b89910d1a1e9c4c244d19bfe223a141c72f05621d0c38784390506197432a888f09a21bf44b38753082e41bc35d8af514ce2b743d484591572153455046fd9c7a105472f44d1844610e437282730676252c132829fa5d20a7a158c439087639f4372877c85071cbc21c801900562594158897d0ab222fc08980f5050610547e842b18f5248f44c8428388723f6c6f786e4842f0e6c07a8fda815b066c126923d05621f5c0cd824d015a19c40318495090a10fc013848d0876085c141808714f213445708a6b104610e421d87351cfe116455244d186ba1e8c56c8ae90dfa17c459186128507125c242869705062bb2158c7d7033602b4031868909a2066c1268439087a1cc42048753246e0ac447347d7815a1f5c4cf436386c64aca3ebc0ad12da066c031868d14961f5c10b8a570caa217e34f8a468faf02b40cd896d11e627c43488a430e160934338843f087210ec39890e308121d4c52392370be2184c416884d248e293c3878967056324244a5419b849a02b43388063056223d44a285e50cb2194c14682910336293c1258a4314a60d9c54e87030be21eb449e85a50c2628fc41585c1226a28ec22c81230a6d066e03180ad056225140cd88f50fae0a0c422cafd0f3a2be23ebc097049a217c158477d887210ec83d841521310ac612680ad0ce2018c21f843b12da26342fa87d70f661ed4871898512fa260432b9295153a25c44bf892d0b4a170438185f112f2184c22c8123105644d429b424d815a025c031843900421234126896d12c20ac44c687d70f6a25f494a89688563018c04b80ad049a25b44d9872f12c210e43878845130a1e9c15889911c7a1df2422c24d108926ce4b0896d0872008424685f513121eec3d1897d132243bc4b4c0bf1261223639780ee8497293c10b8a570496292a141c7af0f462c043468af4849b02b4031824d0506273444689450de52236031888d13d61cc4372833b22b522363d387a313be19744f14283849a02b404b8063087225a4141888d0e5e1b941428e3c8507025c21c8021091a1cc44c986e5017e38f41418dc2911b085c4d9888d149526ce10b89b30f462bb434689ba93672bd434689c29327102c8ad4969815a025c0318439004212344a28931017e0d9c39c8af90f761e8c560929516011ce603188690f5e1e7494a8afc86cf018c5298a4f0f2e1eb439c8a56849b02b404b8063049a0d9a4a2c497090a197432d869292630a541428f84911b295c32986a5148d1f7e20e806286cf10e4010848d04ea223c47a899f13760d9c3dd87a30f7226b44e18aa721de266c05f8acb20de4e7c7c84777868a44ea126c0ad012e018c3bb87df049920f6720913a849b093421c883d111a246620b890f883a41ba446ca4b139a1a84523483d887e10ec32447df84ba1b1c34687df019a22023efc021091a1f7a3bbc25d0c56125c2428021091a1a4c363865d0eee1f7e06980ba8eef03343bb42b7916a1ebc45840ad812e10ac41e888d11ea103404b8063087209cc056903f0d760a1415b40ad805620f444688f5076e12541e6816f06da025c21c8021091a10ec895907b201a243c0568f850fbe02fa056c4b900c20a5405689c902ae23da487c3fb131d23d624b84850d321964605488d907a0db404b888d0859223e24b84850cba196c34b488d812e0d1419d8860907b20f4422888f1322)))) (q (q (ReplayFast.packedGroup 6 0x26dc24d824b0176047a2c2c02d00321c5c5a444e584ae4f6224dc09700c610e41f880bb0975103e75b947c87e31acc35c90c08773154c2d0424b8176018c24a8439003200ac21583b9265a0f1c1db83cf02de0fc4216837106de092a1f8c439004212341fd83ff07fa02fc49889df13d61e644f343b9817610fc21c8021091a10ec1dc842d06820fec1ff83fd017e24c432489df13d61a7c4ed43b9885602ec031833906620dc40ca832d937e0a7e4dd87ab136d0936490812792a206f447040bb849a10e40318495003200ac0cd842b0176041c1b78365053e4cb41db83cf02de043440c892512421e5c494801b024d0a7e05d810706da0ce43eb8097049a066c215808700c610e40168019264626ec0ca89bf0f2e270c141d121088a19920cac43f087a0b9205dc097049a066c2158087087e10f4010848d032a02ec05f83fd085a0ce419a836d050626ec14f82e5137d0a7e0438063003200843d689ad09c2468406942838672021c24b8495005a00641db83cf00361d8c3e68278832b09340cd842b00c612540158195265a0f1c1db83cf02de049c067801b09c20ef20cdc2d903350936126828305b22202141c24d00420dc4083848d0176197432b8097087200b400c842b126244e44ca424d86e2041c3288097092a10e421e8021091a10ec171889722d610b41fe86cf017e138449885d50936273c49a89eb13b6275c4e985af08b242e20cdc2e31101065621c819a824f10e400c802b116222d44398797103222e4086836f22d504162e28792815b32744ae4097812e06541518195065a09340938105015a025c03184391262271c4f389e305e60d4c38087970f5a27ac4eb83ff22ae51f42e092950ebe274c49a89c902460fc42168727087e10ec19a864913b608743f84195865a0a7c12681950d8e021c08280ad046a025c21c8019087a00840158283076e0fe41dc8c0b085a0ce41b788e7021a026c1c6881901a62c52141c195020a025c14183fb13a2041a141c02b092a0a7c082824d092e121404b8195010e049c1968063015a1394141869b079a05bc363823508720064010848d017e02ec1fe929521fa034c08680771032171c492892111ee103c4944283892e125421e8021091a0a0c2168339066a239c150876309db4a5405f44e58d8e08d400c8021091a0ef41ff916b066a0dbc15080bb0136034a1dec3bd09ca2b143cb8ac089cb1e843d68b00877b2be457e879b15790cb614f824d032a021c0828097078e0d94605828308590a7e19681048507125c24a843d068a0ffc1fc876311cd09360ca8087020a02b411a8495090a10e4013848d0d1a1a242c29359193a389c4114127832a021c08280970e5e2184093419b92622652093c1950e5e021c093874112cd049e0ca81050cae125c242869b06e2025c24a824d024d06560828097032a0dc42768497090a066c3498627032a04143978699012e259c141812786e2125c24a81271246109a141c371092e0a7a126c3b70505065624b848503361a4c3138105032a025c031843d049a17bc1de84e511cd0ef61de842a8bdf041404b84ed867610b2272c34506920a8414284e4877b125c2428699053f0edc24a8283a2d61d8a126c497090a1a64082809700c610e400c848d00560ce4198836f06ca259c21583cd1306092e086881909f5066e0cd89b7032a1aec031419b820a025c1e7842a820b0654082806309da02b4082819b149e0d8439380630dea092c04b86710d1a1a2c5298a4306ce1eb437d893d147e09343eb9121153a291c3af85c1043a17c450b8a3b0c260bd4141424d8872008424689691399066e0cd86f504e60e6408280ad0ce2018c21d872f049a021c346868b0d8e19445298a431466291c10e85f1053e1c0c30989f110560ef41e98725130e1ff450b890325de17bc22c87f5927a027451d429f887210ec1a9870703e64144829847514450936397819b0dea09cc0ca8105015a025c21c8a4b055e27343fa86e5049a0cec19e829f12951fd60828a4b03361bd41398195015a08d40318497090a10e400c80210876294c34987b1146628fc26c855920a2026c11d8f308deb04144cf419b820a066c4cf4585805a0064809419b812e066c13a428387e220bc09187f48337041437a8a53033602b404b867100c6125c24281eb0412290c349858510661f8c41e89cd11220a0c52787ad162e28fc03b886989c2034a141c4970dea12140cd82090d261944141483d8fae0a0e082819b0412290c05681eb0ce216144158987148e4bbc416884d10661f8c37a8a530e06125c24286930d8e0a0c41e884984b2293a41eca3308ea116492a8a3b06be4cc2141c1eb0ce204140cd820914861614418881505061c5419f8e0301d6142451b42838dea04140318495087200ac1258367154e05c41418a168faf10fc21d8a788deb065408280630d1a13b635d8a4a833702b411a819b012e09d2188ca33119a136404d807d1e610a0e688814e8493055c80c4195820a02b411a809700c6125c2428439032a0c4460586930d621b1c83e824903d613b45298a4303e627c414191cb149e0d9c3d68439087610fc010848d125e3e1405f8a790cc90a0e21c849500560ef41e98283120513b61248439012e06541888c0b015a08d424a802b065a0f1c1e683b70506171a196c0970855092621c8097032a) (q (ReplayFast.packedGroup 6 0x1cfc46788e514560e6c463443180c61c945604243862209fc10b806308b611ec031809708724bf43b6831104fe085c1218999238e222a121c703087210c421d81f320a2411c1fa818f031a1fac7e3900516da20bc8dc841d01b2186412185f3254511ee38187b50f66282455c854d03e6163455083f5150e13bc3e3445b86221c0c13f80630f6a1ecc10b845b14122ae42a6858d15422a1c2778507102e14c491f855911b9116e188870304fe018c3da8217012e10e497e87670cba25944be82f30b1a15344ba89790e5a13bc283880d102e20fc298860707e90c4613f82170176025c0318439003200ac21d845b062211ec1dd8ad5140625fc3d987b5159a2ac4329858d0a9a2b242ac8a7f14c22a6c46c81130d3d11ee2f285f50cb22b543d78ad088b710fc21c859108b650ec23ccab10f762b4222dc43f087a1cbc1dd8ab10f7a1ea4566861315b10c4613f8217012e018c1888ad514061ecc3d787b50e0e2b345688ab10b1a153453f8a9b09de229428391c7102e327429883f4862302ec04b80630776179418883c39376471c458431180c6025c13f83bb0f5e208c4df427f8176025c0318495090a10fc21c831104fe18e41dd87170e3e1c745198a4f14a617944f885990f2e1eb497e86590c96491c52b8a4710a623b440492eb08f109fe18882170176025c031843f087a290c1e1808708b6294c2c88a3f08f625b432e8a4f0f42295c39882e5133e0b5413f447b8176290c22d8a5308720f0c0438311042e10fc21e847b07b210441728c9d1c4d11ee05d821708b6294c2ca8a370e12164451f831108f627c40f9861b0c5e293a30dc439062202ec22d8a53042e164451f847b13e207cc82380970e1e1e0c3ac8a1704fa2b2a23dc0bb012e018c38d91cb0f06293c3a987a114ad116e04b843907864bf418882170176018c21d87030eda1d9c4cf861b149e1c9c3cb87ad14ae28fc2c68a370dea25b41418361139a086c22d90471cba181c0f989f10daa233439e884b109a024423d87f488b710e421d845a8deb0c4404b867385aa09e230dc0bb012e10e41e192fd00c61db418882170c3619744b6461b887210ec30d845b91e6116c828461b8872411c8e581f313e1116e21c899f031a23cc80291991eee2d1413c43c38622085c05d809700c610e421d8a4b0786294c2f286732176415c22d896d03e627c437a899e88b702ec22d80628787164451f87a50f6e295c527896f07b2267a188c217005a006418883c30f8a186c1eb83d904291f1610b831107860e6405d8a43082227c438587c5111e293a208c3d3133d0f0e05d8311148607ac10b809700c610e41e18a530e06186c97e876d133e104452787ad147e163451b87c5040625b419082588f8b290c0f5802d003227c4109935b0ca61fac523882f0ee717c430c44118786186c1888495090a00b400c84110b321c4c7018860882310e421d806301760f0c52980970c364bf43b690990ca2291c2088a328c3702ec1888a4314a61c0c0f5821700c6292c2f287b10ce628fc2a6858d147628dc277861b0f8a20c21e1c311042e02ec04b80630b22165451f8a370786292c3d287b714ae25bc527462f8642491a1e1c0bb14861c240f5809700c60f0c52787a114ae0c843a992470f061c6c4f843c394861c240f5802d003219743288213148e0cfc2f880eb0c32474c2844311842e02ec04b806307860c442c887170f0628fc3a98a570f4a1e845258657149d0c4605d806308720064010843b0c5e179432d873f062225b2317c0bb14a6025c031843f087210f421d92fd0eda1da484c8e610c5e28cc32c86570c9625b45278a470f2e1eb41b0821d08b2295c51f8a3b119e02742a788bb142d0f0e0f5821701760e6447a83d907a60f0c136820514a627c450b896d0e0e1d2c1a9830b21ca14c442688650ee623ec447884891f702ec03184390876292c3608a3309b241ea47ac0bb133d116e32e86551496291c51987b108b523ce0f9899f07a627c2476c0bb012e10e421e843b0c7611643328a3b088a1f2a45dc93d14722332447c02d0032195c32e8b7c90c31974109483d88b2153454d428388721f5c141482b8042123494a80b89047018c05d85e5012e471c45a47f18bca0f4c20e841704d21f3616d88b48deb0f4c8e5469f81ea11647f343bb887e10e434f430f80c610fc21c8019087a008418782090cb61c44508898d0cae115c57888cf0f7a0acc5158ac1073615640e2809b1e4a09b478c430f83d600b400c8ad50dea2844109870b0f9a2b042a98a8f0ab2239418787ed102a15341dd8aa88f9b018c392c7bd0cba2bc237ac3d304060cfc982898d01d6042c4728359151e1c2437a81cf15811bd6472854d038a050c554469f8e2218e22f7c43f087218e432d93d8842f02ec4818063092a10fc21c843d0042123401585ef042e24843dd87a30f72244c494891d0e6248f48778753010e02fc0b588ed05ca259c1c9871b11fa23ec1cd9019032e3e4210bc0bb120617bc04b8063087e10f4397821712261ef43d4891d1252184e04382e512dd085e05d89030bde1c3c397843f0872006421e802b0b161564087890b117617b44a582e512ce0cfc3ac88fb042e23f22f7c063092a12142cf89250b421ebc2a9892089372bb457a879715e10b463d08aec84971254168411f9bde0b9205dc49b0176) (ReplayFast.packedGroup 6 0x1cc43a9808712cd047e05d815713e2018c05d80b1048605cc21c817914ae1e8451f858b146e03dc08f8fdb07420eac50b424382e6125421c93ef055237ba0bcc7530e6205cc24a8485087e10e421e802b05ca259c38c8a370b3603dc8778fdb02d60e841c98a1682af018c21f87bb0f461ee40ab858b0a0e2ae43988753010e24320abc0b102e6018c24a84850872166c0ab8179082e3f6a0bcc173092a10e4015817921de05ac1c98243049227b407b8a1a84930e741244243927203dc4a04157892a12140b9859b087e10e421e802b0efe047c0bc873121de233c172816b010e382c4a68157144905e654980f71429047e21f8439087a37c408f4161816205cc05d8063087e10e400c843d0056293c0b0858b151605e45068115074e03dc6f88def048505e605880bb149e025c10b817884870b947ed42178e361d641e0878282f305cc24a8439005605bc514839d02f208260bb901882f30f544dd416182e612542428507157a1cc43a98583010e259c38c859a816302ec04b8063087e10e421e821704fe090c058816102f2164428387310ea6082455e8583010e0b944b3858504ae2462104c063012e02ec10b827f048602c40b081790b22141c3a987310b2a07ac21f843d06ba1eec3dc8ab914f6021c37f82e5122211e4190873c82f307ac21c802d0032179426892fd0b1a05e42fa821327b20d643258291043a08243d78a8f14221bfc95b8415071d08262f28a0d15162be4382876d144601dc45884e105b6034a0bcc5e50cb2194c1488179106620b4298884d041228341fa8af884131ebc9238a1082f305e43d78a8f15aa17c437f861882f32b4457c87030ee505860b0809700c602c410b827f0622090c101817882c3025c03180b10176085c13f8311048605841048179937e1ebc4dd41618bca00b400c8b7d042210e448c82db056d050e3d788b48163090c13f8217012e018c242843f087200b400c802108761cbc05881790286021c97e869d0cae084c38a930505de380c557896f12320c3c9f28b450eda053c5008f9102c23c92177c14305de09fc0318217005a090c0bc80190d3a02c42c8830f0f3a29cc04b843925fa1db42c680870e5e121421f802108761c549828aaf27ca2802177c02d048605e400c81430d3a02c40f5827f042e018c21c86fd061e165432b8213067e4c1432880eb12320b6c17787a911710bbe53d897d06b2235c52f8ab50a1201f410e89771025050e058827f042e025c03181430b2225bc16ac47b0f7a1e9c562414382f2090c0f5827f042e02ec031802d0032050c16a8213061e19343d9873f15ba282446e8985024a08741a883a90e0e01f4511414380c609fc0bc80b10486085c24a84850e2a0cfc9828e0301d629742a682ef04120c3c3d98acd11ba2a1c4c28aa114ce1c0c1ad807d02850bbe4df87b3136d05e605882430042123432e82ef1bfe0cfc502825708fa05e2177c0630cba09fc249865b048607ac10b82d5061e1ecc3da82ee81630c0413f8063042e116c12180b105aa0c3c3d9839903d602ec016801916fa193439f888f024a2374504898515ba01f41ad870708410c061218217111e196c13f8063042e116c12180b105aa0c3c3da87b303d60bbe5048ab9159a1c2c1fa858d0a9a1fb45438aa1102a455216ac02d0032139c10a40b188b6085c39782430176125c24a84850042123417d871507a60efc39f8967111e11f4557876302f2095ca6a82ef05aa032c4d285e70162152490342d584ae2a74a6a4243842e090c16a91cb031e0c0216ac24304fe085c05d809700c60b543d783110fe226fa188c0630b220f5c1e142d5848609fc10b809700c60c4416a859107871c6c8ca850686230f4c4dd42d580c6025c05d83c30bc9090e13f82170176025c03184390622090c21885e509a24bf41ee8af9141a21143b689bb238e20ac23f904703e60b542fa447f887210ec0c6867308fe07cc828900523323dda1eec2430622180c218821700c609fc268858d0e4602ec2f2843f087a1ebc3d18a111602233c515839b0be6208c1ee45f38872411c0f9898d05aa26fa218c24304fe085c0318591086204462c181111571160e3de87bb15d910c6031827f0486085c2c885070e620c4421f8439087a021c17285830f7628342f981f3086226ec16ac2d5123117ce21c8417208d160e04380630a0e1cc43a989670df248f44ff8abd13ae17cc4be81f3055a160a2f9c0970be648f44eb84390042456c3e993bf0d9a24c22f9c9ad05aa1b3a283c507158a1e8c55e45078f761ea457e443192fa1eec4c4424384fe085c04b806304861644218845b12de124c32e897d0f522642249c09708b625bc10b859104fe018c21c848d08f611f41f8447b95ea1ea455c445b8e5e10fc21c843d091a04be172812f129510c6121870f042e1644188860304fe025c031843908621bbc712878307b23272218c70f0e5e10fc21c843d05ca259c4b78759092607cc823839b143e1ea45174243862209fc04b80630872090c50883510e1610c44c681f320ae116c3288ae5043a17c430c88330a621f8c18584150481116e21c843b131a07cc8288603087e008422b8af10cc61ef415986bf21c62b0481f905317d217a47bb838520a910c6385827f06a2085c031843f087a10c42c68a8f0cba115c2a68aa909de141c40b85310e82))) (q (ReplayFast.packedGroup 6 0xab42a982ef05060c3c50880970a9a15645548a6f11ca110c1aa8ad50cb619344c6830115c90a0e2a982fb05050c3e031879904860ab42a982ef012e28242a685591542299c46e80f306aa196c326898515ba0c0603e8459047d0bbe5478799150d0ab615687990f362ae2156caf10f4a2b02121c65704862b543c28097092a0064010848d087629bc2218a8f055a194432e85570a922b04572898d0136071455485cf0b56116479e42438cae021c097878500c61e6c1218ab10aa60a0c2ac8657140629842a98a7f00320084015843b11b2044c07a86510cba2b2404d897f00fa20f4776424380c61e6c3c28729092a0064010848d0876090c15482ad14f6155c2a488d70cba2a5c2e7865112fa026c08e8ab500fa0d7c22c821d25de365c79e883b0f161fea156c087025e1e142a982830ab2154c4fc82ad03e60bba156c5530a9a29dc32b82ad05df19744ba42ad91a600b400c8021087608d403e821301363c3422c865115050aa652f855314b1090e031879b010e04bc1b88785012e14042218a5f0ca219745318971050627d4121854d14b5090e0f98353043a025c22187030e8e13bc12185310fc60c2c1208399055610aa141c72f092e125400c802b0ab21c544b3876307f20ed47f5810f067d090e2f887290dae1a9417982f5139e27d450c82cd076a45da097c785013a025c0318a53025e1e642a98a4b146e058632b8a43024b110c519409d812e018c206809d0f0a1e74097816108ae154c32b8a6f01a32a3c2218ad4813b0274580806301a213442068af906ba049456a828d15f2025c2218a8f2566212c42b9135252a25542028a2b0486151c55442438e4e048c978814380c610fc21d82190c920a4410f84590de614dc2d28a9c824b018c20680d1013a179426889bf0d161f3436784e11169042e10e821b05221f5c37940d1813a2c04031843f087a034432d87110c9a195c4c688cf15ca050c578835905660874515872b0a9a156417a83e71552239408e89e10fb2071412340d1813a2b5404b80d1158229bc2218553151d034604e8ad5012e29bc2218a8f0aae073c47240bb8e26042a04ec063087e10ec3da80bb0506027406889130efa050c87191210cae2ad436d875f1562197450f897d073e0d6410e8a5f0486155c46b807d0b9a27fc085c36b02160c9c447832881a3027414180970aa6034409287d7023615342049121252a45843a2875f0b4a156432e82ad05520fac18089751506234c53b82ef14350c06221897f1592236454d8a2105df0d6410e811d08b20bd445e42ad92e2296453088d114b628645318359043a1c1408e872d09de0bd41f3919e824b034403187b3012e03cc53340d180c61ecc206843f087a196c388864d0ab2195c22b8a87130a237456e854d119e0d64395821d15422894277811d05ea0f9c19788210a6a1164092409d8506018c04b80d1013a154c94a84570cae046e5398ad908862a4a04ec0630f6a10ec3be814313ae027454b865d00c6050c4be835904360ab43288657156a2ac452f824308b2155c32088d710761f8c9b040d18506018c3da80d10286275c4a3865d12fa0ab403181430efa10fc21e8651156a297c39582430aae1c4c46b88cf023601f450f82f507d10346068828300c61ecc4a6855903862372068c2830042123405f82ef0cba0342177c9a323662252068c553012e034444c84430cae2292068c09709c2034416d86570aa60ade4d88443134d034600c80210e760342154c94908862502141c73900c610343d7828310c6018c268840d02c2179421f843b0552438c20489bb0586025c010848d0546263c05c84e102b21a2c33242a989a210342f2848d116213844dd82db09510a0e03187af0e72070c4a8427f881643a2126c495090a1682121c09700c6050c53d86570413110c55840f3959a110c54340bb82e6082403187af02e6018c2688495090a16842aa81c911c102c607989f901e2234a04bc0b102e602ec04b8208825f1df452b8a530f3628fa08ac2d514ae1e94525409781761cbc21f8439087a123409780bb0e1e04540588173012e125421c802b0f061d640b781811fb605fc7de4115848602ec0588173003200ac08a4243848602ec38a82fb0e5e02c40b98495090a10fc00c843d00560b9419f8e03021e09262ac859a822b4d8c08a4243816205cc05d8209892a12141dc859e8287050c57887bd1581050e3d987b51571047e28389e4817702c405d814300c6047c5298a4f0f5a28fc104822386ce24f2104c17302f3125424285a1037a15544664143816205cc031811f09a205840828a810286047c058817301760f7c1214143816205cc031811f09a2058408280bb0bca025c104817904860f8418d8313252a050c16182830812088c36782a7136a09920a1c5e5087205cc010848d11fe02fc49882db02864a042428173092a16820a1c1430499090e058817300c6047c2688161020a4a5421c82430f5e28a41248950848710e4515824912a905e621f843d07260c7c4674105892a00ac0b7810502d5058642287af0f462c0208fc16102f2047a104c439103105e604b8217016202ec031802b02e612540b7817904120f544cf4209830a10e4104417985f61c6c3ea802b02e612540b784390f4628bc1ce820905f61c6c3ea83d51385047e0588173003200ac8b8811e82af) (q (ReplayFast.packedGroup 6 0x1724078892882f303dc03181250ee2264457e86fb0176086c0bc836f040e10b416c89c2840f0d8439383fd07f22564517854f155a096409192f110ad05e64c8821b00320084474809b24a60aac43488b8828f03dc0928afd0df6021c05d8497092a0d94156871f020e1d8c0e289eb12ce10b410d834b0556022492988e8825f021c09280bb01ee025c031812f15fa046c56c877113221bec0a3810713d6086c0bc8a150e4215540e288e9085a0aac929417983e605e40cdc55511d105e61b1807d1649051e56c8afd13220dbc1b288e9142a0d8c03e81f310a619948dc87d7162e27aa097c1470032008405d8125025e0dbc04d886908560e640978365116221ec45286e31115051e0cd80ba825f066c8b54125817603dc04b8371024a154c0978657023645ac1718126825f04942a980bb06e21cbc07b8097025e15b4214833b07fe259c388811a825f04942a980bb01ee025c0978283028e046c5498a150cb619342a6855913222ba455688e906a60c02097c0bb090a103c05d812506e245ac3978097055603943ca812f02f2154c1038209057e049c09280bb07fe1c442f78feb0485082639782ab01ca1e54174826d0776049a103c0bb06e20494010848d045a13b406541798032008439d412f8aa6025c32d82dd024f229444a84431131049605d837100c603dc092812707fe092c2df812e82c3082453d4125817603dc092814706e245ac1718894824b02ec1b8812502c2195c043872f017603dc04b8497092a046c50a8713055a081a0b0c0bb092a12141ff916b08520b8c4d7888a824b02ec1b8865701ee025c0928501088605e408d412581760dc432b80f7012e04942ab811b22d60b644d3412581760dc407b8161024a23a48b582d91185058632b80870e5e025c21f86db0e26046c3e88a84824b02ec1b881070cae021c39780f70cba259c328856d073205840928ad902f345ac16c89b082c326448b5814385c621ea092c35500fa1734085c21b043a276a05dc0f7013a025c031843f087a295c05d89f10216049451f87b11496195c328824d1486291c46683550286110c51b8713119e197450b896d074608742e54143813a28ca092c10b013a02ec4f88a33013a04942a68a3b0aa628dc04b84431486196c26c896d0ab20d4c466807d047d04962a98a3702c2025a085c09d01ee295c21e843b0216049451d854506864582092c09d06ce049404e8a4f00c602ec4f887070bca0d5c3d68a3f051a025c49e8555146e110c521864b0522116442388350e790496031809d01ee295c05d89f1149e1eb451f810b0f26285c1d1828d012e23348bd8a3713e210ec2f6858d0a3e240c1ef80f11fba11c40a7410b813a018c52787ad147e02ec4f8870701ee295c2e085c5147624f408588cd051a02745278357024a285c0a1882110aa491a0a1c09d149e048c39380f714ae050c51c4125813a03dc2028a568217027407b8a5700c6293c3d68a3f0b8228ec2e2893d0246169405d89f106ae15544448a368177027405d8223013a02ec52786fb00c61eb451f810b02f2240a085c063051a02742c68a37013a03dc52b8097087e10f42218a430e3e233c50b810b119a1044186410b80c6179432c85f50216027452783610e4e28e411140bb813a025c031830f0176292c3d88a3f0aa615342ac8a3714762334519844309de0474521865b0c9a13644b68a470a6a0d7c10e881f23721aec9b040bb812e195c05d812514850c3e04e8063048628fc3d88a4b1466027404b8495090a195c5218443146e154c2cf424d8cae290c04b8557024b049451b42438aa60932097c9ad0f6226da093caf50f622b1207bc09d00c61e1409783bd0486126c07b8797149e049c031879706120c3c21583b713750c3e0318797141a1d1c3948495005628a41f9830908560c3c1e6892102de0c444c4836d0ca6041c57086a513c50c4644b83a30e0e0bcc1a9831313c6086c188842d07fa25441c488010fd21fcc0de87f902462384545854b15490c46179833306de2384078935d0fca024418889e086270d4c1d182f307f61f5c0838ae106de087447080f126ba1f943fe89e107120c4608e8951154a170c0da430f80c61e5c4dd4127825e027403180f70f2e293c3c282430936049c1e483090855049e1b280630f2e2484184842d112e0ff4044812686130b8c45842ad86ca0fe41da842881ef018c09787850486126c04e8a5301ee0ab41e4830908550ab6126812f013a294c03187850486126c156830985c622d2156c78500c604bc121849b010e027452980f70e4207141b2842c838b125c24a834507f2081a07bc12f013a294c03187850486126c07b836d0ca62b9435282c513cd03de4c6812f1422027452980f7131a2b540f98af90e020d5c959884d21ca0c2c4df88b50732301a07bc0f7151e04bc57c8a110e020d5c17980630f0a090c24d83bd0c962b9410e87290aaa151c39e88e51552212c08e878913c103de508809d14a60ab45728309131a03dc0e288b506de08b435289e68613018c09787850486126c04b865915aa110c3b842ad825e018c3c282430936025c32582ac85df0d0419a82e308590ab656a844314dd03de0978af90e02096442690e5043a0d5c04e8a5323260aac4df80f711b60c2207bc09d14a603dc996892484871e7c3cc8af8825f1e14031812f0486) (ReplayFast.packedGroup 6 0x29ac1b88651063e0f3c4d1431f94c629cc8bb832e861f29cc0938a5f061e299a156c31f004d0aa63ea80630e1e1edc5354127824e299c1548a6b055a29cc188c79f00c50ab60938a67055a0aa4535802700c61ee451982dd06da45aa154c1270bb60d3c53980790aa60aa4537855906210d3e156865514c6049c53380630f4e28cc052832f8d4a273a156c2ad065301e453742ad855a29ac0938a670bb6009c2ac80630aa60aa41888a730f4e28cc1b8822d0d46273a18fc2d713450c4603188d10e1e299c24280190faa0bec19d80e5076227d491b86c501ea3adc6fb42ad824e1cdc334812714ce018c03c87b90f3e29bc5198a73051b1c5c1ff87d502d30cc407282ab0859049e01384e1024e0b6c4d1412780f2049c5374167804e13840abc2e301a5049e4d180f18d1a1b3a05dc1571515009e01380f102ce049c44c8027010e02ec38c87d5051a05a403141678aa60ab20abca6b08862b42093c501012e03c40b3855902ae049a0b3c0f1062215340b381570a020a3404b8063114a046c22187a314d5059e07880bb087a10ec3a987ca82af0a340318167004e02ec38b81568623140401382ad0ac10c3638b871b1405009e03180f1004e02ec44888ad061a1ee487788b110ee15640e1886c840b08142e8430d80c6009c44888ad0f4e22e2180c2fb0e361bda16fc72f0abd0b663de806285ab1eec03140f181e2018a162c3ed07ce28ba111c43f08721a2431c40f1804e088c44880f1114104460888a3f149e1edc525422381761c3c11188a0822b045416a8a3e851b009c4484223804e224405d87bd0f5222b40abc157117103c63dd88b0804f0a3405d8223113203c42428019092e10fc016802700421234015858b113e0b141a2833b227609ec44042c5851a02ec11188990e3203c4031842706620dc43ea88b10f4222e2146c2c5017503c615580bb012e039418687190faa22e4194848d06220b7c16c82ab012e039405d830d0e321f5418f806300320c0421f802d087a00ac3d088b10e5e195c2ab85490d3a1bdc1ca9359015a0434436828d111621cc0788fca86530c7c45042d185a21e943cf8abc85a30b4455c431186520c7c031831111410ca6155809701ca02ec18687190faa22e2190c70f0fa90c7e11188990b1602ea189c497090a10fc013848d0eed0c463d288ac861f1e94031430d84462262184c7190fa90c162398f42860302ec111859511310bce3cf87b71589088e05d893704450b161e788808447025c03185011172088c456879f1162049c3268b568447140417980bb087e10e415688b106c20b1438b86890c72192c0f588951152088c10e88532372091403e886d0d4a0dbc0838886858b140416242ad812e195c093428d851a0ab2179c501017621ec49b88b905e622b403180970f3e22c432d812685e71964162c127012d0abe23982ae851b16942d5828d11390abe2388f1c855b16bc43b41e3887e10f417d81e2853f05644b99080852b0a1414a8f88852310fc21d8226851b10f421d81310a89027604e807914a503de03c80f7160106d62bb81b48507126491441158bb6045212cc7110bdd093601b92b884971c343fc4243887a15f211fc7211c0505e62068178828f1e9c0a341438aea050a119c63113d108a6261846a84471bfc12c421f8bce2aea104c4a313b90246072894a80f31d940484001800201e2103c2f9291507162bb93cc836b1bb429c419b891232820bdcb8713f505e65a18b6e828f1ac45b5414389461442097c033274104a62598304824b12f48e840bb916a024605d8063024a02444dd87ad135902ee05d8063024a02442748495090a0b64996859e821706342154091824a02ec07b809d00c610fc21d809102160ffc0978a6b028610b41b6836f104e238403e812902f6278a094c1250176018c07b810b07fe10b41b28a0d06de238404e836d104e0d3c215839915da0abc10d8247065a1f6c99690e5025224820a1c125012204bc03180bb02860494458412f8176018c09280910f5604bc03188ad02870b5c14f412f80c61eac05d80f7024a042c1ff842b085a0e641b7836511ba2824923832d109a0f3487284fb025303c42e4410b95fa1eac57a4091824a02ec07b8097010e02441b682df124e194c162842d15fa2ba44f583fd07f2071439386fb043e2564517865902361c8450a83571472066a048c125017604bc0a3864b021626244c081430df61c9c1ff916b112e10ac0bc834f06de0d941cc8961117e259410f82f30e7a212c426809121ca24b42e485c501e206d40c688f08217042c44a801b1345042e32583ff0e62021c04b802d0042081c1b7854f020e45ac11982ab05c60d3409488b10df615540858209226a08a2104d19308e6227443b88471131081e325820711c20d7c03e83090c962b8410e916b08560d941cc8a0d0e0e288c4dd81eb0d1609e2103c0190042026c37d8361040e086c104916b08560d94111873d109a43944348399111622042e483cd01e221ca111c8c3003621b2104c2ab05c6494c43642078df6081c15582cd118a276c10e9252840f0d8437d916b08560d941cc8179138e231439e884d132a43941e685c901e223da0bcd16b066a0ffc1504147825e049405d80f700c62bf43b889910df60d840a38a1502f227ac166810708560dbc1cc88e90e7a21344e190e5079a))))) (q (q (q (ReplayFast.packedGroup 6 0x250c17882d704b1026604585590aae018c015802701ee48ec056865704b202646038114815b03dc0318127004e046c0b087a50f5203cc56983d1255d00ae03181110056021c072824b1b0e1b0420e8a4a8057022c083870f0e5e10fc21e86f70ef200aa04cc3bb04b209b404c402b811604440568027087e10ec015837108560b8c16e8c07085209641a090a0805700ac083808b0e1e1f5403180ad024e0064010811f022a043c2ac8553021a02c409181670cb6026a0b3c43b1b7a11c423b8eec8247049c56980f30f4e046a08fc107022200ac24a808b0e5e1c3c21f843d0dee1d640b780ad024e009c01680190cba195c109811f06ea0b6c13b411f805a0064109802b0876053c238847720923c9c80d91a30b8e05d47ee41118222018c24a80e5049601249f78e0f083a05dc481411181162234083410f923a240c3d38928820f022c3978027020e03dc04e83ff06e2250c12582e30f2a10a2083c0ad0116049c013843f087a01e407b809d07fe0dc44a1842905ae09641f180d10e26233a056c08b004e01e405680f7013a250c05dc2d7137d02b604582fb0e5e10fc00c843d005602b4172833f047e043a056c08b092a12142ab8248814b1a6c32b86988133122c013408b811602b4013843f08720084246806301ee1c5c05d80990496041c16e80a506da10b4215834507fa1b9405f80c904ba18e2083c0ad00c602ec04c824b0116018c04c80f708762e1c083845d02f5041e38b843f087200b400c83cf07961b9456340bb811602b407b87170176088c1d280ad01ee041c04586890e2e088c32c80bb023e049c013843b05b613940b3811101ae048a0b3c0190042026c0abd1b712bd048e0658026823f03dc2c8858b010e018c0938027087e10f4015843b05ca511c322848b05b6118427282170bce485408f84f70f0e24a208fcea11bae466470b41078176022c05680f70e2e088c0318027023e0b8c1d240bb811602b407b87170cb2088c0438063004e1384366811f02460ce41a28427079e0f2c9ec408b891a041c24280ad0176059c2718087004e055c06380630246047c19c808a82af041c05d80ad090a12340ab84e302cf162c07b4157820e02b4013802d0032021c270806301ee047c17181230e660ce41a283490cca109c13283cf07960852091c0ad00c6047c07b843f087a05a2083c0ad020e094c1024107820e055c0b3812282af041c056802700c6055c1688afd05e62bd20dec08705c605a6172842a820f02ec0b481070b1606f40134107815a094c0838205823e018a083c25302d202ec38c843f087a081437b8759015a009c24a848d0056096c2a5859501260dbc2e7816f0cd21b4417181070951096e1298169087e10f410280ad004e125400c8021091a10ec04d856305ca253c1a183fd0baa1512129c0bb0b1605a2102c087024506f63998667090d03c61a985cc817702b407b806301e2021c056811b0176049c013843f08761e8c3d08ad302c20b8c27082ef02ce1b3c324842b0cca098c04586e482d302b407b41238cd20a4432f40f18176049c056811b062203ca056c1bd01e202b43348027013a048c1ff82dd0859048e04e836d0cd10446088847308e23d12088cf3f08ee4332056c1110b16018c05681bd01e2049c07987b901750446056840d01e2044403140ad8e621d4c0f181bd01e2049c09180ad1406110c4fc858b02d2018a0f1c43f087a0c020b4ca090f6e27fa091c1bd0176293c18483ff02d102b63a981bd01e2049c091830901e62b4c1ff80630f6e058492880270606158460090fd07320f3c16e80ad071d048e1ab80e505560cec19880f100c610b409141bd81e21cc40de875305aa078c198833b01ca0aac102825314120d5c12d8a4b084e43f41e8839911ba1f7448e425b837a0b543ef80e484a7081412987b900c5094e12980f1040a06f416a87310ea6078c4f8835700c6048e19d875302221e4487785c10b4a24f451d81231112162c51b4253851a06f2125c0e505560cec1974205837a0b5407282ab06760cc40788aed040a10b452742058e2e10fc21c82b3131208144dd41bd81e2092c16c809d004e01e457c81bd180e26fa0dec07907fe0c0c24b84850732041434c8253150a09fc0de895484a710e422293d904b6095c21641bd86ae125c21f85a50b822aa4091838f111207ac547871d0639041603c802707fe0b5c99690fd112e249408288e5037a094c4aa42d981e20ade2748062849701e4508809d06ca0ffc078806308520f1c19640f181e2092c04382d5004e006c156c079137d092e0788079004e006c4df802701e2006c043812706120ada078c087024e009c15684e1013a1f5418482d501762b4c12589a705b603c2125c127061e0d7437c8443061a1cf442690e504960b62187c71b063e110c18789f8863f0c34187c3a705b31644485844312290ab604382ad05aa0272156c2d9024e021c5218443055a28da16cc087024e018c26887d506121c5c23c844314f61eec54542d58e2e1f52156c30901390aa6043830e824f0ab404382a9024e0b6416a830f8642027216ac127055228cc52f82d514d50b665198a5f14e61ea403142ad855228cc0938a5f05b2299a154c12714be0ca4156830f07fe43f418f8a6705520cbe198842c863f021c94e87d4861f0ab4194812714be29cc18780630f42) (q (ReplayFast.packedGroup 6 0x8861688fa483cb048425782c505a904860308a2703ca088405a82ab00ee4384090422183ca018403b81eb095e10d4513822105224202110c4cf18ba316435e8220858b01dc156c06103d612bc21a82918d7a0a1424082b926560aeca0986ad23fe2bfc92a87a90b4e2cec3ec41e588aa01840f291230252017c09480fd00921af442e8c091f4a028413f90c684a315d412484cd0a2645a408f41e584de0954023862b0d92079410841e384da078a127c781049d085e25593ae83e314ac8f641e3a5ea063c18d94c283831e040c7827306360f8c1f283f9072d05f61398ff2828319b4156412190a2085a088c0d902fa03fa086c78f142615e408f41058a5a1572030c111099e09440308105021a04840e085d727023f3208ec03100b611d425792d524ba02044558e79023a050410e82410fb228b489a84f50a65070643f810d80c20414086938113423c4a086c4af13420b4478a410582524162030c10d00c24e0408884af099e04140e084d30bc64e0401a8fa48383133c01a8290820b4e0405a80d182523e92030c049022212bc03084a713424b7c28d85d70c3e113400a80d10fc20e148f88193038215d42f389a52336174c4a9852705ca1d6462740d1a5be180c4d0803b095e078c26985db01a2016c08241e3a5be180c4d0847501a107067a482d11e95034626794ab03c50186162803b23e210d403080d1070a46640e084cf07e2229a0e0c193219240a474892eb123e07040f88fee85bb0b4486342c582220b74267803505890b7615584af08ea085c1688f39016a3e9216cc307030e000a162d2351f4504461628111095e0b142388b90858b0b1444d41f1a4da52aca5887490c0e183416c820703e10b1689582c485b313c46ac42c585b20b1482b86bd1c4a12bc42e84d71eee028413f85df20a90b1625782c485b3354c25789a127023c4c23a8b9085ab017c168c6bf25f50b1693585e320b10ade3618c0885671ecc0ed42b18a2a4dfa157c5dd20fd08861108f8c855b15fc08f42a98856096c5ba4075899a01d2148c47108ea3b6213fc4cd04fd0a3651e91a08513077401741e583ca079c850427f8bce15d445982658956099213bc575099a099608f8231895609241184217842e3cda131c56923a9096e0e1805f082e09a212cc575099a047a129d2170b31092e2f185df1f6d09263bd8e18846306d48b4422386ca0c8a10bcfa3016a420210ac41d27350816005841a824703846d5812283c700d477041c7802a480a0e1c413180506fe12e84648033006440841bd803222da0cac0190dc104ce00c813282df006430e4169803250120b3c019263d058600c9162824f00643aa4123803235b208fc019093d00be00c802e8237155c332411784e61b4a08ac28128b1043e12e810f019e4c1a088c471109e49d2087c065140903f623880fd24e9043603084dc820b49745188080820317c457740fd8d7a213a047c67b011e07ea07bc6bd272103ce0658b1481df0a1452640d185ee0be400740bb93423e82052c289038e070c0df8bb0813b1c744e0409b806e112204cc2af210a11dc78d40038202000c07e40978a5a24aa045c4ab12f61e0489b40678886019a03cc019045608c40174063819242ba016c3d3067d00ae05a907a804f0fbc4f0401b8e6a27da00cc0970032027400c802b00360414156401b804e006400d82b6804f00640158079128602ec013401b8056009c00d8079003226fa015c0f70033022c013843f087a1cbc01581bd09760062015c019091a00ac154847c8057026c0688063005604542ac85530a9a049c091864d0cb60eec0f58099005a217c525402d8e521e9c1628a2511ba2a8456e898505ea00b204cca57145e2ab4474899115d20b1417a872d005b01f41ad811d043a23bc92a402b805a1cbc015402d81a2018c077896f013600643b285ed022a1ac432e8657005a09ec04c867909a900b600c8495005a0cfc08b80a50c2d03be00c848d26f50346045872f01de006401380d10116154c03184e106620cec19e80e50556242421692370246196c34882b081a30064246923281370bf43ac809a81630cc407282ab084902b60248df681371cbc387896681332b2c4cd402b810e0652010c0491c5900660458079003203444df4019813200ac04580270032008424680ad06e208b41e89341085602fc16e809b019502b601580a50116125c24280b1015a1d4c15486970b2a0432056c0b1005602b42ca802a816300ac05280630116195c079870f01621f52079c0f300c50296031808b004e0f646038595014a1a4432b896f01e7164408a40a5804e0f64603808b0e1e018c0938ad3014a1f54056c5910159029620e80e48133018c015808b024e0ddc2ab8099014a156406886910d1a043c0b08ad30f7a03ca068c02701ee027416b8942814b034404c808b06ee00ac24b8485014a043e12583d1062610a2083c10708e211dc79e4107860a432a068c08b0aae018c015809d0e1e156405887d5015a195c08a40b1a156039204cc08b0aae00ac058810701a2043404c40d18116155c03c872f024e10fc21e824b05e21bdc12c870f01a10436031808b0e5e049c04e82a90e1e078c3ea825901ca361c36080f2820f1cbc013843f087a122c15582d701ca027438786f68163022c2ab80790056049c01386ef0db602643ea809d01a2) (ReplayFast.packedGroup 6 0x3e7215bc93106ad07d625a80a6834f09744b1405d83ea01740d390c8854b11bc73f4299831a15ec14c41a7854a01740fa90c280bb069c651805c8563066476842a5856e017214cc91f1b564ecca0f41a7834e0172129c76524d1069e0ac81a6847b51c4302860b273908763e48407234d07d64d0821d144e4b7c3018f4d03ea41b210ecd53144e0872113c65f044e19a210ec9a125be180c7a3906703eb08ec15241c582761d820d3d36f1f65065e014830e80bb017c86e8ec51d92065c02e8fb6832f436403090d302b2431c4d085b080bb1adc14584c121f2265c8398a9f10ba2acc99586ab043a4bbc02e83f721d505e6335866d0561053e399872f0cbd0456225937f09962c7a085c9c519d503d69c0809d81ea0274094908d020f1aec48d40fda9123e8207ac4ab013a04a485f80fd0802105c07a81150bb6041c7fc851f1661041e08381851d620aac04880df0276432c0e880830326042c0d0826f2912418c7d78ae715e5042e75884ab0c062ccc280810b10f904560c2940903b6064c48f8ff90276041e7a180b529123eba07ac09d025203f4200818520664ce40c981971f5e00d407a90ca81fb027409490bf1d6212ac15580910f0209c49dc93bb01fa0a64a00823d0cda180c8198ff902ee2ccc28085990bb6041c05a8faf0982065c40241078c06111c75881071e8604ec53a81db1f5e05e4038835082171dd447340fd8556024413881a681eb045455f40ef89561e0413893b92802094a04ec10b013a12ac2f0841f0f0e03bc07e814f0856096c0fa80f50d7634f48b0879314260bea07ac14f030a096c215857b0956071407a8a130fa62cb434940f58856305c0c585910b1a3f540a38d290ab20cfc07a8bc883eb12ac11e8cbe81fb1e0410b842f0aa607d428b80fc83eb0ce41a28731085a051a077c41f013a12f43c385e1290603bc80840f581ea343a0e2cd3314261f4c09041a789561e0410b818d26661a540e2871d22d1042e04e841f20fa107435d8787291e034ca209025234a3fa40c0810b28fa2a741428cf8821734f40858c30813b107c04e814f082e17840fa8035058a069c05a81852812076c0c9891f061a3fc409d8f3a834f107c1bb81f5058a12ac11e8787013a053c20b84330bc2061418983751896069c65f8bf91fd616440b28ca519e60e8c65a4313829e0614255823d0f0e17841ba835b097a1e1c5fc859119e61eac2408cf10b66153466d42c5813a053c01a84170bc20b14a048193033240ac186c31915310b1601a84bd0f0e0aac04885e129060284709902b099601c4234837d0a7606820fac41f06ee02740a7830d058a09bc0fa42c5861a0274255823d029e1e1c20b8185058a0c4c8d2818b01962ca2189c14f1eb617647bd8307197e088c652430d813a053c3c3830d03660c4c13782c51ed63acc7bd4313895608f462541f5897a10cc15593b5007a061416280ed1b9e3dec0ef812504ce09ac240828f06f615a48f28f5b08360c1c3088609088607d400186d70fc60c4a04ec5e10f0e0d9c155809127764ee4336866b006a027425e849d04e21e049de948306f9027610b809d121a303c74c437d9c2640ac28c816e86cf1e1c8d893b9093a12ac138823d0f024ef415580911ba20d9c18681b318950dde20f837d029e0e2474282ab01220e14050803506ee42da1c4c41f0bc21e1c1be814f082e12ac1c280a1006a42dc265810d1a662e6416b8374870b0b147cf437d9d0a0aac048827127720a64336866b1fd24774812890d042d0dde03884cb08d215042a6853b02de06841b1862505a625aa1bac23d19c108b611683fb13a10dc63c3943686d710ac12d8d2c86cf12ac3c093bb031a07140b740fd842e1474289916901f90d8e33186690c861d040b086f70eea0cba17dc7d306660bec8bc869286c31aec52640ef8d7603ba1afc06120f50d7631d8ca686b708f4676435785462da21aacd5d28fa34b21a8c64d11ce14ec236434fa9123b7a1a4c7d31ab90cc66ae8c5f0b6e35520adc9ab02b60cc43dd87a91ad50cc60ad89ab1a7a1e8469c430185e60c02197c48317d90cb623785a886531c2c91242998b6a0a62187c015061d027639a809c86430a1404842498956092218fc51f11a90b7e16f87d0863b1cb4a3a4299831e0a62189c35f26c10c465af8b610f2e2d8a17dc41505f50c3e27e813382661512186c19f24590c261848fa1032e409a184c19f03323d9a182c1811f890c068d791ef0699046608c812685df0bbc18087b90f4e2e7a180cb9b0f462e7217ecb7316ee0e7c5cb42fb9a3634341d18d3a85f332b464f839b196d0bde60b8c150f2e304a17ac807167e357c3ce8d2e85e71cd49fe42af855e017a178c2f109e6347a178c2f107520e8c68c42f19a0e0e7c68542ef96f22dec3cf8b7e82b726ac8938d5b0f4634b20a3cb4302b62d040a387ab1a810b5630182a485a32d345a7839b16a10b160cf8185045d0ab634592de8173143c05c42918bc6177c869424f81da3b620abc157155d08be2f09406812306c404840b1867602c2090c4ab0d2620dc2cc40fd89561e0410b88370d2501860308a2701f9047631b824e81fb03f423a806103d62e9c08e40fd8cea048407e8ed90fce03f409082ad1e3103f623884cf045e03f20f2c2e50dee0d341c583e2824319d40308a27024207941be80b5095e))) (q (ReplayFast.packedGroup 6 0x13c0b3819f1e920174604419f809e059c00a88cb1e6d013e0248167010a067c267801500220aac06686bd009e0a2c1518b69055a2d2a027c04f09662e8c76f404f802a0044267819f05560a8c2ba84c9019a1af4027828b11062da45a5868122a5013e0cf8575099235ec027419f802a0c320b3c19f010a059c00a80110556133c0668a27055609e415182851695067e9c0816682ff09cc1934167802a0044042816710b63e8a0b3c4cf002a00441558085019a0a8c498888502ce1af4259909b09023e8426b85a7286d059e00a8011010a133c15580cd0d7a0adc49882a3099212cc442888309022d2c2b386810d1e047a0b1c4b30d7a310a07bc085002a03dc7bb902d002103de00a80f70021021600a801105560d4202ec2ab099e1b1402e401582c6133c04282ab02b21af400a84b302ce49ac0bf828b186e2aca0bfc5e31dc5059e0b184cf010a0aac0ac801503710216030801502c6133c44d80851e7e035c163416382c6018400a82c882c7021435e82ab099e034c00a8049022a517c604834e824705dc0fb401588ee2e9c00a40dba89a0742042c0851136005400884cf0122036c091816302ce177c975834482cf19d476f416384fa048e267844102c6048ca42817e82c7132c23780a1181e14ec0b78b52824712d42588ede810b018400a82c9099e024400a889b010a048c13e81628247048c0b1d4890549048e25584cb02ce15ec051811f0cda19ac2378083121a05843bd8da30d9205bc3a0836325ee1c8a06dc0151de20a9410f819301b607d2055c57b0316048a042c1d700c2005404294891db502160eb889b002a004404281fd03de3c14a1c8f02810b07f4148808504de058a042c4cf019612cc04281ef1e063b440cf85df0d9202aa0f7ccdf02523d2a0ebc0a100c2226c00a8011099e02440f784cd03ae06441208d9d15ee07ca120cef103df09040f74291989a3bea120c441099e1b2404e8f4b19be3c1a0ebc0611136005426780911de206dc0f940ab8156075c140840d05d507ce26780d71e7d07be267834d01ae337c7a441b9a9123b820bfc1b91dc5058e0b18eb315d63b420b1cf111dee12c4176408582fe07da013d4891da9005600a801108ee4b0c02f401583de00442678091004e015c0308015101e0a442284015899601c423780a1002901660c1822e80af028413f4027802207bc013876f08ee39e425984510bc64372013c1ef002207cc174876f00c23a9c75181eb08ee058c7fa918102760604004800700b2015c042812f06a609043ec8267004e09aa0b1c061099a00dc23b8317205e05dc35784d528b24ce41bf82810326058c05f845100a64a220f9c06103de004423b831905d21dbc7fa905f230204ec0c08007088e04bc0f98084863301840f7801108ee0c5c174876f205e05dc2f390d50bc611440b1837f09aa063c60c42e99de207ba168c4cf088206e47b042af813a3eda0f7c01108ee03b20b5c0d1043e264c4d24115895613242ba816b164207f205cc071017211a2008c01103de0abc0308f1b01423c646c784cf01220b4408a8f2085a300440f78d531e310abe00881ef0cea3b520f7c01105a20d7c17484b31de2017c15781ee85d300441688a751f090b4616880111aa60d44030938121110b460088a751aa64e047c640db80a639aa008c0db00220c3a06dc01101b60b44267803501ae4e0479f42d386f6228a168c061058f19d476d425f80c23cfa06dc4cf0122004433a825f054a0284265846f01b50a960948ee284bf232c12f827d8ede0d1212fcedf0bbe0c620dcc6c9013905c628d84a71e523764293410b82161e643cf8cee8023133c048801102e2018405084cf04be035c85d86c904fe06e212fc4cb00e2018415280a104fa00563648c0f0a7615040b782d106c6097c00a427d8ede08c609490c88373027485e4171802201520b5c5e7116608c2068c5e72631015633a80d08023004402a938100c2133c06b80a78252435202ac011099e024402a80a681b7464496f851b09fe18cc31140a7894e11bc26580a1144e29b42258115194e303c92486431de219bc09382c725be146c30185990bb6029c25981ee814f4374836900319be148c81e818d09a90156253846f0996028426780910896303c28d853b0a4e049c6b28598802b0b4c50e4011802a232c008404f894e036c9bf80130a42047a008c011002b354c0308a7527023eaa008c4cf0122354c25981710d62013c25381b90a36464496f8015002213fc079805502d6029c0cf9197207106e69dc93bb092218cc0dc919109fe119c8b4404f82e212cc9c0804f01e71ae47dc404fa322013c53680150d62133c02a8875014e0a040c980cb253209f407982eb05d2313c1b683f908510b4687b8467034106e6233852082e312cc0b884a70a36464496f84ff09ae176c00d835682d715ec0c690b302d6485420181b9069604c417285f708d905c625984cf27021354253823314da09f426b85db0a36464496f801b002a13fc528862d08960cac4a985990eb206440b880cb0ffe4d0416842f38d364f4c179916886af294422587790b310d4626785b0869b035c782434582523d32158c19f05610c669758ee08627133c07a8e768173132c03885410a7a02e2187c1291e710c3633a8ed8825b0c6c46f8ad71b564bcc096834c85f713e42cc42c5a136) (q (ReplayFast.packedGroup 6 0x17b4a448f8b0d62017c35987870bc23e3409087810b2a1f4c134818518550486248848f02410096a4484a305e217a4262805f24663e344d08f85004a0a5c13483fd8fde50c2012d4891eca05dc26285e924663e3401284a30aea0a0c02f829704d20e747a980d90762522401e85010a9647cc59980ff1ee6180c193c303034d0bc602f94891f16128c3c385ed0bc20bc40d98f65033247746308f530a3e0b62178d4890bda128c33e8f5303020fe43e991610f261e3ca3e943106661b6c134832705e10fe6615818d0856096c69943f78d66017a1fac0c526e50a0e141811e87e71264335866d0cfe51121f8c78708e62e2a1f7c34b0672054c24343ed8d8e11f210ecc39043a323a121c08309560ef459041b5836a090a1f5c90d078505c6137817087d31e1c2f08d3287cf04ec07d42838506173c19bc57f0eb6047a16fc6db05bd01ce19b834300e60c021eec4c908ce52d200dc5e70a3e006c2ba8a6903fa06ac1ee43e5898a4dea1f1c25313a90b8606482e087bf4f2c3a1862487bb14f48be94b5237e527a1eac43702250f4e806867d1fa10706255818f03821e0443543cf8bda03ba1e5c781063d084636e85f702ff08440bf821287932ccc457800283e342bc0f89376878f1ac423e43c3894616621e0c18d077f17b44a940138bd213142ba88b300250ef612491688777031c5d443b98d6629321dbc42f0aaa085a1dac00b14aa026a0b8c4a524661b1c31590f280273e6c04384a3098a146c4f989a50026049c0b843b189463e6c4d286b10fdd0eae401949486b700d41ad43a9816a035c1af4221816a00d411043a7806a08e21d2c6b705761e3435643a3899a01ba145d12b05150e860c28c82873f202c1cf42df8dba149416f439f829a01142f3851f08321f0a1cec51f0285001618380048567060433b867b0f620aca1cbc2e528210c6e051857b023d073e0528ba1039e2f5a0f8c6cb0191078e2bd80a3023e07c404541cf826a073c0e4cbb718ae07245ed414586fe21ba015c18f03c60c6c13694c50a56237c979814500550e565878bcd09c22f4a0e8d12b03a102e626580b8832b13140ca422d859608b20cbc5e10729008e0118196872b1aec60242d98fa61e3c3ae859885373acc12f420585b21884102829a87272efc5de839f177506562f48209032a232214aca4d03c900460088294871700446de438980224fda1c2c01113710df60088da086ef00446d2437580223af21b3c0111b9d0d8e0088ec086c300446e8435f80223d121adc01121990d5e00890d686a3004486d434d80223fea1a2c01120f90c660088e4c862f004472443138022393a187c01121b10c360088f4285db004479942eb80224302174c011216d0b7600890be85a3004486142c980223e7a163c0111ff10b160088eee856f00447fe42af80223f52156c01121190a960088fc0853f00447b54291802240d2145c011200d09f6008903684bf0044780424b802240aa120c011202108e600890ca846300447f8422180223cea0fbc01120b507d6008908483e7004474c41ef8022433a0f2c0111e8d075e0088f1c83a30044831419f8022410a0c4c01120cd061e0088f0e82db00447e4416780223d6a0b1c0111f5d04de0088f7a825b00446e640f78022372a071c0111f4d01860088edc80af00447d8405580223eca024c0111f11005634084be802300546518010802b0154008816300aa028400a804904fe018409640118022015405a889a80ab015402b8af3050a226a02bc011099e015406780e3149219d47b98f810d7a246a02ac4cf00ae169400a86c901ea004413086750092495c02a80ed170e337c07b8e2f05a23e047b881df0146020c1b186030c4e106c8b493b9062504a60538523026e04f4308868281ef11c433a8fac80af19d400884cf00ae033c0718a4901ee3df48958f8a81ef004402b90a301c7018433a8f870d7a255c20e8fac80af19d400a8057099e1b241578011214619d407b405580ae0152053c18702d900ae18d80e3031e079200ac011014e428c0b384cf089e00ac09480151811029e030802b014d04a6015812921b905b6183803d000603e4221820482cf015c118802b80560044267844f0cea03dc85184b30d6a092c26b40f780c204a47d6402b802200ac361805701ee428c2598c0905b903de0308057025242f2015c0570022133c01590a301ee02d414f8c0920fd03de01580112146015c33a80f7044100ae33a806100ae00440158f9c825b04a48694103831204b207bc057096212d47d040f38aea179c459881c810b01d40c681a905a6507202bc9a10021013e2118d72802b12cca4280f2802300540278011061d013e02b8011809e005442c801080bb01f45814057809e0054008805d00ae07ac03086c3096652ac0b3926915fe0a1c38180f70d4e1e6c85e405d810a015c0f580150022013c361816d020601720b6c0610d8612cca55926915fe059c38185db050e03dc29e8b270d4d059ea5592690e0601843618c8b057208e407bc16d0c8101766048fa080af00540088061009e1b0c07b805c809f013c0b3805704bd059e0b38057002a01840278a272175059e02b801500220184027905f047642ec16a92de80af4e0400a801100c2013c024816700ae42e4030828506c242f20b3c061002a0b14008405da7224142027c0150022) (ReplayFast.packedGroup 6 0x3752178d48906cd0b9ea448360859352247d542b5a9123e8a152d4891f190a7ea4482c8851b52246e1428ba9123d82144d4891ebd09dea448f5c84cf52247a74265a9123d4a131d4891ecd0986a448f6484ab52247684247a9123da211fd489053d08aea448f62843b52247ac421ba9123722106d4891dad07eea448d7883cf52247b741d5a9123d5a0b3d48902cd0746a448f92838f52247c841a7a9123e920ced4891db1065ea448f8482f752247d44163a9123e2a0a5d48902c50526a448fb4828b52247db4137a9123e1a096d4891f390446a448ece821f522409b4103a9123dfa07cd4891dc503dea448f7c81df52246f140eda91203da071d48901c50186a44806080af522402b40e7a912378202ad48900a9028ea448dde812b52246ba4049a9120122045c09d061d01a64d08017016a01a41a28433089e0254156808b042e4fcc120408b80d2025400b80b513420d142278433055a00f4437818527e6090404582af097a12042b48567024a0c6418b805f04b602742f087870d621ab435387bf0f820a4c147863b0ed6329c0fa819d0c7a20fc420884b0f9e491c09e83ad01f221e40ea4095802e268405a8069068a113c25583130122028413b4089a8b2453ca5b4069809e011c4d08017016a01940508285020e0b44219844f007a440c0ee802f00d20c3c9f9827d042e022c12d838b056e0ad411a8aaf0c5604d468b4069802e0194050804f008e041c4d082d12206077401791ff089e12ac1b18169099a15d408f806910de0e1407383bc80d3005c4d082d1089e12ac6fc404f850a041c57981888087255c89586bb031100ae145800d03a100a60c081770549005ea448197291200a4024802b00ae00f4067943d026e011c12e810f275a005c0b38135029201540c083c90566010c301844316fa2c72021c86f04f6104c5a88089041900aea448029009200ac4378413019e0a8c008842b16c900ae01494890546012414280cf15e62d2c13981368053522401480572246522416480ed0052015c3648261005604dc01e80430c06110c02a809d012a013c0b3806916a621ba034d48903020d840968307082e0ecc0888765053e0cbc2bd8264809f522401480570d92098402a809d005605340e3839e80875224164802900ae1b24130802b026e0d84096804302ce01140a685291c5e071c034817b07aa472c138804f28ca0b9a021d4890052015c364802b026e0b241b0812d03022ccc28084ab00aa02742f389a501de1d945c0886e80575224014925700ad00a6a448043026e040c12a814b0c0600a44d48bb304da0c0c43794df00a900a6a4481a7008604dc015814b0c06059c01c810304aa028c01481dd04d60dec0a28a4100060a7c181820f04da21bc1cd857b1dd5069ea44814b0c06140403383250591028ea448043026e00ac0a5860302ce00e4081804704aa4d54109826d060621bc0d3802f01460a7c06c837f26724c4407c41a7a91200ac0b3814b0c0600e40218137020609540a28d168297522433b86b300a90516a448043026e04d48da402ba912052c14f8043026e095401594e110de0dfc1d080548057522412a8361025a07740f3826b005605120a5d489008604dc0238361025a028c2bd818b23ca03846d5837b029628f4144826a820752241b0812d030205dc0c28167053e21bc2bd826d0205010ea44803b13420b24307808f291200ec4d082c9055601dc30781df0086099c33b826b0cf607ec1a9821b0e961c1c12387db108646aa047c1df011d065e4d082c8810b52240248065042e1404217839902aa02142a381970a360d120cbd48900920c5c2198b330c12184460781f506320ab40ef8af304d623ac092829304c505fe01a824a818f1aec0f240bb80660f9a016c4eb018e00b404680250946138c7cd89a10176522425681971f4a10cc09087d30f0210ac12d836b02fe34f20cbc41d0f0e17841aa40bb934213ac063802d011a009425184e3091e19847cd80bb0786167c4ea8513032e069c20e85e11a59069ea4485011f723d847d291f30cee3e0430191dd04ba3dc433494310aae08fc0d341978856225ca3e83cd0a8a380461f8330817702340128765291219e40cb8fb8805b52247cd808d004a00b43b280bb24d23ed205dd4890f0210ac12d84011a4206146088cb90b2a1a444d08d271a6a110c7d0402da9123e6c25184e3005a3ed409080ba805b522425184e3091e167c1e185011f3643e430188c11f4247cc7be825d0cd20f8c2ab81a7155e00b44d44211a91223ac24084331f390236a44802509461ac435d86b71f3617b427184ad091e02342cf8fb929121aec3c087751cee10ac3c78fb7082606144808c0d182e05fe2d38480811b522435880250bda3e6c35b86bb05e2024c0468fb6812752247dc408d82e61ac427584a30cc2138c7cd86bb02421d942ca87d30ef61e0473b842b04b60ecc1d7830306f605fc348808d046a024c15a85650d421a8c32a8d3682ff0be465f86a30b5e0872046d4890cc619a43a1817f06860d0432486f10bfa15142ae814d011a3d8410883071f0105fea448de51bc228f48db8f61060e3e04023817f04560a32178d48913423e92012d489165e009417889a11f090bc6358847d0bda522424782f10d623e6c7c584a307860fdc7c6878100be0b64215825b07d10bc63588f9b078e)))) (q (q (ReplayFast.packedGroup 6 0x17c5d790c701824374653864324d218d43b2906b07c614bc50340c1861e051426383ec817b42bc18740bb8042095426380bb1df203142b840bb820e3c1a053c0a71e3202ec35d8f388177029c78c82850576107479c40ad8eae101428640a7833a0bb406284c70b7a128c176408f894a37ec06484ea80cb455c0d780648113021c7cd85ed011206c406e80e507ea0a32044c0871cea039c155833b067a0a9c18b86ef0f22021c3c386bb07b6340a042c0c9105101e60d1829e80eb13340a04069a72205b2032c4090179013e05a8016808f124423e403f807e08ec09d91f70175010e05481a680771acc2f08787069100ae251859b07a20f0a010c043002e02b40108047008600ec437804f002e02d4042819e8043011c010804300d2147c00b80b50056090415791dd05590086021801713420bac22784ab00d2011c05084cd0bce01ec2ba81410cd622cc48680e522560082023c043002e02b4021914505d601a428080471666180c0df4047808600ec43780690a3a144c8a282eb002e05a428082010181010e023806100860ea2023c04306be018401d886f03ae056417584a701a60794360851b008e0b140c08381061a50b41c481930af606348599415078a2c52023c043027e0182021c03b10de019402381d709561e04859825f2256061c0e0804280cb00ec437804700ea0184050837d00ca09fc186406580ca12ac03080a10b4a029c0c3827301a6079408693c680cb075c248817d00c901d6280851b0c062ccc1754065a256061a023c04700c2088403884cb007621bc13884ab0f0202841bb837d0a2614740b082f30bee329a023c1e5095600ec43787812166097c0308221099609c40508047031e238c186810d02ee359a023c4ab007621bc3c090b304be010e16291dd134a0c3201dc3990076010c1be806106ee061c02381d700ca1ac403a835f095609bc11084cb00e2022412f857b03c618ac6d186e904ae06848a3877b225e161c2ca833f0aa207942a182d902b501d6021804703ae018433883a880cb010c032835f00ea1db40f240758086019433c835e80cb010c02381d700c208842658071030a022412f806505022afc03a8193061a08bc0f240658086011c0eb80610442132c038808904be0ddc1be8243052a0c32023c043018e51c2021c03b002e01a4047804300f201a400b80650732440c0ee80470c5609741099369155d046e23781f280f301a428f81510956005c05a831302d201a40508251002e02d41578017016a0e640a882ad02f20bac01c84ab030a0c4c023816900d2140405080651666477430182410a2614748b4831b09962abc12e811b02ae04d41098d1700f2528a0bcc51b00d1054600b80ad80d2023e227808e8087005c05a819f0826010a047c51b05d5010e00b80b50086067a03dc0a104b100ee056851f00d20df4030837700f600ec25582210996078c14d403b815a147c034835f0076175c175860f011d01ee056851f00d20184069807b04be04fc28f806903ae01841be81b7061a51040f2413f82b202c62eb82ea815b02b41628307030607ac1cc80b1027e064403d817923960544191832b06ca0ccc0f294df06be09248b0814705b612fa0bcc0ad058a0e6409f819100f602c4183818306ee01841be8179034a0794a6f835f0442090c55f830d032608ba0d2c2cb0582326a0bcc0ad034904fe05880ad058a0c1c0c1806103d604fc5f2817917fe069620b81e482f30afc16b9241044104fe16281830732472c0a8832306560d9456f83330db616742f381e50f22105c17b40b1815a0b14183818303d60e640eb80d3082601ec0c88b1904462c6a056c1eb0732005c03480b513422b7c175813f06760cf407280ad064202c42098307054233d209fc185002e2684175844f00d2147428980b5027e45a48958312827f01a409f85950732005c05a89a105d6113c25581eb0a0209d4100869a827f005c1cc81eb016a09d400b80b5073207ac0348adf17ca0c1c1578413131501ee03d8017016a469409f830722560aba03dc37d00c20ddc05381a509560884265807b063605e417541a5875201820b5c18b133904fe0f5839904ea029c034851d027d029e89581d680f70284265807108de2a64920808312d606946538647181e01ec15082ab0d9202440b783de80f70ea40ac400b82de0a84364862480030bac00b816700c204ec00580cb0302037c071826d00f621bc18380a70002460203dc1670082005c0308433031a2c0c58e942f076e054c02b83730c1e2c4c1da807a80cf178402a400b82ce001c280801700c204ec0c080df01c6002c02b8067047e0364721816b0295019e1738237042e090c437814b025e0152005c0170302018406f80e3019609b4005806708862c740c682a884db08fc0fe80d91c86052a005c01700c204ec1598054800f043c00b8061027601040c08b330c0602ec001800b000e0c0c03f8235041e0cbc137826d00ae0154a5e886e865f440c024408b8d92022a08dc25d02362aba175c2eb065e0d12194c87109010bae194833105d50ca606b829e825f17845c1400f80b610d4018813b01b20acc03f800f025e07841944331865e0d1414f803505d20a7c03886c905a239ac04e432f865e255c35d82d0865f10741684325a91238c2127d489049d0c66a448dc4862f52246e942f9a912) (q (ReplayFast.packedGroup 6 0x425183bb004a131423e86b11235005e03b80068003005c0038061003a21bc01f823f0002015c00d829f009a059c02a813b1a920aca00dc01b009201840008057029612f407682f10866068c24081250ad2015435994bb07724f0433b8769051e04043204001807e08fc00e886f0956085c28d851f000100fe00e886f02aa014a00ec14b003a00fc02b94bd00a900fe0c2803f0296019c8f2818b0f262ca43c3805480cf12ac9c08000803700fc0a580610556006c4378413030a01e40b5816700ce4c7203cc01b10de052c00ed481047d006e00e80570f0212ac029801b2256043a029c03f029608fc0d98e43033205dc06c8b11031e059a00ec2ab002e031a00dc2992166146c0004011825a209410d86cb112617b4023800703a205ec23e84eb02422cdc20b85e10fa61e1c69982d719c1001e01380ab000e004402b82372702045403c4011800e009c05582370bce004414f81a301c607f400d821f01a214f473581ab000200741ee8743080a156c2c992148023129c28d89a500aa1d94a5d4007804e02ac01f80bb053e030402b804921f218d4008816701be001c07184431cd6014c8c040118bce015c02486b70cf21d9418f886f0022272a060c049095600042f383cb0a3e01540e1842b134a1aec5bc868d16a102ee05580bb2702015a05dd38d009102ae262937b0b45029e4c388670d6e0e9415d82b909721aa2027c1d1297a2cda023c6cb079d009e053804f004e011c0dc8bad01f1029e05d80210946131c06080cb009e011c0728f211e923bcc14285d7014e10cc5798f1327e6012c0558f0481cb02ec01080c1009e039453e938b1dd244ac77340e581ca19dc01084c7078d039605384330176008425184c70182032c027860f01ca3c7c7748f09009602ac9f98ef881cb029c305860f0d6e4e3c4ab867906b2104c20e910323fe07849b693b7048902ee07280210bda128c26380a10182011c05d857b063621f42cd8107024e06343c140e58196013c0738f1e8177477405d40ab952202aa067c57b07822ee2060c14101ca04f406780cb069e147c08891dd04aa17b435b84a30cf21d94a1880c081cb055c08e80e5019e04f402392690eca047421a84a3098e12dc24080a10196013c2f6943104f60434215825b197e169c65b413d808e128c065804f03723d2405084c70bda147c7798f4d021a060409e87870bc20fe4782411d823a033c02381511e7e032c79e84bd0d6e366c6cb850108662ccc3058605024a12042b487f71e8220e43c38e470d4e0a1c3204151828205440abc0cb01ce033a0a8c4bd019e013c857937701921ac462140cf8196013c78f84bd0a36029c21980cf21f602ea067c04f0196075c251851f019d0506027804700c2056408e413d8196013c0238f211e9251047a6411d8a36029a083c6db17e103560d6853e8197008402785a30042128c01081410d6204742ba86790eca03544ea80ca81ab0504358839102a1032e05080210bd213140a085750506047403d86b102a219e43b2908f010e232428d85490a02029ca0b80cb0cee1c0c30188b3020e035433285fb1de2243432483370432143405d819114820e6409e838f01e20c2c646934d191103560b98501004217a4065810701fe4cfc06a80bb035206342868405189d054601081410d6204742d2804f1b1a362402f85eb1de23c6c2ba8013014e032c33c82970eca1da43b3826911d6423c46489d5286219dc28081731dd202ec3078605040e29042b780ff027a15ca0a0ceb7004104a62f4943082472f1c5d8839517a210ac1e88797179d047608e804f008e3c843588957083a3d3208ec0211d6e128c010404f808e013c1af88f90371013e01086cd00421d44030804f0246060433e8110809f018436680c1023a0d3c07c85e1009e12f435981290af60634618879325265052094c0bb056216e208ec3e50041011e010811d008e17b45958171171104760a08020821332e464983fb1266525204ac11d0139011e01081410d8e12940848141008e1b1c9dc9381014e093c1068f9b069e10cc09284bd03f602547598af32422120405d8293051e0dec2b4812923ca0442023c6c7008d0516093911682831b1c2f6808e827f0284263811e820f041c77a40e7820e3d2a072c505017503762f683ea819f3ba401381d70302017c05084c71e3e04342f087870bda0fe2030c01700c103362398615148a4c0a065c03d0062029a063c0550d6619c436780cd054600445b440c5a9ae19e2060c0f9297a083205ec6df05f501e603c80e2809f03e43c3834e807f033c02780ca8013051418780c5218e128402f80c720d603047a580bd200208ec09d8033030201fc01f80090a0207e430192dc818b03748698145061e128c072805f018a082a072c0bd200203047a5813b018e41ac0c0893b0ec2110c01f40dd81823d2c05e80df2001031e18780dd26ee0c3c06380dd2716431c0608f4b00be128c35880bd200200cc76481451d8a1b1c86e86790eca04ec0c0867701b6182c30285ed04b6104ca18903b23fe29041c38503273503760608f4b017a400418790d32716037c86340c78d9a0c3a060c30f165e051205ec1451d963b1c18780bd28423d2a05ec0c121ba02f486980eb1d923b1418785d7218e11cc93b874d0c16181433e903b23b623aa05ec30f028a3b2c76380bd018a) (ReplayFast.packedGroup 6 0x1cc86f8ef122c2303c3218083001601141cb82e5084600b42a7814706f20b0c18a804f008101160038001055600ac0488083194e191c03884cb008e0c043a1803f00e6002c0018ef122c2190c0168045059a0dbc15f803b0aca012411683108093001c0244045800e0004155802b0122020c653864700e2132c02383010e8600fc039800b005a3bc48b08643008a00ec029c007028e056c024c58f028901160038001005621bc15580910106329c32380710996011c1808743007e01cc0058ef103b2064c021802d071608ba016c00100560112001c00700020aac0158091194e191c2658047007e01cc86f8c0f0c86020c05a80270a02146c28f890d0a9614740b0801d00920764026800305860b3c027886f071600b42ca816502760e4a001c0010056132c6538647008e0aac04880730a02146c01f864300920134486924105b6000c027c18d071a1de41f04003800e0004155802b0122329c32380710996011c1808743007e01cc86f8c0f0a96020c280851b0a3e14743218161009201341bc8303003a02d4013838b0276000a026c001059a0b8c920404980020bac1558091016a009c01d8603013500d601a81ee808f0004155802b01220ccc14e832c808b035c1a840438002035c1ab403d8002035c01e40418002020c5388ca6807f000401a811a807b0d6c000403b829e118a016cb1d00ba2c4a015c5ed07ea0002012d0d501be400a011c6850d0e1c8a00fc3a30001007600080d70699005e0008b2f004d00467788000800f0284000c011003a009c003801f0002005c33e851f0bda128c2eb82d90046241c366847d091e27543b2867b2976180c0d380cd166d008e0d9826102c607a402f401f800217b400b82ab05c20f8a00ec6710002005c28f85ed0946027c022814d0f8600944958741003a007c12e865d26ee477c011818f22ea044a00fc14d008a46dc73d913f00d6007c0c781330aee02f200ec017000215d41f140118002005c28f85ed0946022400884c51212001c1ce89a50126053408c82df0f05004600085ed002e175c008814901fa1b1c4148601005a03240bd81a3004d004600b80010cfa06cc28f85ed0946004416c801d000200b405486c7012500760088001002e19f42f68199007e1baa008c0170002175c33e80110612009c2f681990dd607c436382470346023a008c001004e005c33e81b30bda147c25185d7003a07c436382d9011e00440d18042803b000400b867d03ce05dc00e818f09aa08bc049401d8002005c588937523bd006e0e780a50392072c0e68bb4802f007400d80170002128c04485ed0a360fbc5c6860326fe18b430f8a070b321d94015867b051100ae28d80010bda128c2cc876526fe2e34301938b004e04ec015803b040a19ec26a403b8cf6040a015c001077e146c2f684a30b324e2c015818d07b200ec07b91dd045500ee28d937f00022e3430185ed004e00ec06484eb0d6219dc89582a48077000428d8b8d0c0600c43669209190e2bca00ec9a10037006c00e8041007600042f6801704ee128c01380370002032497f821d049a2bec23984b7026a1404082925c807700f401d821c807b00042f6803d007e0a2201ec0010bda00b4358845504ca00042f6801704ee128c33c8765001a0a2c01e826728620c92020c0010bda3414013801b003a011c0d1821c8077000400b8277260218ec14584bd011a4b2200ec0010bda01046828017003600740208047004e068c0bd803b004e068c8ee8246807700042f6801b002e128c0d182c90d9a013c59b803b2861011e483800080830074000801b0082018c01380010bda005c25180df02f60b2409b926923ba1d941239431009d010600e801b002e011c01280490302000403b85ed0082128c02682f902f6023493488eb21f21d942b387490c161814004943f040e1074a5e8e47088603fc15e828701e10136000808d004a060400085ed009a00f459b404d800217b4012818100a612dca1a804c80a700f4051404d804a060425b8049000217b42199269042243e4092803d047901260128181000217b40a4808d007a024a023c0250002128c2f686610d62005c023891b0011011e00085ed0946198435893010c7600e625e9412803b006c00e8038804b00940004039800200e42f6803f805a1b1c000403d8bc210743c381db0f8204d439b85630aca13e42a28343112e45846994039800217b4042401d80021b2c9bb88930022037c013401b8002006c15a801703aa00742f680270276060418c828d01fa1b1c0478047038e04bc0d3401d856a060418c828d01fa000425185ed005a1b2c1f981a70bc247743c3826307f24f8c18d87930fa651f40e384db05f9006e0ea801701fa000425185ed03020074013813b001a098c01c81a7297a00ec00d403980021b340cb9423034d007600084a31a0a065c93481a7001a1d943b68263003750c40e340178002004c0038077002e00042f48575098a128c0ea81810072341491981a7004a023415a841d297a49a433b81c70eca04a472382bd0786098c143850101e24cfa00bc001098a128c00b802708fa1ac41dd80250036246c145401b804e000425183bb004a2424262847d0d62428c01e85e90aea16940c0801b01de024c59b80c524d218d447586770e0618fc3a486030886181410380fb01fe04d4193401b804e))) (q (ReplayFast.packedGroup 6 0x11f402f86b1052e03ec1d886790a021d948d681290185005600a818123ba030c00085ed09461694026805f020e17843c38110802b017c000800f08e6169402684a30bda041c48b4001800201dc0104001804e003c02280a50066003c0008091002a16ec04f4015801e03bc01a81148003011c0278105002a031c0004015801e03bc255804f063619b433580b3006a020c48680e3042e1dec02f8107021a00643a08014808f009c0078045014a00ce04c920b00d5003e0078013008a0294010813b094e00cc04f851b008e004c253803300c6008403b851b018e4e0402280a50302027c25e802100ee477419480910ace50bc2cd85a102a615643e9836f00be028417740638a36004c02280a5004204ec03b80c703022c0c019809f094e011e2298063040a21bc0c691dd012100ce0098047012201140528021027600cc0378501148101be0098045014a011c04880d902ea129c03788cb00d501be0098045014a008409d8033086a016c03f81ed08a6018a023c013004201dc0638002801f02d402684a3008e01c403780c1015e019c013847d0d62017c14b80fb016202a40c080ab001e19e40498765025102ae05a80b101520604251804d00be17b4055810723ba1e1c2f08111012502c603780c1016a013423e86b100be0a5c07d80eb073a043c00680aa815f03e405a406f816a012e02683ec808f02d402380110156012425180af006a012c049819902ee17b4114806101f608bc02f4061831e190c40e404b816a011c02484a3009a479418d80e106f609ac0ee81df0376012c0304047816a128c026806f0636011c07d80af006a17b49bb83f3018252f402f406f8152004403780aa808f02a400880ab008e01be8ee8092808f017c0548011015602d42bd85e1008e019c01381810276074c0c980d705a65052023d0af01690116023804500d6175c17480ef00de07dc315910323fe07741bd874f10de52748f2824a80df011c022912b00d5011e0108077018e03c2022c0eb0162007e0108031086a11cc9da84b905fe49741268afb088e17c409c87091036049418e4013a6e2009c023801304760b5402240138026011c9c3804480270114314938b003e004c834401f808a18a4026938b0bae3f348ee80cf2011000e001801e8003000c0378000815b02b4000406580ca0002084c0030211035609f800080f70354000407580f60002003c00700ea000208cc007066d044e00381b48223000c1fc410f80060f4a086c0030755042e003819481b7036c00040b981720002083c0070219041600193170001040e001825a8133000c04c41018a1a000207fc003112d03f600381bc81f7000c134405f8006017a07cd10f000103de6fd800081eb303c00040f18006517c00040ef8002000c0ac40ed88de0002073cca700010396001901c81c7001c0b040d7957e0002069d3bf000103469308000819b000c99640cb800e049a064c0072279031e00180d2816f02dc00040bf817e0002036c06d0001030e001900e8183000c84040bd8006422205dc003212502d600183448167000c18940af80063902055c00320fd02a60018fd0814f001c08f40a580060aba051c0031bd1028600186ce813f000c156409b80060a82049c003201902460018240811f000c215408d800610b2045c00304f50216001827480f3000c843407380063f4a038c00320f501ae00181f480cf030c00040638006067a030c003207d00be003802e80bb06a40004059835e000202bc0af00010156059800080a71334000404f89960002026c4c7000101260388000808f000c02f80010006011431484c70bae011c7eb8013212647740679014808f1acc4ad8044807f010c023840d007d011e6388c770f5a31d2022c51b25b9010e17a80430f5a1e843dd8d428087010c3d487b51add010e69f879b1a8100fe01f81ff199601f45df403f8006331403e8122807b000c13c402da1f21adc934828523fe029ca3887031c8e2eaa015c001086612f487c86b724d2049424086050c16036c2b484130429002e0008007098e17a42ba828280070004015800301ae00b49c082910002002c778802b01ae00341ab402d800200ac06b82ab006a000c016803d06ae0034148403d80560aac01a802d011600ac1558035005a002c0068001097a000c13e809d0f0e1ac41ae86a6807712f401d400b800200ac1558035001600b400683a680771e1c2f09482806b0224048402d80023bc41f2803d000e09fc000401d800e000426381270b121e0c083813e801700040bf800380061b2400e40038006002c01582ab0122006400ec02b000600f200cc007000209fc07a400b800200ac01a40038002001c015803f055602442658083194e191c0238073000600b4364816f0075000e000800b2482000c155802b0122329c32380710996011c18087431de245840398643010600fc00c803b00a60dbc16b85650092042c6788cf30f5633b200cc00100162afc0c98003055600ac0488ca70c8e01c4265804706021d0c01f807321be190c77880830d920134021804505ca21bc00c8379237e016400e40198002001c3a184cb06d21c6c2b280410b22163c00c4045800200ac005924105b601341558091194e191c03884cb008e0c043a18ef122c212fa005c0070002000c155802b0122329c32380710996011c1808743007e) (q (ReplayFast.packedGroup 6 0x3448d8008801b1ac4040400b801200142ba85e700e2004400a800f0946002c06a80810d6200342cc8549002601e405285fb0bf2199411a850a8027003c2f380810aea128c006859f02e6002400585990a92152c35880052642010c02c80cd011a0db401f400d8bce003c07c8081002e15d425180d500160264044801300e201ec0028003001a025c04f820900c6020c2ff85f90a96152433280e900324c8402b8059005e283c0284019932624dc00d401780ba0402006c017001e000c00e800900a6003c25180cb22ae0ccc4c9800d000a004400a841d0aea179c03d83d9012232dc61c807702bd005e004800d000a004400a841d001e020407c85750946035404c80890026179c038807b2642015c00b83d907ae02441728cbf196e03a42ff85f90f4200bc65d80510cba083a00bc00f00060072007c5e70aea014c00480050006011403f80a100ce02c40568b95094e146c4a98191006a26941e88b9d0f522de2006c3d1011d00260018019001e007c00990c9004240a400b800d1fde00242ba80a8802f007c00984a3000a006401090290006432401880810d6219e43b2813b002e477428089a50011008600f80190026128c00190c9001e020435886790eca17b4a1894711ced007e05780050032003c07c82eb094e146c22992df0c0601ac0e281888033000c07785ed003205cc010851f0b3a1d9400f84a301ee1ac433c4021803e000c07784a30bda03dc3588019030a39dc01083fd060900860bb8018803f0064001818102ee400c039903c8033000c077801901ce4ddc008863b0d62017c01c80088033001400c800321aa009406f805b08e601cc93b8447207a1c242828033239d006600f801900e6017c28f800301de17b41d880090042094c18f4021800603bc04086b1000a040c73b82bd004209341c190308043000c07780050bda128c03e80aa803f006402f851f000603bc2f684a3011203b4073937700c21ac40818c5301b5006602f800301de128c00c857b000a17b404086b10cf21d94a0b867710fa50fca18860308e6040c04782bd011608d403e8bbd01b64da41079060803300647e2800d00590066002813b01be4e8c00c90310022002470e802a8033001400180ef006e47748d685010762002200bc013148240a2002c0170041000e00285ed004200142f6806701e200142f6806727020bac2ed80190006007c037806b07e2019200fc0010276060406f93d103dd000e00285ed0032000c40786b10f0a007a002c4ab000a009c0104005800a03b439786e7003202d428f812a800b000c3638021004615ec00c938105d6019c05c800501be08e48ee824a8047000c04380a3095603540108003010e028c25580d5014e008c014851b095a0064358804105ba0b443c3801e8083000c04380a309560354053804f004600a42808001006212b400c86b115f608e41b881ee8053013c00c80030956166416c868d00424e042ae82eb026a093411c81ef0f0e310402a8b62804712ac00180870146029c256804f01aa006429680230b320b64344868d27020bac010806716aa2d6c5b1844324ba08e43c381ee804712ac00180870146029c02780190a2615140368343068e04c404984ab0006021c05180d5004212ac001808701460354033401fa86e000200cc003010e12ac03a85750bce01c4051400781fe08b42d680be8007012c00187810002001c89581170311001e000801900421aec142800700d1006600086bb00320082003c0030f0212ac13980950212324c003840d22422cd200cc001050a0114033813b16d22c3404d80e500ed001600f80648007008c025800110de104c0108067000612ac047815d0032002403591dd027609f4059857b0db20012001c045000600a40c8808f1635008e025877b0eea21bc0118001004201ac1ba938105a2527413e804101be07ba011c86f0002006435d83210449001602584ab000a01d404781030cd6008403380f116a21a141134005804221bc00080230cd2331c3018629013a01ac0c4823b0009008e11a9381013a0dd41b182d10c2a07bc02780f501ce190c29d864f0342038c04280c90406147401140ab886602ac25e890480bb160402e804d09be03f42028ded01a502d61a5833900ee121a059c04708262c2a013c02701a102c607782ea815f019c010409b866a0ccc04d407780ee054a028c07700a1019e03b80c6804f019c013406180c2039a055c6b7018900762cb801c80d3011403440a987c60112020c0ed0081029604480dc814712241f9409f80a603ca04cc4a30225025e251810a806b00d4083400b8946002a049c09b016d01ee029807a805301140144091873a0112041c61700890206026847c80ff1aec000407980a60462039c67d008901c602988b280df0114163406b808a0ada032c0450461018e2fd819a808f005485780008077010c02f403582320192019c9fd049900560198001009a00541f680bc802b000400a80730cfa030c28f805f007652f403c814301f500ce00a800f006e11cc02d8081026a04e4019800f08e6011c01a9276808f111c0074035801e016c2398001006a12dc04b845e806b1c2400784731c5500ce00780a308e610cc93b84470e1238ac384805b096e4b5422f84810be215ac18e4015802a037c00740158002128c00a8079001e00dc0268909017a) (ReplayFast.packedGroup 2 0x7001a0004002801501ce18ec9bb86b10006002c00493c10175001e0068001000a00549bb800901ce194435884a30016013408380490bda011c33c82970eca03ec01d9431000d00360068011094e003a008c0030161003e002800d00060024050807f046600f40338b5c801b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41385 : (runProg 6 (evenMask 217) (s41385,get4 s41385 0) p41385).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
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
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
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
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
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
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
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
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6291 := (m.poolC false [12, 63] [58] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6685 := (m.poolC false [46, 63] [24] 0 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6687 := (m.poolC false [46, 63] [58] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h6 h8 h16 h21 h22 h38 h46 h52 h55 h70 h80 h85 h100 h108 h110 h116 h119 h128 h134
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u134 := posOk (f:=f) (i:=134) ((endpointIff z 5 (by decide)).mpr h134)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u53 := (R u55 (R u37 (R u21 Z2716 21) 37) 55)
  have u57 := Z2912
  have u121 := Z2913
  have u194 := (R u134 Z3372 134)
  have u195 := (R u134 Z3373 134)
  have u198 := (R u134 Z3375 134)
  have u199 := (R u134 Z3376 134)
  have u201 := (R u134 Z3378 134)
  have u203 := (R u134 Z3380 134)
  have u204 := (R u203 Z3613 203)
  have u162 := (R Z3641 u204 204)
  have u163 := (R Z3651 u204 204)
  have u165 := (R Z3670 u204 204)
  have u168 := (R Z3696 u204 204)
  have u202 := (R u201 Z3756 201)
  have u175 := (R Z3757 u204 204)
  have u177 := (R Z3773 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u197 := (R u198 Z3854 198)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u192 := (R Z3888 u196 196)
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3415 u197 197)
  have u139 := (R Z3422 u193 193)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u146 := (R Z3491 u197 197)
  have u149 := (R Z3517 u193 193)
  have u152 := (R Z3546 u196 196)
  have u158 := (R Z3602 u200 200)
  have good : Claims4 f s41385 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3593,(R Z7286 u128 128),(R u1 Z3 1)⟩,⟨Z918,Z4446,Z918,Z918⟩,⟨(R u91 Z1590 91),(R Z5117 u100 100),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2537,Z6224,Z2537,Z2537⟩⟩,⟨⟨(R (R Z163 u8 8) u132 132),(R (R Z3992 u8 8) u22 22),Z7649,(R (R Z163 u8 8) u132 132)⟩,⟨Z1148,Z4602,Z1148,Z1148⟩,⟨(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53) u165 165),Z5366,(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53) u165 165),(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53) u165 165)⟩,⟨Z2783,Z6538,Z2783,Z2783⟩⟩,⟨⟨(R Z485 u138 138),Z4147,(R Z485 u138 138),(R Z485 u138 138)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4732,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2117,(R Z5550 u100 100),Z2117,Z2117⟩,⟨(R u57 Z2950 57),Z6771,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u16 (R u6 Z682 6) 16),Z4296,(R u16 (R u6 Z682 6) 16),(R u16 (R u6 Z682 6) 16)⟩,⟨(R u21 Z1456 21),(R (R Z4860 u8 8) u100 100),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u101 Z2317 101),Z5966,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u110 Z3204 110),(R Z7094 u128 128),(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3722,Z7350,(R u65 Z27 65)⟩,⟨(R u91 Z964 91),Z4492,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1634,Z5165,Z1634,Z1634⟩,⟨(R u116 Z2571 116),Z6354,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4024 u8 8),(R Z7696 u128 128),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R Z1196 u85 85) u119 119),Z4636,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u101 Z1932 101),(R Z5437 u22 22),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u55 Z2813 55),Z6584,(R u55 Z2813 55),(R u55 Z2813 55)⟩⟩,⟨⟨(R u27 Z528 27),Z4180,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1353,(R Z4761 u8 8),Z1353,Z1353⟩,⟨(R u108 Z2157 108),(R Z5713 u100 100),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2982 121),Z6826,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u16 Z734 16),(R (R Z4330 u22 22) u100 100),(R u16 Z734 16),(R u16 Z734 16)⟩,⟨Z1506,Z4904,Z1506,Z1506⟩,⟨(R u110 Z2380 110),Z5998,(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨Z3270,Z7132,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3835,Z7503,(R u1 Z44 1)⟩,⟨(R Z1011 u52 52),Z4530,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1712,(R Z5215 u22 22),Z1712,Z1712⟩,⟨(R Z2618 u52 52),Z6456,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨Z385,(R Z4062 u22 22),Z7745,Z385⟩,⟨Z1230,Z4668,Z1230,Z1230⟩,⟨(R u55 (R u37 Z1974 37) 55),(R (R Z5464 u22 22) u100 100),(R u55 (R u37 Z1974 37) 55),(R u55 (R u37 Z1974 37) 55)⟩,⟨Z2874,(R Z6628 u128 128),Z2874,Z2874⟩⟩,⟨⟨(R u16 Z582 16),Z4220,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u91 Z1387 91),(R Z4782 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2205 108),Z5751,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R Z6855 u128 128),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R u16 Z781 16),(R Z4366 u22 22),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1533,Z4968,Z1533,Z1533⟩,⟨Z2414,Z6126,Z2414,Z2414⟩,⟨(R Z3289 u192 192),Z7180,(R Z3289 u192 192),(R Z3289 u192 192)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3877,(R Z7538 u128 128),(R u1 Z101 1)⟩,⟨(R u116 Z1034 116),(R Z4568 u100 100),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R Z1788 u163 163),Z5297,(R Z1788 u163 163),(R Z1788 u163 163)⟩,⟨(R u116 Z2695 116),Z6495,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u65 Z437 65),Z4112,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1246,Z4700,Z1246,Z1246⟩,⟨Z2057,(R Z5493 u22 22),Z2057,Z2057⟩,⟨(R u121 Z2934 121),Z6745,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z642 u5 5) u141 141),Z4260,(R (R Z642 u5 5) u141 141),(R (R Z642 u5 5) u141 141)⟩,⟨(R u27 Z1403 27),(R (R Z4811 u8 8) u22 22),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 (R Z2273 u100 100) 108),Z5851,(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,⟨(R u121 Z3149 121),(R Z7052 u128 128),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4410,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1550,Z5081,Z1550,Z1550⟩,⟨(R u16 Z2445 16),(R Z6166 u128 128),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3514,Z7243,Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3656,Z7317,(R u1 Z10 1)⟩,⟨Z927,Z4456,Z927,Z927⟩,⟨(R u91 Z1597 91),(R Z5138 u100 100),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2551,Z6250,Z2551,Z2551⟩⟩,⟨⟨Z172,(R Z3998 u8 8),Z7657,Z172⟩,⟨(R u55 Z1157 55),Z4610,(R u55 Z1157 55),(R u55 Z1157 55)⟩,⟨(R u101 Z1892 101),Z5400,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2790,Z6552,Z2790,Z2790⟩⟩,⟨⟨Z501,Z4154,Z501,Z501⟩,⟨Z1328,(R Z4738 u8 8),Z1328,Z1328⟩,⟨(R (R Z2139 u44 44) u46 46),(R Z5598 u100 100),(R (R Z2139 u44 44) u46 46),(R (R Z2139 u44 44) u46 46)⟩,⟨(R u57 Z2954 57),Z6794,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z703,Z4304,Z703,Z703⟩,⟨Z1470,(R (R Z4866 u8 8) u100 100),Z1470,Z1470⟩,⟨(R u110 Z2365 110),Z5981,(R u110 Z2365 110),(R u110 Z2365 110)⟩,⟨(R u55 Z3220 55),Z7110,(R u55 Z3220 55),(R u55 Z3220 55)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,(R Z7361 u128 128),(R u65 Z31 65)⟩,⟨(R u91 Z973 91),Z4504,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5176,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u116 Z2579 116),Z6366,(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u135 135),(R Z4032 u8 8),(R Z7704 u128 128),(R (R (R Z323 u5 5) u8 8) u135 135)⟩,⟨(R (R Z1200 u85 85) u119 119),Z4644,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u101 Z1937 101),(R Z5445 u22 22),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R (R u55 (R Z2828 u53 53) 55) u183 183),Z6592,(R (R u55 (R Z2828 u53 53) 55) u183 183),(R (R u55 (R Z2828 u53 53) 55) u183 183)⟩⟩,⟨⟨(R u91 Z544 91),Z4188,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1357,(R Z4767 u8 8),Z1357,Z1357⟩,⟨(R u110 Z2161 110),Z5724,(R u110 Z2161 110),(R u110 Z2161 110)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6831,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z765,(R Z4338 u22 22),Z765,Z765⟩,⟨Z1513,Z4908,Z1513,Z1513⟩,⟨Z2386,Z6018,Z2386,Z2386⟩,⟨Z3274,Z7140,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3841,Z7513,(R u65 Z65 65)⟩,⟨(R Z1015 u52 52),Z4538,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R Z1737 u38 38) u162 162),(R Z5220 u22 22),(R (R Z1737 u38 38) u162 162),(R (R Z1737 u38 38) u162 162)⟩,⟨(R Z2646 u119 119),Z6461,(R Z2646 u119 119),(R Z2646 u119 119)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z4072,(R Z7767 u128 128),(R (R Z400 u70 70) u80 80)⟩,⟨Z1234,Z4676,Z1234,Z1234⟩,⟨(R u101 Z1995 101),(R (R Z5470 u22 22) u100 100),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u116 Z2898 116),(R Z6687 u128 128),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u108 Z600 108),Z4232,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1391 91),(R (R Z4789 u8 8) u100 100),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2252 108),(R Z5768 u100 100),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z3111 57),Z6875,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u16 Z789 16),Z4376,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1538,Z5011,Z1538,Z1538⟩,⟨Z2424,Z6136,Z2424,Z2424⟩,⟨Z3339,Z7207,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,Z7558,(R u65 Z117 65)⟩,⟨(R (R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53) u149 149),(R Z4578 u100 100),(R (R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53) u149 149),(R (R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53) u149 149)⟩,⟨(R Z1813 u100 100),(R Z5313 u22 22),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 (R Z2699 u100 100) 116),Z6503,(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩⟩,⟨⟨Z455,Z4120,Z455,Z455⟩,⟨Z1250,Z4708,Z1250,Z1250⟩,⟨Z2061,(R Z5503 u22 22),Z2061,Z2061⟩,⟨(R u121 Z2938 121),Z6752,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z665,Z4268,Z665,Z665⟩,⟨(R u91 Z1423 91),(R Z4822 u8 8),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2287 37),Z5869,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3169,Z7059,Z3169,Z3169⟩⟩,⟨⟨(R Z878 u85 85),Z4418,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1558 27),(R Z5091 u22 22),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u110 Z2463 110),Z6185,(R u110 Z2463 110),(R u110 Z2463 110)⟩,⟨Z3566,Z7249,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3710,Z7335,(R u65 Z19 65)⟩,⟨Z932,Z4464,Z932,Z932⟩,⟨(R u16 Z1616 16),Z5144,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨Z2561,Z6263,Z2561,Z2561⟩⟩,⟨⟨Z181,(R Z4008 u8 8),(R Z7666 u128 128),Z181⟩,⟨(R u21 Z1162 21),Z4618,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1896 101),(R Z5425 u22 22),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2797,(R Z6567 u128 128),Z2797,Z2797⟩⟩,⟨⟨Z508,Z4162,Z508,Z508⟩,⟨Z1344,(R Z4751 u8 8),Z1344,Z1344⟩,⟨(R (R Z2143 u44 44) u46 46),(R Z5610 u100 100),(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,⟨(R u121 Z2974 121),Z6801,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z4312,(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨(R Z1495 u85 85),(R Z4883 u8 8),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u110 Z2371 110),Z5986,(R u110 Z2371 110),(R u110 Z2371 110)⟩,⟨(R (R Z3259 u119 119) u128 128),Z7118,(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3782,(R Z7369 u128 128),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u91 Z982 91),(R Z4514 u100 100),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1659,Z5189,Z1659,Z1659⟩,⟨(R u116 Z2583 116),Z6372,(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨Z334,(R Z4040 u8 8),Z7724,Z334⟩,⟨Z1210,Z4652,Z1210,Z1210⟩,⟨(R u37 Z1960 37),(R Z5451 u22 22),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2859,Z6612,Z2859,Z2859⟩⟩,⟨⟨(R u91 Z557 91),(R Z4196 u22 22),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1378 91),(R Z4771 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2191 u44 44),Z5736,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6839,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4348 u22 22),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1525 u22 22) u158 158),Z4914,(R (R Z1525 u22 22) u158 158),(R (R Z1525 u22 22) u158 158)⟩,⟨Z2394,(R Z6027 u128 128),Z2394,Z2394⟩,⟨Z3278,Z7149,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3861,Z7522,(R Z87 u70 70)⟩,⟨(R u116 Z1025 116),Z4546,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R Z1762 u100 100),Z5233,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2678 116),Z6474,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4084 u100 100),Z7788,(R Z404 u80 80)⟩,⟨Z1238,Z4684,Z1238,Z1238⟩,⟨Z2028,(R Z5478 u22 22),Z2028,Z2028⟩,⟨(R u57 Z2916 57),Z6732,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u108 Z611 108),Z4244,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1395 27),(R (R Z4802 u8 8) u22 22),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2259 108),(R Z5788 u100 100),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z3124 57),Z7039,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R (R u16 (R Z798 u8 8) 16) u144 144),Z4390,(R (R u16 (R Z798 u8 8) 16) u144 144),(R (R u16 (R Z798 u8 8) 16) u144 144)⟩,⟨Z1542,Z5041,Z1542,Z1542⟩,⟨Z2430,Z6140,Z2430,Z2430⟩,⟨Z3410,Z7228,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3979 u8 8),Z7634,(R u65 Z127 65)⟩,⟨Z1136,(R Z4586 u100 100),Z1136,Z1136⟩,⟨Z1819,(R Z5320 u22 22),Z1819,Z1819⟩,⟨Z2753,Z6522,Z2753,Z2753⟩⟩,⟨⟨Z471,Z4128,Z471,Z471⟩,⟨Z1254,Z4716,Z1254,Z1254⟩,⟨(R u57 Z2070 57),(R Z5507 u22 22),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2942 121),Z6759,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z670,(R Z4276 u100 100),Z670,Z670⟩,⟨(R u91 Z1427 91),(R Z4838 u8 8),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u37 Z2296 37),Z5907,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R Z3181 u46 46),(R Z7067 u128 128),(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨Z892,Z4428,Z892,Z892⟩,⟨(R u27 Z1565 27),(R Z5095 u22 22),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u57 Z2490 57),Z6196,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3572,Z7257,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3716,Z7343,(R u65 Z23 65)⟩,⟨Z936,(R Z4476 u100 100),Z936,Z936⟩,⟨(R u16 Z1623 16),(R Z5150 u100 100),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R Z2565 u52 52),Z6282,(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨(R Z190 u100 100),(R Z4016 u8 8),Z7688,(R Z190 u100 100)⟩,⟨(R u55 Z1168 55),Z4626,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R u101 Z1901 101),(R Z5431 u22 22),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2803,Z6572,Z2803,Z2803⟩⟩,⟨⟨Z512,Z4172,Z512,Z512⟩,⟨Z1349,(R Z4755 u8 8),Z1349,Z1349⟩,⟨(R u110 Z2150 110),Z5656,(R u110 Z2150 110),(R u110 Z2150 110)⟩,⟨(R u121 Z2978 121),Z6819,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u16 Z728 16),(R Z4320 u22 22),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1500,(R Z4888 u8 8),Z1500,Z1500⟩,⟨(R u110 Z2376 110),Z5994,(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨Z3266,Z7125,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3789,Z7389,(R u6 (R u1 Z40 1) 6)⟩,⟨Z995,Z4522,Z995,Z995⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5211 u22 22),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2592,Z6450,Z2592,Z2592⟩⟩,⟨⟨Z348,(R Z4048 u8 8),Z7736,Z348⟩,⟨(R (R (R Z1224 u8 8) u22 22) u152 152),Z4660,(R (R (R Z1224 u8 8) u22 22) u152 152),(R (R (R Z1224 u8 8) u22 22) u152 152)⟩,⟨(R u55 (R u37 Z1970 37) 55),(R Z5460 u22 22),(R u55 (R u37 Z1970 37) 55),(R u55 (R u37 Z1970 37) 55)⟩,⟨(R u55 Z2867 55),Z6620,(R u55 Z2867 55),(R u55 Z2867 55)⟩⟩,⟨⟨(R u16 Z570 16),Z4204,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u91 Z1382 91),(R Z4775 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2197 108),Z5747,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R (R Z3073 u44 44) u52 52),(R Z6847 u128 128),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4358 u22 22),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1529,Z4933,Z1529,Z1529⟩,⟨(R Z2406 u175 175),Z6113,(R Z2406 u175 175),(R Z2406 u175 175)⟩,⟨Z3282,(R Z7171 u128 128),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3873,(R Z7530 u128 128),(R u1 Z91 1)⟩,⟨Z1029,(R Z4556 u100 100),Z1029,Z1029⟩,⟨Z1773,Z5264,Z1773,Z1773⟩,⟨(R u116 Z2686 116),(R Z6491 u128 128),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u1 Z411 1),Z4100,(R Z7811 u128 128),(R u1 Z411 1)⟩,⟨Z1242,Z4692,Z1242,Z1242⟩,⟨(R (R (R Z2037 u8 8) u38 38) u168 168),(R Z5485 u22 22),(R (R (R Z2037 u8 8) u38 38) u168 168),(R (R (R Z2037 u8 8) u38 38) u168 168)⟩,⟨(R u121 Z2930 121),Z6738,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z634,Z4252,Z634,Z634⟩,⟨(R u27 Z1399 27),(R (R Z4806 u8 8) u22 22),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2268 108),Z5836,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z3138 121),Z7044,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R (R u16 (R Z802 u8 8) 16) u144 144),Z4402,(R (R u16 (R Z802 u8 8) 16) u144 144),(R (R u16 (R Z802 u8 8) 16) u144 144)⟩,⟨Z1546,Z5065,Z1546,Z1546⟩,⟨Z2434,Z6157,Z2434,Z2434⟩,⟨Z3508,(R Z7237 u128 128),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z149,(R Z3986 u8 8),(R Z7642 u128 128),Z149⟩,⟨(R (R Z1144 u70 70) u85 85),Z4594,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5326 u22 22),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R (R (R (R Z2777 u22 22) u38 38) u53 53) u182 182),(R Z6531 u128 128),(R (R (R (R Z2777 u22 22) u38 38) u53 53) u182 182),(R (R (R (R Z2777 u22 22) u38 38) u53 53) u182 182)⟩⟩,⟨⟨(R Z480 u138 138),Z4138,(R Z480 u138 138),(R Z480 u138 138)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4724,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u121 Z2093 121),Z5538,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2946,Z6767,Z2946,Z2946⟩⟩,⟨⟨(R u16 Z674 16),Z4284,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1446,(R Z4855 u8 8),Z1446,Z1446⟩,⟨(R u110 (R u101 Z2310 101) 110),Z5959,(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,⟨(R u110 Z3194 110),Z7086,(R u110 Z3194 110),(R u110 Z3194 110)⟩⟩,⟨⟨(R (R Z906 u22 22) u146 146),Z4436,(R (R Z906 u22 22) u146 146),(R (R Z906 u22 22) u146 146)⟩,⟨(R u91 Z1580 91),(R Z5101 u22 22),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2519 121),Z6203,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3578,Z7267,Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3596,(R Z7291 u128 128),(R u1 Z5 1)⟩,⟨Z920,Z4448,Z920,Z920⟩,⟨(R u91 Z1591 91),Z5118,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2541,(R Z6230 u128 128),Z2541,Z2541⟩⟩,⟨⟨(R (R Z164 u8 8) u132 132),(R Z3994 u8 8),(R Z7651 u128 128),(R (R Z164 u8 8) u132 132)⟩,⟨(R u21 Z1151 21),Z4604,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1889 101),(R Z5375 u100 100),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2784,Z6539,Z2784,Z2784⟩⟩,⟨⟨Z488,Z4148,Z488,Z488⟩,⟨Z1307,(R Z4733 u8 8),Z1307,Z1307⟩,⟨Z2126,Z5583,Z2126,Z2126⟩,⟨(R u57 Z2951 57),Z6774,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u16 Z683 16),Z4298,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1457,(R (R Z4861 u8 8) u100 100),Z1457,Z1457⟩,⟨(R u101 Z2320 101),Z5967,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3206 u128 128),Z7107,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3724,(R Z7352 u128 128),(R u65 Z28 65)⟩,⟨(R u91 Z967 91),Z4498,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1643,Z5171,Z1643,Z1643⟩,⟨Z2573,Z6358,Z2573,Z2573⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4026 u8 8),Z7697,(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R Z1197 u85 85) u119 119),Z4638,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u110 (R u101 Z1933 101) 110),(R Z5441 u22 22),(R u110 (R u101 Z1933 101) 110),(R u110 (R u101 Z1933 101) 110)⟩,⟨(R u55 Z2815 55),Z6589,(R u55 Z2815 55),(R u55 Z2815 55)⟩⟩,⟨⟨(R u27 Z531 27),Z4182,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1354,(R Z4762 u8 8),Z1354,Z1354⟩,⟨(R u108 Z2158 108),(R Z5716 u100 100),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z2998,(R Z6828 u128 128),Z2998,Z2998⟩⟩,⟨⟨Z739,(R (R Z4332 u22 22) u100 100),Z739,Z739⟩,⟨Z1507,Z4905,Z1507,Z1507⟩,⟨(R u110 Z2381 110),Z5999,(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨Z3271,Z7134,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3837,Z7504,(R u1 Z45 1)⟩,⟨(R Z1012 u52 52),Z4532,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1726,(R Z5216 u22 22),Z1726,Z1726⟩,⟨(R u116 Z2623 116),Z6457,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨Z386,(R Z4064 u22 22),(R Z7747 u128 128),Z386⟩,⟨Z1231,Z4670,Z1231,Z1231⟩,⟨(R u101 Z1985 101),(R (R Z5465 u22 22) u100 100),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2875,Z6678,Z2875,Z2875⟩⟩,⟨⟨(R Z589 u44 44),Z4222,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1388 91),(R Z4783 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2207,Z5752,Z2207,Z2207⟩,⟨(R u116 (R u108 Z3098 108) 116),Z6858,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4368 u22 22),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1534,Z4972,Z1534,Z1534⟩,⟨Z2415,Z6130,Z2415,Z2415⟩,⟨Z3331,Z7183,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3878,Z7541,(R u1 Z103 1)⟩,⟨(R u116 Z1035 116),(R Z4572 u100 100),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R Z1789 u163 163),Z5305,(R Z1789 u163 163),(R Z1789 u163 163)⟩,⟨(R u116 (R Z2696 u100 100) 116),Z6498,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩⟩,⟨⟨(R u65 Z441 65),Z4114,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1247,Z4702,Z1247,Z1247⟩,⟨(R Z2058 u100 100),(R Z5496 u22 22),(R Z2058 u100 100),(R Z2058 u100 100)⟩,⟨(R u121 Z2935 121),(R Z6747 u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z643 u5 5) u141 141),Z4262,(R (R Z643 u5 5) u141 141),(R (R Z643 u5 5) u141 141)⟩,⟨(R u27 Z1404 27),(R (R Z4812 u8 8) u22 22),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 (R Z2274 u100 100) 108),Z5852,(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,⟨Z3155,Z7054,Z3155,Z3155⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4412,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1551,(R Z5088 u22 22),Z1551,Z1551⟩,⟨(R u16 Z2455 16),(R Z6167 u128 128),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3515,Z7245,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3658,Z7332,(R u1 Z15 1)⟩,⟨Z929,Z4458,Z929,Z929⟩,⟨(R u91 Z1598 91),Z5139,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2558,Z6254,Z2558,Z2558⟩⟩,⟨⟨Z175,(R Z4000 u8 8),(R Z7659 u128 128),Z175⟩,⟨(R u55 Z1158 55),Z4612,(R u55 Z1158 55),(R u55 Z1158 55)⟩,⟨(R u101 Z1893 101),Z5402,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2792,Z6558,Z2792,Z2792⟩⟩,⟨⟨Z504,Z4156,Z504,Z504⟩,⟨Z1329,(R Z4740 u8 8),Z1329,Z1329⟩,⟨(R (R Z2140 u44 44) u46 46),Z5601,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨(R u57 Z2955 57),Z6796,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u110 Z704 110),Z4306,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1477,(R (R Z4867 u8 8) u100 100),Z1477,Z1477⟩,⟨(R u110 Z2367 110),Z5982,(R u110 Z2367 110),(R u110 Z2367 110)⟩,⟨Z3221,Z7113,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3775,Z7362,(R u65 Z32 65)⟩,⟨(R u91 Z977 91),Z4508,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5177,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u116 Z2580 116),Z6369,(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u135 135),(R Z4034 u8 8),Z7707,(R (R (R Z324 u5 5) u8 8) u135 135)⟩,⟨Z1201,Z4646,Z1201,Z1201⟩,⟨(R u110 (R u101 Z1939 101) 110),(R Z5446 u22 22),(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,⟨(R (R u55 (R Z2829 u53 53) 55) u183 183),(R Z6598 u128 128),(R (R u55 (R Z2829 u53 53) 55) u183 183),(R (R u55 (R Z2829 u53 53) 55) u183 183)⟩⟩,⟨⟨(R u91 Z548 91),Z4190,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1358,(R Z4768 u8 8),Z1358,Z1358⟩,⟨(R u110 Z2162 110),Z5732,(R u110 Z2162 110),(R u110 Z2162 110)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6834,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z766,(R Z4342 u22 22),Z766,Z766⟩,⟨Z1519,Z4909,Z1519,Z1519⟩,⟨Z2388,Z6020,Z2388,Z2388⟩,⟨Z3275,Z7142,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3858,Z7514,(R u65 Z69 65)⟩,⟨Z1018,Z4540,Z1018,Z1018⟩,⟨(R Z1759 u100 100),(R Z5221 u22 22),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2674 116),Z6462,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z4078,Z7771,(R (R Z401 u70 70) u80 80)⟩,⟨Z1235,Z4678,Z1235,Z1235⟩,⟨(R u101 Z1997 101),(R (R Z5471 u22 22) u100 100),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2901,(R Z6688 u128 128),Z2901,Z2901⟩⟩,⟨⟨Z605,Z4238,Z605,Z605⟩,⟨(R u91 Z1392 91),(R (R Z4799 u8 8) u22 22),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2253 108),(R Z5773 u100 100),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z3112 57),(R Z6877 u128 128),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u16 Z790 16),Z4378,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1539,(R Z5020 u100 100),Z1539,Z1539⟩,⟨Z2427,Z6137,Z2427,Z2427⟩,⟨Z3341,Z7210,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3974 u8 8),(R Z7560 u128 128),(R u65 Z118 65)⟩,⟨(R (R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53) u149 149),(R Z4580 u100 100),(R (R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53) u149 149),(R (R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53) u149 149)⟩,⟨(R Z1814 u100 100),(R Z5315 u22 22),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u101 Z2732 101),Z6504,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z459,Z4122,Z459,Z459⟩,⟨Z1251,Z4710,Z1251,Z1251⟩,⟨(R Z2062 u100 100),(R Z5504 u22 22),(R Z2062 u100 100),(R Z2062 u100 100)⟩,⟨(R u121 Z2939 121),Z6753,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z666,Z4270,Z666,Z666⟩,⟨(R u91 Z1424 91),(R Z4827 u8 8),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z2290 37),Z5870,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3171,Z7060,Z3171,Z3171⟩⟩,⟨⟨Z883,Z4420,Z883,Z883⟩,⟨(R u27 Z1559 27),(R (R Z5092 u22 22) u100 100),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u108 Z2466 108),Z6186,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3568,Z7252,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3712,Z7338,(R u65 Z20 65)⟩,⟨Z933,Z4466,Z933,Z933⟩,⟨(R u16 Z1620 16),Z5145,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R Z2562 u52 52),Z6264,(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨Z184,(R (R Z4010 u8 8) u100 100),Z7679,Z184⟩,⟨(R u55 (R u21 Z1163 21) 55),Z4620,(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨(R u101 Z1897 101),(R Z5427 u22 22),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2800,(R Z6568 u128 128),Z2800,Z2800⟩⟩,⟨⟨Z509,Z4164,Z509,Z509⟩,⟨Z1345,(R Z4752 u8 8),Z1345,Z1345⟩,⟨(R u110 (R u108 Z2144 108) 110),(R Z5616 u100 100),(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,⟨(R u121 Z2975 121),Z6803,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z724,(R Z4314 u22 22),Z724,Z724⟩,⟨Z1496,(R Z4884 u8 8),Z1496,Z1496⟩,⟨(R u110 Z2373 110),Z5990,(R u110 Z2373 110),(R u110 Z2373 110)⟩,⟨(R Z3260 u128 128),Z7119,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3783,Z7372,(R u1 Z37 1)⟩,⟨Z985,(R Z4516 u100 100),Z985,Z985⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5190,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2584,Z6382,Z2584,Z2584⟩⟩,⟨⟨Z335,(R Z4042 u8 8),(R Z7726 u128 128),Z335⟩,⟨Z1219,Z4654,Z1219,Z1219⟩,⟨(R u55 (R u37 Z1961 37) 55),(R Z5452 u22 22),(R u55 (R u37 Z1961 37) 55),(R u55 (R u37 Z1961 37) 55)⟩,⟨(R u55 Z2861 55),Z6617,(R u55 Z2861 55),(R u55 Z2861 55)⟩⟩,⟨⟨(R u91 Z558 91),Z4198,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1379 91),(R Z4772 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2193 u44 44),Z5737,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6840,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4352 u22 22),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1526 u22 22) u158 158),Z4918,(R (R Z1526 u22 22) u158 158),(R (R Z1526 u22 22) u158 158)⟩,⟨Z2395,(R Z6028 u128 128),Z2395,Z2395⟩,⟨Z3279,(R Z7151 u128 128),Z3279,Z3279⟩⟩⟩,⟨⟨⟨Z88,Z3862,Z7523,Z88⟩,⟨Z1026,Z4548,Z1026,Z1026⟩,⟨Z1763,Z5234,Z1763,Z1763⟩,⟨(R u116 Z2680 116),Z6482,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z4088,(R Z7790 u128 128),(R (R Z405 u70 70) u80 80)⟩,⟨Z1239,Z4686,Z1239,Z1239⟩,⟨(R (R (R Z2033 u8 8) u38 38) u168 168),(R Z5479 u22 22),(R (R (R Z2033 u8 8) u38 38) u168 168),(R (R (R Z2033 u8 8) u38 38) u168 168)⟩,⟨(R u57 Z2917 57),Z6734,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z612 u80 80),Z4246,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u27 Z1396 27),(R (R (R Z4803 u8 8) u22 22) u100 100),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2261 108),Z5815,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z3132 121),Z7041,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R u16 (R Z799 u8 8) 16) u144 144),Z4392,(R (R u16 (R Z799 u8 8) 16) u144 144),(R (R u16 (R Z799 u8 8) 16) u144 144)⟩,⟨Z1543,Z5051,Z1543,Z1543⟩,⟨Z2431,Z6150,Z2431,Z2431⟩,⟨Z3432,Z7229,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3980 u8 8),Z7635,(R u65 Z129 65)⟩,⟨Z1139,(R Z4588 u100 100),Z1139,Z1139⟩,⟨Z1822,(R Z5323 u22 22),Z1822,Z1822⟩,⟨Z2764,Z6524,Z2764,Z2764⟩⟩,⟨⟨Z472,(R Z4130 u22 22),Z472,Z472⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4718,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u57 Z2074 57),(R Z5508 u22 22),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2943 121),Z6761,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z671,Z4278,Z671,Z671⟩,⟨(R u91 Z1428 91),(R Z4842 u8 8),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2299 u46 46),Z5923,(R Z2299 u46 46),(R Z2299 u46 46)⟩,⟨(R Z3183 u46 46),Z7083,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z898,(R Z4430 u100 100),Z898,Z898⟩,⟨(R u27 Z1566 27),(R Z5098 u22 22),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u57 Z2497 57),Z6198,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3574,Z7260,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3718,Z7344,(R u65 Z24 65)⟩,⟨(R u27 Z941 27),Z4480,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u16 Z1625 16),(R Z5156 u100 100),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R Z2567 u52 52),(R Z6290 u128 128),(R Z2567 u52 52),(R Z2567 u52 52)⟩⟩,⟨⟨(R Z191 u100 100),(R Z4018 u8 8),Z7689,(R Z191 u100 100)⟩,⟨Z1180,Z4628,Z1180,Z1180⟩,⟨(R u101 Z1902 101),(R Z5432 u22 22),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2804,Z6581,Z2804,Z2804⟩⟩,⟨⟨(R u27 Z518 27),Z4174,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1350,(R Z4757 u8 8),Z1350,Z1350⟩,⟨(R u110 (R u108 Z2154 108) 110),Z5659,(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,⟨(R u121 Z2979 121),Z6820,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4324 u22 22),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1501,(R Z4898 u8 8),Z1501,Z1501⟩,⟨(R u110 Z2377 110),Z5995,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨Z3267,(R Z7127 u128 128),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3792,(R Z7391 u128 128),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1001,Z4524,Z1001,Z1001⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z5212 u22 22) u100 100),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2594,Z6453,Z2594,Z2594⟩⟩,⟨⟨Z349,Z4052,Z7738,Z349⟩,⟨(R (R (R Z1225 u8 8) u22 22) u152 152),Z4662,(R (R (R Z1225 u8 8) u22 22) u152 152),(R (R (R Z1225 u8 8) u22 22) u152 152)⟩,⟨(R u37 Z1971 37),(R Z5461 u22 22),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u55 Z2868 55),(R Z6625 u128 128),(R u55 Z2868 55),(R u55 Z2868 55)⟩⟩,⟨⟨(R u16 Z576 16),Z4210,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u91 Z1383 91),(R Z4777 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2198 108),Z5748,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R Z3074 u52 52),Z6848,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z776,(R Z4360 u22 22),Z776,Z776⟩,⟨Z1530,(R Z4954 u22 22),Z1530,Z1530⟩,⟨(R Z2407 u175 175),Z6114,(R Z2407 u175 175),(R Z2407 u175 175)⟩,⟨Z3283,Z7177,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,Z7531,(R u1 Z92 1)⟩,⟨(R u116 Z1030 116),(R Z4560 u100 100),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1775,(R Z5276 u100 100),Z1775,Z1775⟩,⟨(R u116 Z2688 116),(R Z6492 u128 128),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u1 Z415 1),Z4106,(R Z7816 u128 128),(R u1 Z415 1)⟩,⟨Z1243,Z4694,Z1243,Z1243⟩,⟨Z2047,(R Z5487 u22 22),Z2047,Z2047⟩,⟨(R u121 Z2931 121),Z6739,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z637,(R Z4254 u22 22),Z637,Z637⟩,⟨(R u27 Z1400 27),(R (R Z4807 u8 8) u22 22),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 (R Z2270 u100 100) 108),Z5847,(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,⟨(R u121 Z3142 121),Z7045,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R (R u16 (R Z803 u8 8) 16) u144 144),Z4404,(R (R u16 (R Z803 u8 8) 16) u144 144),(R (R u16 (R Z803 u8 8) 16) u144 144)⟩,⟨Z1547,Z5066,Z1547,Z1547⟩,⟨Z2435,Z6158,Z2435,Z2435⟩,⟨Z3509,Z7238,Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z151,(R Z3988 u8 8),Z7643,Z151⟩,⟨(R (R Z1145 u70 70) u85 85),Z4596,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5329,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R (R (R (R Z2778 u22 22) u38 38) u53 53) u182 182),(R Z6532 u128 128),(R (R (R (R Z2778 u22 22) u38 38) u53 53) u182 182),(R (R (R (R Z2778 u22 22) u38 38) u53 53) u182 182)⟩⟩,⟨⟨(R Z481 u138 138),Z4140,(R Z481 u138 138),(R Z481 u138 138)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4726,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2100 121),(R Z5544 u100 100),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2947 57),Z6768,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u6 Z676 6),Z4286,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨Z1447,(R Z4856 u8 8),Z1447,Z1447⟩,⟨(R u110 (R u101 Z2311 101) 110),Z5960,(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,⟨(R u110 Z3201 110),Z7087,(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩,⟨⟨(R (R Z908 u22 22) u146 146),Z4438,(R (R Z908 u22 22) u146 146),(R (R Z908 u22 22) u146 146)⟩,⟨(R u91 Z1584 91),(R Z5105 u100 100),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2525 121),Z6204,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3579,Z7269,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3619,Z7310,(R u1 Z6 1)⟩,⟨Z922,Z4450,Z922,Z922⟩,⟨(R u91 Z1592 91),Z5121,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2547,Z6238,Z2547,Z2547⟩⟩,⟨⟨(R (R Z166 u8 8) u132 132),(R Z3995 u8 8),Z7652,(R (R Z166 u8 8) u132 132)⟩,⟨(R u55 (R u21 Z1152 21) 55),Z4606,(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨(R u101 Z1890 101),(R Z5381 u100 100),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2786,Z6540,Z2786,Z2786⟩⟩,⟨⟨Z497,(R Z4150 u100 100),Z497,Z497⟩,⟨Z1319,(R Z4735 u8 8),Z1319,Z1319⟩,⟨Z2137,Z5585,Z2137,Z2137⟩,⟨(R u57 Z2952 57),Z6776,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u16 (R u6 Z685 6) 16),Z4300,(R u16 (R u6 Z685 6) 16),(R u16 (R u6 Z685 6) 16)⟩,⟨(R u21 Z1461 21),(R (R Z4862 u8 8) u100 100),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u101 Z2322 101),Z5968,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3211,Z7108,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3739,Z7354,(R u65 Z29 65)⟩,⟨(R u91 Z970 91),Z4500,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1653 u80 80),Z5174,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2574,Z6362,Z2574,Z2574⟩⟩,⟨⟨Z300,(R Z4028 u8 8),Z7700,Z300⟩,⟨(R (R Z1198 u85 85) u119 119),Z4640,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u101 Z1934 101),(R Z5442 u22 22),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u55 Z2824 55),Z6590,(R u55 Z2824 55),(R u55 Z2824 55)⟩⟩,⟨⟨(R Z534 u139 139),Z4184,(R Z534 u139 139),(R Z534 u139 139)⟩,⟨Z1355,(R Z4764 u8 8),Z1355,Z1355⟩,⟨(R u108 Z2159 108),Z5718,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z2999,Z6829,Z2999,Z2999⟩⟩,⟨⟨Z761,(R Z4334 u22 22),Z761,Z761⟩,⟨Z1510,(R Z4906 u22 22),Z1510,Z1510⟩,⟨Z2382,Z6000,Z2382,Z2382⟩,⟨Z3272,(R Z7136 u128 128),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3839,(R Z7511 u128 128),(R u65 Z63 65)⟩,⟨(R Z1013 u52 52),Z4534,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R (R Z1734 u38 38) u162 162),(R Z5218 u22 22),(R (R Z1734 u38 38) u162 162),(R (R Z1734 u38 38) u162 162)⟩,⟨(R u116 Z2624 116),Z6458,(R u116 Z2624 116),(R u116 Z2624 116)⟩⟩,⟨⟨Z389,Z4068,Z7760,Z389⟩,⟨Z1232,Z4672,Z1232,Z1232⟩,⟨(R u101 Z1986 101),(R (R Z5466 u22 22) u100 100),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2879,(R Z6685 u128 128),Z2879,Z2879⟩⟩,⟨⟨Z593,Z4226,Z593,Z593⟩,⟨(R u91 Z1389 91),(R (R Z4784 u8 8) u22 22),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2222,(R Z5760 u100 100),Z2222,Z2222⟩,⟨Z3105,Z6860,Z3105,Z3105⟩⟩,⟨⟨(R u16 Z784 16),Z4370,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1535,Z4978,Z1535,Z1535⟩,⟨Z2418,Z6132,Z2418,Z2418⟩,⟨Z3335,(R Z7187 u128 128),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3879,Z7543,(R u65 Z115 65)⟩,⟨Z1036,(R Z4574 u100 100),Z1036,Z1036⟩,⟨Z1811,Z5308,Z1811,Z1811⟩,⟨(R u116 (R Z2697 u100 100) 116),Z6501,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩⟩,⟨⟨(R u65 Z443 65),Z4116,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1248,Z4704,Z1248,Z1248⟩,⟨(R Z2059 u100 100),(R Z5500 u22 22),(R Z2059 u100 100),(R Z2059 u100 100)⟩,⟨(R u121 Z2936 121),Z6748,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z647,Z4264,Z647,Z647⟩,⟨(R u91 Z1421 91),(R Z4815 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 (R Z2275 u100 100) 108),Z5861,(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,⟨Z3158,Z7056,Z3158,Z3158⟩⟩,⟨⟨(R u65 Z859 65),Z4414,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1552,(R Z5089 u22 22),Z1552,Z1552⟩,⟨(R (R Z2456 u44 44) u46 46),(R Z6168 u128 128),(R (R Z2456 u44 44) u46 46),(R (R Z2456 u44 44) u46 46)⟩,⟨Z3563,(R Z7247 u128 128),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3707,Z7333,(R u1 Z16 1)⟩,⟨Z930,Z4460,Z930,Z930⟩,⟨Z1606,Z5141,Z1606,Z1606⟩,⟨Z2559,Z6258,Z2559,Z2559⟩⟩,⟨⟨Z178,(R Z4004 u8 8),Z7662,Z178⟩,⟨(R u21 Z1160 21),Z4614,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1894 101),Z5416,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2794,(R Z6565 u128 128),Z2794,Z2794⟩⟩,⟨⟨Z506,Z4158,Z506,Z506⟩,⟨Z1330,(R Z4747 u8 8),Z1330,Z1330⟩,⟨(R Z2141 u44 44),Z5604,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z2956 57),Z6797,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u110 Z707 110),Z4308,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1483,(R Z4869 u8 8),Z1483,Z1483⟩,⟨(R u110 Z2368 110),Z5983,(R u110 Z2368 110),(R u110 Z2368 110)⟩,⟨Z3234,Z7115,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3776,Z7365,(R u65 Z33 65)⟩,⟨(R u91 Z979 91),Z4510,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5187,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u116 Z2581 116),Z6370,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R (R Z326 u5 5) u135 135),(R Z4036 u8 8),Z7709,(R (R Z326 u5 5) u135 135)⟩,⟨Z1206,Z4648,Z1206,Z1206⟩,⟨Z1958,(R Z5447 u22 22),Z1958,Z1958⟩,⟨(R (R u55 (R Z2830 u53 53) 55) u183 183),(R Z6600 u128 128),(R (R u55 (R Z2830 u53 53) 55) u183 183),(R (R u55 (R Z2830 u53 53) 55) u183 183)⟩⟩,⟨⟨(R u91 Z550 91),Z4192,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1364 27),(R (R Z4769 u8 8) u22 22),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2170,Z5734,Z2170,Z2170⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6836,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z768,(R Z4344 u22 22),Z768,Z768⟩,⟨(R (R Z1521 u22 22) u158 158),Z4910,(R (R Z1521 u22 22) u158 158),(R (R Z1521 u22 22) u158 158)⟩,⟨Z2389,(R Z6025 u128 128),Z2389,Z2389⟩,⟨Z3276,(R Z7144 u128 128),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3859,Z7517,(R u65 Z70 65)⟩,⟨(R u116 Z1019 116),Z4542,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1760 u100 100),Z5230,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2675 116),Z6463,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R Z402 u70 70),Z4080,Z7773,(R Z402 u70 70)⟩,⟨Z1236,Z4680,Z1236,Z1236⟩,⟨(R u101 Z1999 101),(R (R Z5472 u22 22) u100 100),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u116 Z2904 116),(R Z6706 u128 128),(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R u108 Z606 108),Z4240,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1393 91),(R (R Z4800 u8 8) u22 22),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2255 108),(R Z5782 u100 100),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z3117 57),(R Z6882 u128 128),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u16 Z793 16),Z4380,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1540,Z5039,Z1540,Z1540⟩,⟨Z2428,Z6138,Z2428,Z2428⟩,⟨Z3403,Z7212,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3976 u8 8),(R Z7565 u128 128),(R u65 Z125 65)⟩,⟨Z1132,(R Z4582 u100 100),Z1132,Z1132⟩,⟨(R Z1815 u100 100),(R Z5318 u22 22),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u101 Z2734 101),Z6514,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z463,Z4124,Z463,Z463⟩,⟨Z1252,Z4712,Z1252,Z1252⟩,⟨(R Z2063 u100 100),(R Z5505 u22 22),(R Z2063 u100 100),(R Z2063 u100 100)⟩,⟨(R u121 Z2940 121),Z6755,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z668,Z4272,Z668,Z668⟩,⟨(R u91 Z1425 91),(R (R Z4828 u8 8) u100 100),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2291 37),Z5871,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3173,Z7063,Z3173,Z3173⟩⟩,⟨⟨Z885,Z4424,Z885,Z885⟩,⟨(R u27 Z1560 27),(R Z5093 u22 22),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u110 (R u108 Z2472 108) 110),Z6190,(R u110 (R u108 Z2472 108) 110),(R u110 (R u108 Z2472 108) 110)⟩,⟨Z3569,Z7254,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3713,Z7340,(R u65 Z21 65)⟩,⟨Z934,Z4468,Z934,Z934⟩,⟨Z1621,Z5146,Z1621,Z1621⟩,⟨(R Z2563 u52 52),Z6274,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨Z188,(R (R Z4012 u8 8) u100 100),(R Z7681 u128 128),Z188⟩,⟨(R u55 (R u21 Z1164 21) 55),Z4622,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨(R u101 Z1898 101),(R Z5428 u22 22),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2801,Z6570,Z2801,Z2801⟩⟩,⟨⟨Z510,Z4168,Z510,Z510⟩,⟨Z1346,(R (R Z4753 u8 8) u22 22),Z1346,Z1346⟩,⟨(R u108 Z2145 108),Z5636,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2976 121),(R Z6805 u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u16 Z725 16),(R Z4316 u22 22),(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R Z1498 u85 85),(R Z4885 u8 8),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u110 Z2374 110),Z5992,(R u110 Z2374 110),(R u110 Z2374 110)⟩,⟨(R (R Z3262 u119 119) u128 128),Z7120,(R (R Z3262 u119 119) u128 128),(R (R Z3262 u119 119) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3784,Z7374,(R u1 Z38 1)⟩,⟨Z989,Z4518,Z989,Z989⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5193 u22 22),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2585,Z6390,Z2585,Z2585⟩⟩,⟨⟨Z346,(R Z4044 u8 8),(R Z7731 u128 128),Z346⟩,⟨(R (R (R Z1222 u8 8) u22 22) u152 152),Z4656,(R (R (R Z1222 u8 8) u22 22) u152 152),(R (R (R Z1222 u8 8) u22 22) u152 152)⟩,⟨(R u37 Z1962 37),(R Z5453 u22 22),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u55 Z2862 55),Z6618,(R u55 Z2862 55),(R u55 Z2862 55)⟩⟩,⟨⟨Z565,Z4200,Z565,Z565⟩,⟨(R u91 Z1380 91),(R Z4773 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2194 u44 44),Z5739,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6843,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4354 u22 22),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1527,Z4926,Z1527,Z1527⟩,⟨Z2398,Z6102,Z2398,Z2398⟩,⟨Z3280,Z7164,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3863,Z7526,(R u1 Z89 1)⟩,⟨Z1027,Z4550,Z1027,Z1027⟩,⟨Z1765,(R Z5248 u100 100),Z1765,Z1765⟩,⟨(R u116 Z2682 116),(R Z6489 u128 128),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨Z406,Z4094,(R Z7795 u128 128),Z406⟩,⟨Z1240,Z4688,Z1240,Z1240⟩,⟨(R (R (R Z2034 u8 8) u38 38) u168 168),(R Z5480 u22 22),(R (R (R Z2034 u8 8) u38 38) u168 168),(R (R (R Z2034 u8 8) u38 38) u168 168)⟩,⟨(R u57 Z2926 57),Z6736,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z618,Z4248,Z618,Z618⟩,⟨(R u27 Z1397 27),(R (R Z4804 u8 8) u22 22),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2262 108),Z5819,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z3136 121),Z7042,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R (R u16 Z800 16) u144 144),Z4394,(R (R u16 Z800 16) u144 144),(R (R u16 Z800 16) u144 144)⟩,⟨Z1544,(R Z5058 u22 22),Z1544,Z1544⟩,⟨Z2432,Z6151,Z2432,Z2432⟩,⟨Z3433,Z7230,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3982 u8 8),Z7638,(R u65 Z130 65)⟩,⟨(R (R Z1142 u70 70) u85 85),Z4590,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨Z1825,(R Z5324 u22 22),Z1825,Z1825⟩,⟨(R (R (R Z2774 u38 38) u53 53) u182 182),(R Z6529 u128 128),(R (R (R Z2774 u38 38) u53 53) u182 182),(R (R (R Z2774 u38 38) u53 53) u182 182)⟩⟩,⟨⟨Z475,(R Z4132 u22 22),Z475,Z475⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4720,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u57 Z2076 57),Z5510,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2944 121),(R Z6763 u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u16 Z672 16),Z4280,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R u91 Z1429 91),(R (R Z4849 u8 8) u100 100),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u110 (R u101 Z2304 101) 110),Z5957,(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,⟨(R u110 Z3192 110),Z7084,(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩,⟨⟨(R (R Z904 u22 22) u146 146),(R Z4432 u100 100),(R (R Z904 u22 22) u146 146),(R (R Z904 u22 22) u146 146)⟩,⟨(R u27 Z1570 27),(R Z5099 u22 22),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R Z2511 u53 53) u177 177),Z6201,(R (R Z2511 u53 53) u177 177),(R (R Z2511 u53 53) u177 177)⟩,⟨Z3575,Z7262,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,Z7345,(R u65 Z25 65)⟩,⟨(R u27 Z945 27),Z4486,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u16 Z1626 16),Z5158,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u116 Z2568 116),(R Z6291 u128 128),(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨(R Z192 u100 100),(R Z4020 u8 8),Z7692,(R Z192 u100 100)⟩,⟨Z1182,Z4630,Z1182,Z1182⟩,⟨(R u101 Z1903 101),(R (R Z5433 u22 22) u100 100),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2805,Z6582,Z2805,Z2805⟩⟩,⟨⟨(R u27 Z522 27),Z4176,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1351,(R (R Z4758 u8 8) u100 100),Z1351,Z1351⟩,⟨(R u110 (R u108 Z2155 108) 110),(R Z5671 u100 100),(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,⟨(R u121 Z2980 121),Z6821,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u16 Z731 16),(R Z4326 u22 22),(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1503,(R Z4900 u8 8),Z1503,Z1503⟩,⟨(R u110 Z2378 110),Z5996,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨Z3268,Z7128,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3830,(R Z7396 u128 128),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1003,Z4526,Z1003,Z1003⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5213 u22 22),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u55 Z2606 55),Z6454,(R u55 Z2606 55),(R u55 Z2606 55)⟩⟩,⟨⟨Z350,Z4054,(R Z7740 u128 128),Z350⟩,⟨(R (R (R Z1227 u8 8) u22 22) u152 152),Z4664,(R (R (R Z1227 u8 8) u22 22) u152 152),(R (R (R Z1227 u8 8) u22 22) u152 152)⟩,⟨(R u55 (R u37 Z1972 37) 55),(R Z5462 u22 22),(R u55 (R u37 Z1972 37) 55),(R u55 (R u37 Z1972 37) 55)⟩,⟨(R u55 Z2869 55),(R Z6626 u128 128),(R u55 Z2869 55),(R u55 Z2869 55)⟩⟩,⟨⟨(R u16 Z577 16),Z4212,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u91 Z1384 91),(R Z4778 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2201 108),Z5749,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R (R Z3076 u44 44) u52 52),Z6851,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u16 Z778 16),(R Z4362 u22 22),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1531,(R Z4955 u22 22),Z1531,Z1531⟩,⟨(R Z2408 u175 175),Z6115,(R Z2408 u175 175),(R Z2408 u175 175)⟩,⟨Z3284,Z7178,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3875,Z7534,(R u1 Z99 1)⟩,⟨(R u116 Z1031 116),(R Z4562 u100 100),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z1786 u163 163),Z5288,(R Z1786 u163 163),(R Z1786 u163 163)⟩,⟨(R u116 Z2691 116),Z6493,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R u1 Z424 1),Z4108,(R Z7847 u128 128),(R u1 Z424 1)⟩,⟨Z1244,Z4696,Z1244,Z1244⟩,⟨Z2051,(R Z5490 u22 22),Z2051,Z2051⟩,⟨(R u121 Z2932 121),Z6740,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z639 u5 5) u141 141),(R Z4256 u22 22),(R (R Z639 u5 5) u141 141),(R (R Z639 u5 5) u141 141)⟩,⟨(R u27 Z1401 27),(R (R Z4809 u8 8) u22 22),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 (R Z2271 u100 100) 108),Z5849,(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,⟨(R u121 Z3143 121),Z7048,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z830,Z4406,Z830,Z830⟩,⟨Z1548,Z5072,Z1548,Z1548⟩,⟨Z2443,Z6159,Z2443,Z2443⟩,⟨Z3510,Z7239,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z161,(R (R Z3990 u8 8) u22 22),Z7644,Z161⟩,⟨(R (R Z1146 u70 70) u85 85),Z4598,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5333,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u182 182),Z6534,(R (R (R Z2779 u22 22) u38 38) u182 182),(R (R (R Z2779 u22 22) u38 38) u182 182)⟩⟩,⟨⟨(R Z482 u138 138),Z4144,(R Z482 u138 138),(R Z482 u138 138)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4728,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u121 Z2106 121),(R Z5547 u100 100),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2948 57),Z6769,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z677,Z4288,Z677,Z677⟩,⟨(R u21 Z1449 21),(R Z4857 u8 8),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u101 Z2313 101),Z5962,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3202,Z7090,Z3202,Z3202⟩⟩,⟨⟨(R (R Z909 u22 22) u146 146),Z4442,(R (R Z909 u22 22) u146 146),(R (R Z909 u22 22) u146 146)⟩,⟨(R u91 Z1585 91),Z5108,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2529 121),Z6221,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3589,(R Z7271 u128 128),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3620,Z7312,(R u1 Z9 1)⟩,⟨Z924,Z4454,Z924,Z924⟩,⟨(R u91 Z1596 91),Z5129,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2548,Z6246,Z2548,Z2548⟩⟩,⟨⟨(R (R Z167 u8 8) u132 132),(R Z3996 u8 8),Z7655,(R (R Z167 u8 8) u132 132)⟩,⟨(R u55 Z1155 55),Z4608,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R u101 Z1891 101),Z5399,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2788,Z6550,Z2788,Z2788⟩⟩,⟨⟨Z499,(R Z4152 u100 100),Z499,Z499⟩,⟨Z1324,(R Z4737 u8 8),Z1324,Z1324⟩,⟨(R (R Z2138 u44 44) u46 46),Z5591,(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,⟨(R u57 Z2953 57),(R Z6778 u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u6 Z688 6),Z4302,(R u6 Z688 6),(R u6 Z688 6)⟩,⟨(R u21 Z1467 21),(R (R Z4864 u8 8) u100 100),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u110 Z2358 110),Z5974,(R u110 Z2358 110),(R u110 Z2358 110)⟩,⟨(R u55 Z3219 55),Z7109,(R u55 Z3219 55),(R u55 Z3219 55)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3762,Z7357,(R u65 Z30 65)⟩,⟨(R u91 Z971 91),Z4502,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1654 u128 128),Z5175,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u116 Z2578 116),Z6364,(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u135 135),(R Z4030 u8 8),Z7702,(R (R (R Z322 u5 5) u8 8) u135 135)⟩,⟨(R Z1199 u119 119),Z4642,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u110 (R u101 Z1936 101) 110),(R Z5443 u22 22),(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,⟨(R (R u55 (R Z2827 u53 53) 55) u183 183),Z6591,(R (R u55 (R Z2827 u53 53) 55) u183 183),(R (R u55 (R Z2827 u53 53) 55) u183 183)⟩⟩,⟨⟨(R u91 Z541 91),Z4186,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1356,(R Z4765 u8 8),Z1356,Z1356⟩,⟨(R u110 Z2160 110),Z5721,(R u110 Z2160 110),(R u110 Z2160 110)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6830,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z764,(R Z4336 u22 22),Z764,Z764⟩,⟨Z1512,Z4907,Z1512,Z1512⟩,⟨Z2385,Z6010,Z2385,Z2385⟩,⟨Z3273,Z7137,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3840,Z7512,(R u65 Z64 65)⟩,⟨(R Z1014 u52 52),Z4536,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R Z1735 u38 38) u162 162),(R Z5219 u22 22),(R (R Z1735 u38 38) u162 162),(R (R Z1735 u38 38) u162 162)⟩,⟨(R u116 Z2630 116),Z6459,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨Z398,Z4070,(R Z7762 u128 128),Z398⟩,⟨Z1233,Z4674,Z1233,Z1233⟩,⟨(R u101 Z1988 101),(R (R Z5469 u22 22) u100 100),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u116 Z2897 116),(R Z6686 u128 128),(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u108 Z595 108),Z4228,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1390 91),(R Z4785 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2250 108),(R Z5767 u100 100),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z3106 57),(R Z6862 u128 128),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u16 Z787 16),Z4372,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1537,Z5005,Z1537,Z1537⟩,⟨Z2420,Z6134,Z2420,Z2420⟩,⟨Z3337,Z7205,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3880,(R Z7545 u128 128),(R u65 Z116 65)⟩,⟨(R (R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53) u149 149),(R Z4576 u100 100),(R (R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53) u149 149),(R (R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53) u149 149)⟩,⟨(R Z1812 u100 100),Z5312,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u116 (R Z2698 u100 100) 116),Z6502,(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩⟩,⟨⟨(R u65 Z450 65),Z4118,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1249,Z4706,Z1249,Z1249⟩,⟨(R Z2060 u100 100),(R Z5501 u22 22),(R Z2060 u100 100),(R Z2060 u100 100)⟩,⟨(R u121 Z2937 121),Z6750,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z657,Z4266,Z657,Z657⟩,⟨(R u91 Z1422 91),(R (R Z4816 u8 8) u100 100),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2276,Z5867,Z2276,Z2276⟩,⟨Z3160,Z7058,Z3160,Z3160⟩⟩,⟨⟨(R u65 Z866 65),Z4416,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1554 27),(R Z5090 u22 22),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u110 (R u108 Z2462 108) 110),Z6172,(R u110 (R u108 Z2462 108) 110),(R u110 (R u108 Z2462 108) 110)⟩,⟨Z3564,Z7248,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u129 129),Z3708,Z7334,(R (R (R u1 Z18 1) u5 5) u129 129)⟩,⟨Z931,Z4462,Z931,Z931⟩,⟨(R u16 Z1614 16),Z5142,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2560,Z6262,Z2560,Z2560⟩⟩,⟨⟨Z179,(R Z4006 u8 8),Z7664,Z179⟩,⟨(R u55 (R u21 Z1161 21) 55),Z4616,(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨(R u101 Z1895 101),(R Z5420 u22 22),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2795,(R Z6566 u128 128),Z2795,Z2795⟩⟩,⟨⟨Z507,Z4160,Z507,Z507⟩,⟨Z1331,(R Z4748 u8 8),Z1331,Z1331⟩,⟨(R Z2142 u46 46),Z5607,(R Z2142 u46 46),(R Z2142 u46 46)⟩,⟨(R u121 Z2973 121),Z6798,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u110 Z716 110),Z4310,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R Z1494 u85 85),(R Z4876 u8 8),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u110 Z2369 110),Z5984,(R u110 Z2369 110),(R u110 Z2369 110)⟩,⟨(R (R Z3258 u119 119) u128 128),(R Z7117 u128 128),(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3780,Z7367,(R u65 Z34 65)⟩,⟨(R u91 Z980 91),Z4512,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5188,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u116 Z2582 116),Z6371,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨Z331,(R Z4038 u8 8),(R Z7711 u128 128),Z331⟩,⟨Z1208,Z4650,Z1208,Z1208⟩,⟨(R u37 Z1959 37),(R Z5450 u22 22),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R (R u55 (R Z2832 u53 53) 55) u183 183),Z6610,(R (R u55 (R Z2832 u53 53) 55) u183 183),(R (R u55 (R Z2832 u53 53) 55) u183 183)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4194 u22 22),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1377 27),(R Z4770 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2188,Z5735,Z2188,Z2188⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6838 u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z770,(R Z4346 u22 22),Z770,Z770⟩,⟨(R (R Z1524 u22 22) u158 158),(R Z4911 u100 100),(R (R Z1524 u22 22) u158 158),(R (R Z1524 u22 22) u158 158)⟩,⟨Z2392,(R Z6026 u128 128),Z2392,Z2392⟩,⟨Z3277,Z7147,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,(R Z7521 u128 128),(R u65 Z71 65)⟩,⟨(R u116 Z1022 116),Z4544,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z1761 u100 100),Z5231,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2677 116),Z6464,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),(R Z4082 u100 100),(R Z7775 u128 128),(R (R Z403 u70 70) u80 80)⟩,⟨Z1237,Z4682,Z1237,Z1237⟩,⟨Z2011,(R Z5473 u22 22),Z2011,Z2011⟩,⟨(R (R Z2909 u119 119) u128 128),Z6731,(R (R Z2909 u119 119) u128 128),(R (R Z2909 u119 119) u128 128)⟩⟩,⟨⟨(R u108 Z607 108),Z4242,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1394,(R (R Z4801 u8 8) u22 22),Z1394,Z1394⟩,⟨(R u108 Z2256 108),(R Z5785 u100 100),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z3118 57),Z7037,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u16 Z796 16),(R Z4384 u100 100),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1541,Z5040,Z1541,Z1541⟩,⟨Z2429,Z6139,Z2429,Z2429⟩,⟨Z3408,Z7227,Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3978 u8 8),Z7633,(R u65 Z126 65)⟩,⟨Z1134,(R Z4584 u100 100),Z1134,Z1134⟩,⟨Z1817,(R Z5319 u22 22),Z1817,Z1817⟩,⟨(R (R Z2748 u85 85) u119 119),Z6516,(R (R Z2748 u85 85) u119 119),(R (R Z2748 u85 85) u119 119)⟩⟩,⟨⟨Z469,Z4126,Z469,Z469⟩,⟨Z1253,Z4714,Z1253,Z1253⟩,⟨(R u57 Z2067 57),(R Z5506 u22 22),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2941 121),Z6756,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z669,(R Z4274 u100 100),Z669,Z669⟩,⟨(R u91 Z1426 91),(R Z4831 u8 8),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2294 37),Z5872,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3176,Z7065,Z3176,Z3176⟩⟩,⟨⟨Z887,Z4426,Z887,Z887⟩,⟨(R u27 Z1564 27),(R Z5094 u22 22),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2488,Z6194,Z2488,Z2488⟩,⟨Z3570,(R Z7256 u128 128),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3715,(R Z7342 u128 128),(R u65 Z22 65)⟩,⟨Z935,Z4472,Z935,Z935⟩,⟨(R u16 Z1622 16),Z5147,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R Z2564 u52 52),Z6276,(R Z2564 u52 52),(R Z2564 u52 52)⟩⟩,⟨⟨(R Z189 u100 100),(R Z4014 u8 8),(R Z7686 u128 128),(R Z189 u100 100)⟩,⟨(R u55 Z1167 55),Z4624,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u101 Z1899 101),(R Z5429 u22 22),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2802,Z6571,Z2802,Z2802⟩⟩,⟨⟨Z511,Z4170,Z511,Z511⟩,⟨Z1347,(R Z4754 u8 8),Z1347,Z1347⟩,⟨(R u108 Z2147 108),Z5651,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2977 121),Z6818,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u16 Z726 16),(R Z4318 u22 22),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R Z1499 u85 85),(R Z4887 u8 8),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u110 Z2375 110),Z5993,(R u110 Z2375 110),(R u110 Z2375 110)⟩,⟨Z3265,Z7123,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3786,(R Z7376 u128 128),(R u1 Z39 1)⟩,⟨Z992,Z4520,Z992,Z992⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5209 u22 22),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2586,(R Z6398 u128 128),Z2586,Z2586⟩⟩,⟨⟨Z347,(R Z4046 u8 8),Z7733,Z347⟩,⟨(R (R Z1223 u22 22) u152 152),Z4658,(R (R Z1223 u22 22) u152 152),(R (R Z1223 u22 22) u152 152)⟩,⟨(R u37 Z1969 37),(R Z5457 u22 22),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u55 Z2863 55),Z6619,(R u55 Z2863 55),(R u55 Z2863 55)⟩⟩,⟨⟨(R u16 Z566 16),Z4202,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u91 Z1381 91),(R (R Z4774 u8 8) u100 100),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2195 u44 44),Z5746,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z3052,Z6845,Z3052,Z3052⟩⟩,⟨⟨(R Z774 u80 80),(R Z4356 u22 22),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1528,Z4930,Z1528,Z1528⟩,⟨Z2401,Z6106,Z2401,Z2401⟩,⟨Z3281,(R Z7166 u128 128),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3864,Z7528,(R u1 Z90 1)⟩,⟨(R u116 Z1028 116),Z4552,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1771,Z5261,Z1771,Z1771⟩,⟨(R u116 Z2684 116),(R Z6490 u128 128),(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R u1 Z408 1),Z4096,Z7809,(R u1 Z408 1)⟩,⟨Z1241,Z4690,Z1241,Z1241⟩,⟨(R (R (R Z2035 u8 8) u38 38) u168 168),(R Z5481 u22 22),(R (R (R Z2035 u8 8) u38 38) u168 168),(R (R (R Z2035 u8 8) u38 38) u168 168)⟩,⟨(R u57 Z2929 57),Z6737,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z621,Z4250,Z621,Z621⟩,⟨(R u27 Z1398 27),(R (R Z4805 u8 8) u22 22),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2265 108),Z5833,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3137 121),Z7043,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R (R u16 (R Z801 u8 8) 16) u144 144),Z4396,(R (R u16 (R Z801 u8 8) 16) u144 144),(R (R u16 (R Z801 u8 8) 16) u144 144)⟩,⟨Z1545,Z5062,Z1545,Z1545⟩,⟨Z2433,Z6152,Z2433,Z2433⟩,⟨Z3437,Z7235,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z141,(R Z3984 u8 8),Z7640,Z141⟩,⟨(R Z1143 u85 85),Z4592,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1831,(R Z5325 u22 22),Z1831,Z1831⟩,⟨(R (R (R (R Z2776 u22 22) u38 38) u53 53) u182 182),(R Z6530 u128 128),(R (R (R (R Z2776 u22 22) u38 38) u53 53) u182 182),(R (R (R (R Z2776 u22 22) u38 38) u53 53) u182 182)⟩⟩,⟨⟨Z478,Z4136,Z478,Z478⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4722,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u57 Z2080 57),(R Z5532 u100 100),(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u121 Z2945 121),Z6765,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u16 (R u6 Z673 6) 16),Z4282,(R u16 (R u6 Z673 6) 16),(R u16 (R u6 Z673 6) 16)⟩,⟨(R u91 Z1430 91),(R Z4852 u8 8),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u110 (R u101 Z2307 101) 110),Z5958,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,⟨Z3193,Z7085,Z3193,Z3193⟩⟩,⟨⟨(R (R Z905 u22 22) u146 146),Z4434,(R (R Z905 u22 22) u146 146),(R (R Z905 u22 22) u146 146)⟩,⟨(R u27 Z1572 27),(R Z5100 u22 22),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2516 121),Z6202,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3577,(R Z7264 u128 128),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3721,Z7348,(R u65 Z26 65)⟩,⟨(R u27 Z954 27),Z4488,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1628,Z5163,Z1628,Z1628⟩,⟨(R u116 Z2570 116),(R Z6292 u128 128),(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R Z193 u100 100),(R Z4022 u8 8),Z7694,(R Z193 u100 100)⟩,⟨(R Z1195 u85 85),Z4634,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1904 101),(R Z5436 u22 22),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u55 Z2811 55),Z6583,(R u55 Z2811 55),(R u55 Z2811 55)⟩⟩,⟨⟨(R u27 Z524 27),Z4178,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1352,(R Z4759 u8 8),Z1352,Z1352⟩,⟨(R u110 (R u108 Z2156 108) 110),Z5691,(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,⟨(R u121 Z2981 121),Z6824,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u16 Z733 16),(R Z4328 u22 22),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1504,(R Z4902 u8 8),Z1504,Z1504⟩,⟨(R u110 Z2379 110),Z5997,(R u110 Z2379 110),(R u110 Z2379 110)⟩,⟨Z3269,Z7129,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3833,Z7502,(R u1 Z43 1)⟩,⟨Z1010,Z4528,Z1010,Z1010⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5214 u22 22),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u55 Z2613 55),Z6455,(R u55 Z2613 55),(R u55 Z2613 55)⟩⟩,⟨⟨Z352,Z4060,Z7743,Z352⟩,⟨Z1229,Z4666,Z1229,Z1229⟩,⟨(R u37 Z1973 37),(R Z5463 u22 22),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2873,(R Z6627 u128 128),Z2873,Z2873⟩⟩,⟨⟨Z579,Z4218,Z579,Z579⟩,⟨(R u91 Z1385 91),(R Z4780 u8 8),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2203 108),Z5750,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R (R Z3077 u44 44) u52 52),Z6853,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u16 Z780 16),(R Z4364 u22 22),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1532,(R Z4964 u22 22),Z1532,Z1532⟩,⟨Z2409,Z6122,Z2409,Z2409⟩,⟨(R Z3288 u192 192),Z7179,(R Z3288 u192 192),(R Z3288 u192 192)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3876,Z7536,(R u1 Z100 1)⟩,⟨(R u116 Z1033 116),(R Z4564 u100 100),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R Z1787 u163 163),Z5294,(R Z1787 u163 163),(R Z1787 u163 163)⟩,⟨(R u116 (R Z2694 u100 100) 116),Z6494,(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩⟩,⟨⟨Z429,Z4110,Z429,Z429⟩,⟨Z1245,Z4698,Z1245,Z1245⟩,⟨Z2053,(R Z5491 u22 22),Z2053,Z2053⟩,⟨(R u121 Z2933 121),Z6743,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z640 u5 5) u141 141),Z4258,(R (R Z640 u5 5) u141 141),(R (R Z640 u5 5) u141 141)⟩,⟨(R u27 Z1402 27),(R (R Z4810 u8 8) u22 22),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2272 108),Z5850,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z3144 121),Z7050,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4408,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1549,(R Z5073 u22 22),Z1549,Z1549⟩,⟨(R u16 Z2444 16),(R Z6165 u128 128),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3512,Z7240,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u132 132),(R (R Z3991 u8 8) u22 22),Z7647,(R (R Z162 u8 8) u132 132)⟩,⟨(R Z1147 u70 70),Z4600,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u37 Z1879 37),Z5339,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2781,Z6536,Z2781,Z2781⟩⟩,⟨⟨(R Z484 u138 138),Z4146,(R Z484 u138 138),(R Z484 u138 138)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4730,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2112,(R Z5549 u100 100),Z2112,Z2112⟩,⟨(R u57 Z2949 57),Z6770,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u6 Z679 6),Z4292,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R u21 Z1455 21),(R Z4858 u8 8),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u101 Z2316 101),Z5965,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u110 Z3203 110),Z7092,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨Z911,Z4444,Z911,Z911⟩,⟨(R u91 Z1586 91),Z5116,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2532 121),Z6222,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3591,Z7284,Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41385 ok41385)
