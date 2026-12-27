import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s37359 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195245) (lf 57349) (lf 57349)) (node (lf 15503515811) (lf 1080973872201596956) (lf 15503515811) (lf 15503515811)) (node (lf 876623) (lf 990890335050367008) (lf 876623) (lf 876623)) (node (lf 2056437) (lf 8707601881097975398432) (lf 2056437) (lf 2056437))) (node (node (lf 17985404941) (lf 105564391079976) (lf 17985404941) (lf 17985404941)) (node (lf 62126769446959) (lf 8486466136592473571368) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698569883) (lf 1112519963803762768) (lf 14698569883) (lf 14698569883)) (node (lf 70926889361469) (lf 8117504237917893689392) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 102815008792731) (lf 126458870415456) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526425) (lf 1035937877941076026) (lf 12953526425) (lf 12953526425)) (node (lf 64328745918501) (lf 8707655911099364409352) (lf 64328745918501) (lf 64328745918501)) (lf 141304358969585)) (node (node (lf 53330676293661) (lf 963880281621315608) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819325103) (lf 936847137911209992) (lf 12819325103) (lf 12819325103)) (node (lf 1135039063399415980) (lf 7674737324360576057356) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3326245))) (node (node (node (lf 89070240841860) (lf 3449251) (lf 89070240841860) (lf 89070240841860)) (node (lf 97318121824393) (lf 9150666010240467468316) (lf 97318121824393) (lf 97318121824393)) (node (lf 132506252353737) (lf 990890335318802468) (lf 132506252353737) (lf 132506252353737)) (node (lf 8389599349) (lf 8781541979780278698016) (lf 8389599349) (lf 8389599349))) (node (node (lf 679955) (lf 14228488276) (lf 679955) (lf 679955)) (node (lf 864788446912544936) (lf 9298275998224501112872) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 123709890977949) (lf 17181335680) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224719037) (lf 120958896275516) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 51129505521691) (lf 139654889193596) (lf 51129505521691) (lf 51129505521691)) (node (lf 1126004372998078618) (lf 9298276011418640646208) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1108012517094375590) (lf 120955406614536) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 9482770506746634698944)) (node (node (lf 123708011454621) (lf 9371909843336049639448) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691421873) (lf 806241099718197260) (lf 106115691421873) (lf 106115691421873)) (node (lf 132507192058031) (lf 8781713105571002810380) (lf 132507192058031) (lf 132507192058031)) (lf 3359031))) (node (node (node (lf 2617319431) (lf 95667712540696) (lf 2617319431) (lf 2617319431)) (node (lf 163834346553378) (lf 1026915284315570216) (lf 163834346553378) (lf 163834346553378)) (node (lf 7852499029) (lf 1071955129416925232) (lf 7852499029) (lf 7852499029)) (node (lf 974951) (lf 7305703376888051138596) (lf 974951) (lf 974951))) (node (node (lf 10671562903) (lf 131953475846196) (lf 10671562903) (lf 10671562903)) (node (lf 103916265447589) (lf 1144019870012129344) (lf 103916265447589) (lf 103916265447589)) (node (lf 8657838173) (lf 8781280757807751200776) (lf 8657838173) (lf 8657838173)) (node (lf 14093889002893577470014) (lf 130855172161606) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 51131384569869) (lf 6862945483724127797272) (lf 51131384569869) (lf 51131384569869)) (node (lf 103916399665325) (lf 8412724220483030745172) (lf 103916399665325) (lf 103916399665325)) (node (lf 1621361844068073512) (lf 84671790792716) (lf 1621361844068073512) (lf 1621361844068073512)) (lf 3293449)) (node (node (lf 55528894308389) (lf 900812294920142876) (lf 55528894308389) (lf 55528894308389)) (node (lf 7121298999747529801888) (lf 1062947927746248716) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7584211025) (lf 8117360110635189665818) (lf 7584211025) (lf 7584211025)) (lf 3162439))) (node (node (node (lf 9740061028098481635332) (lf 102265050841116) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8707709976289488437388) (lf 8412580081105698816040) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8120885273) (lf 1062958371697426502) (lf 8120885273) (lf 8120885273)) (node (lf 8389615675) (lf 8781587017975575740452) (lf 8389615675) (lf 8389615675))) (node (node (lf 88520954929289) (lf 136352327729216) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564839) (lf 1117019162968784998) (lf 1564839) (lf 1564839)) (node (lf 1153045214430625952) (lf 7674566185375712411656) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 70927023743073) (lf 8781713149551467921500) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 1302559) (lf 1116987275789402136) (lf 1302559) (lf 1302559)) (node (lf 9298023808194401632412) (lf 9150666049822886068324) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1639371844329750628) (lf 7674584201973245181964) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3244315)) (node (node (lf 125905424130181) (lf 6862999529118679597084) (lf 125905424130181) (lf 125905424130181)) (node (lf 56630687948871) (lf 1112503467505221658) (lf 56630687948871) (lf 56630687948871)) (node (lf 132507192107185) (lf 9445669799132769419290) (lf 132507192107185) (lf 132507192107185)) (lf 3342673)))) (node (node (node (node (lf 286727) (lf 3342701) (lf 286727) (lf 286727)) (node (lf 8486285992611741450374) (lf 8412724189696705167388) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1486246157188972610) (lf 10738393120) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 2056439) (lf 7674638256163890004000) (lf 2056439) (lf 2056439))) (node (node (lf 11543879812) (lf 123156577386536) (lf 11543879812) (lf 11543879812)) (node (lf 1369155863667154990) (lf 8855446054063609479208) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 68725718605853) (lf 14765416540) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658419772) (lf 120958090969136) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 102815008776339) (lf 139653010145376) (lf 102815008776339) (lf 102815008776339)) (node (lf 16711622809) (lf 1035937878343729216) (lf 16711622809) (lf 16711622809)) (node (lf 16443613413) (lf 103363220307976) (lf 16443613413) (lf 16443613413)) (lf 141304224751857)) (node (node (lf 87046201075363972919820312) (lf 1080973871933161496) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 17114325167) (lf 16577003528) (lf 17114325167) (lf 17114325167)) (node (lf 69826572574823) (lf 8781541968785162420236) (lf 69826572574823) (lf 69826572574823)) (lf 3260715))) (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (node (lf 101716705222793) (lf 9372062967922403770396) (lf 101716705222793) (lf 101716705222793)) (node (lf 16107962577) (lf 1153019921904435236) (lf 16107962577) (lf 16107962577)) (node (lf 16980582645) (lf 8707800039481580060704) (lf 16980582645) (lf 16980582645))) (node (node (lf 945853788618670227) (lf 15436447846) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1080969475564880040) (lf 864790096044884020) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 139103322218709) (lf 1153051258992459884) (lf 139103322218709) (lf 139103322218709)) (node (lf 139104664527069) (lf 140750105870396) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 33537051025421) (lf 7084252369413516525592) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311931) (lf 1117010368754810966) (lf 68723839311931) (lf 68723839311931)) (node (lf 8121016421) (lf 129751499767816) (lf 8121016421) (lf 8121016421)) (lf 3195139)) (node (node (lf 8265006124671624773784) (lf 8855464059666025971736) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197744817) (lf 891811141905858572) (lf 141300197744817) (lf 141300197744817)) (node (lf 140203773452463) (lf 8117288053041151606810) (lf 140203773452463) (lf 140203773452463)) (lf 3359035))) (node (node (node (lf 11208302727) (lf 13423018008) (lf 11208302727) (lf 11208302727)) (node (lf 103915728511117) (lf 1135001675372658728) (lf 103915728511117) (lf 103915728511117)) (node (lf 134155184283858) (lf 12617932860) (lf 134155184283858) (lf 134155184283858)) (node (lf 2023655) (lf 8707655926492527198244) (lf 2023655) (lf 2023655))) (node (node (lf 14429642899) (lf 123157785346106) (lf 14429642899) (lf 14429642899)) (node (lf 1098981675520925874) (lf 963886880033259604) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 70925010313249) (lf 6936669400828223897608) (lf 70925010313249) (lf 70925010313249)) (node (lf 9445881521099734106302) (lf 8707854109065387671632) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 103914386186381) (lf 8264898033328603856920) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557138605) (lf 8855464099248444571744) (lf 106115557138605) (lf 106115557138605)) (node (lf 893035) (lf 6051252709085342334988) (lf 893035) (lf 893035)) (lf 3244301)) (node (node (lf 10773348927598900822020) (lf 9150341751067296202780) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 9445602264933327044768) (lf 1112519959240359948) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8657969261) (lf 7305757414586021543962) (lf 8657969261) (lf 8657969261)) (lf 3342663))) (node (node (node (lf 92919001325701) (lf 123155772080156) (lf 92919001325701) (lf 92919001325701)) (node (lf 7449485359) (lf 9371810772940340330536) (lf 7449485359) (lf 7449485359)) (node (lf 8120967193) (lf 1071965570952183878) (lf 8120967193) (lf 8120967193)) (node (lf 16980599019) (lf 8781641061171104284708) (lf 16980599019) (lf 16980599019))) (node (node (lf 101165808427158) (lf 15436677222) (lf 101165808427158) (lf 101165808427158)) (node (lf 2023591) (lf 1144050656337707128) (lf 2023591) (lf 2023591)) (node (lf 15772459235) (lf 8781370829800298774536) (lf 15772459235) (lf 15772459235)) (lf 70926889590881)) (node (node (lf 88521357615255) (lf 6862999526919656341528) (lf 88521357615255) (lf 88521357615255)) (node (lf 4362592303) (lf 9298276037806919712880) (lf 4362592303) (lf 4362592303)) (node (lf 132507057873125) (lf 8781388846397831544844) (lf 132507057873125) (lf 132507057873125)) (lf 3440927)) (node (node (lf 6641602578041397330052) (lf 9150395794262824747036) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023044231) (lf 16577151002) (lf 127008023044231) (lf 127008023044231)) (node (lf 141303419347153) (lf 9445723842328297963546) (lf 141303419347153) (lf 141303419347153)) (lf 3178845)))) (node (node (node (node (lf 548899) (lf 3285391) (lf 548899) (lf 548899)) (node (lf 3288670245) (lf 9298167905236374257692) (lf 3288670245) (lf 3288670245)) (node (lf 7449747535) (lf 1071955128343183392) (lf 7449747535) (lf 7449747535)) (node (lf 2056419) (lf 8781442900588476366880) (lf 2056419) (lf 2056419))) (node (node (lf 11678236806) (lf 136350717116456) (lf 11678236806) (lf 11678236806)) (node (lf 132503030849709) (lf 8855464068462118993960) (lf 132503030849709) (lf 132503030849709)) (node (lf 68725718556701) (lf 1112518865097424988) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224768237) (lf 130853695766576) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 981871590655615122) (lf 138553766936676) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8254890043) (lf 8855446067257749012544) (lf 8254890043) (lf 8254890043)) (node (lf 1099008066820260004) (lf 8707754990291166740488) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 141304224555201)) (node (node (lf 88521357631641) (lf 8412670144302153367576) (lf 88521357631641) (lf 88521357631641)) (node (lf 35738356162593) (lf 1071931485487259656) (lf 35738356162593) (lf 35738356162593)) (node (lf 110621361578709332567834702) (lf 8707800028486463782924) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3178801))) (node (node (node (lf 9463472261) (lf 3441023) (lf 9463472261) (lf 9463472261)) (node (lf 828755251310133384) (lf 9150539910550412492830) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14295916691) (lf 1112497971423395888) (lf 14295916691) (lf 14295916691)) (node (lf 16980549861) (lf 8707854082677108604960) (lf 16980549861) (lf 16980549861))) (node (node (lf 5704687645) (lf 17047060606) (lf 5704687645) (lf 5704687645)) (node (lf 1482931) (lf 864793394579767354) (lf 1482931) (lf 1482931)) (node (lf 1135030266232520916) (lf 6051162634893771505672) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9445872513900345131228) (lf 114362497499206) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 4093911069) (lf 8412417942723020161048) (lf 4093911069) (lf 4093911069)) (node (lf 35738221977629) (lf 1117018065336205412) (lf 35738221977629) (lf 35738221977629)) (node (lf 8121016361) (lf 9445795890026731372552) (lf 8121016361) (lf 8121016361)) (lf 3318163)) (node (node (lf 1335331) (lf 9150666008041444212760) (lf 1335331) (lf 1335331)) (node (lf 141300197728441) (lf 936825696293617676) (lf 141300197728441) (lf 141300197728441)) (node (lf 1144046262788341934) (lf 7674584209669826576410) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3195197))) (node (node (node (lf 1630343) (lf 126454038577176) (lf 1630343) (lf 1630343)) (node (lf 130304812884133) (lf 9150368779262130241576) (lf 130304812884133) (lf 130304812884133)) (node (lf 135254360342678) (lf 936857586157355078) (lf 135254360342678) (lf 135254360342678)) (node (lf 141303956283577) (lf 103365099356196) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1253401) (lf 138550948364346) (lf 1253401) (lf 1253401)) (node (lf 1515699) (lf 1035951071141085280) (lf 1515699) (lf 1515699)) (node (lf 70925010214945) (lf 84671522357256) (lf 70925010214945) (lf 70925010214945)) (node (lf 2105473) (lf 130855843250256) (lf 2105473) (lf 2105473))) (node (node (lf 121506840682637) (lf 9150341748868272947224) (lf 121506840682637) (lf 121506840682637)) (node (lf 139101174472877) (lf 9150666047623862812768) (lf 139101174472877) (lf 139101174472877)) (node (lf 15906726115) (lf 7674566187574735667212) (lf 15906726115) (lf 15906726115)) (lf 3178773)) (node (node (lf 125905424130211) (lf 109962706780188) (lf 125905424130211) (lf 125905424130211)) (node (lf 14295834757) (lf 806234503587856410) (lf 14295834757) (lf 14295834757)) (node (lf 70926084186161) (lf 7674737332057157451802) (lf 70926084186161) (lf 70926084186161)) (lf 3260747))) (node (node (node (lf 900803497552822404) (lf 138548935098396) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12819243183) (lf 1117002670025932840) (lf 12819243183) (lf 12819243183)) (node (lf 1794139) (lf 1112510068198965328) (lf 1794139) (lf 1794139)) (node (lf 17114816731) (lf 9445795905419894161444) (lf 17114816731) (lf 17114816731))) (node (node (lf 1269787) (lf 131955623329876) (lf 1269787) (lf 1269787)) (node (lf 4362543145) (lf 8264979113515059462196) (lf 4362543145) (lf 4362543145)) (node (lf 15772442787) (lf 7674584199774221926408) (lf 15772442787) (lf 15772442787)) (lf 70926889394241)) (node (node (lf 12819112095) (lf 8412526029114077249560) (lf 12819112095) (lf 12819112095)) (node (lf 4228341791) (lf 1112466082901360648) (lf 4228341791) (lf 4228341791)) (node (lf 130307900350637) (lf 8117360102938608271372) (lf 130307900350637) (lf 130307900350637)) (lf 3277089)) (node (node (lf 8412526040113556504708) (lf 9297996768450533867548) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 126458200121478) (lf 1112485875721568288) (lf 126458200121478) (lf 126458200121478)) (node (lf 1153054011731837136) (lf 8781713113267584204826) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3293533)))) (node (node (node (node (lf 1335429) (lf 3391859) (lf 1335429) (lf 1335429)) (node (lf 3288670217) (lf 9150611967044938924060) (lf 3288670217) (lf 3288670217)) (node (lf 184724396580942) (lf 846775147242684452) (lf 184724396580942) (lf 184724396580942)) (node (lf 1859763) (lf 7674737335355692335136) (lf 1859763) (lf 1859763))) (node (node (lf 11678236806) (lf 12081004596) (lf 11678236806) (lf 11678236806)) (node (lf 106114751766697) (lf 9150620980841263448104) (lf 106114751766697) (lf 106114751766697)) (node (lf 12839492372788973043740) (lf 15839158380) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139105067180221) (lf 8117459208518689669180) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1286173) (lf 138554572243056) (lf 1286173) (lf 1286173)) (node (lf 855787295844221082) (lf 9150620994035402981440) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 131407143526599) (lf 114358336749576) (lf 131407143526599) (lf 131407143526599)) (lf 141303419248833)) (node (node (lf 123705863954585) (lf 9371900836136794882072) (lf 123705863954585) (lf 123705863954585)) (node (lf 35737953509409) (lf 806229005090111500) (lf 35737953509409) (lf 35737953509409)) (node (lf 132507192090855) (lf 9445723834631716569100) (lf 132507192090855) (lf 132507192090855)) (lf 3326257))) (node (node (node (lf 1155205) (lf 1080962874132160564) (lf 1155205) (lf 1155205)) (node (lf 7181131823) (lf 864785697729937448) (lf 7181131823) (lf 7181131823)) (node (lf 981902380739747986) (lf 12013928496) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16443547829) (lf 140748226822176) (lf 16443547829) (lf 16443547829))) (node (node (lf 10182981059645284696068) (lf 105565196386356) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 1482805) (lf 1008911881190768704) (lf 1482805) (lf 1482805)) (node (lf 1135028616763703452) (lf 7674476113383164837896) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9335178535360133824700) (lf 120959567364166) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 51131384602653) (lf 9297861658262689251352) (lf 51131384602653) (lf 51131384602653)) (node (lf 11658900736126696718364) (lf 1117024662405972080) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 8121098281) (lf 6936669403027247153164) (lf 8121098281) (lf 8121098281)) (lf 3178761)) (node (node (lf 15235063971) (lf 774711505353768988) (lf 15235063971) (lf 15235063971)) (node (lf 106115288670369) (lf 9395658764) (lf 106115288670369) (lf 106115288670369)) (node (lf 70926084202605) (lf 9445471640749164757018) (lf 70926084202605) (lf 70926084202605)) (lf 3375425))) (node (node (node (lf 22541666164743) (lf 139648178307096) (lf 22541666164743) (lf 22541666164743)) (node (lf 1062952877965025444) (lf 7084387486198430908456) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 8120885333) (lf 13289021510) (lf 8120885333) (lf 8120885333)) (node (lf 136905708437688) (lf 8707755005684329529380) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 3825475609) (lf 123158187999296) (lf 3825475609) (lf 3825475609)) (node (lf 2023609) (lf 1035953270164340836) (lf 2023609) (lf 2023609)) (node (lf 141302345375905) (lf 6051252706886319079432) (lf 141302345375905) (lf 141302345375905)) (node (lf 70927023841345) (lf 9445804936808404729936) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 990879889489084556) (lf 963864888458526744) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 139100905906333) (lf 9372063005305799114848) (lf 139100905906333) (lf 139100905906333)) (node (lf 1126030764565946594) (lf 8781370831999322030092) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3293461)) (node (node (lf 99517413531813) (lf 1116987276057837596) (lf 99517413531813) (lf 99517413531813)) (node (lf 15302459524) (lf 1112492472388780058) (lf 15302459524) (lf 15302459524)) (node (lf 7583965233) (lf 8117504225823265783834) (lf 7583965233) (lf 7583965233)) (lf 3211601))) (node (node (node (lf 900812294652502148) (lf 138549069316126) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1071961176731410598) (lf 8486457129393218813992) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 12765696388745191374874) (lf 16577593424) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2072701) (lf 8117459201921619902512) (lf 2072701) (lf 2072701))) (node (node (lf 10404369013426501156891) (lf 126458199326806) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12416622761) (lf 8855446060660679245876) (lf 12416622761) (lf 12416622761)) (node (lf 6778806309) (lf 8781388844198808289288) (lf 6778806309) (lf 6778806309)) (lf 70926084087873)) (node (node (lf 1318945) (lf 7084387477402337886232) (lf 1318945) (lf 1318945)) (node (lf 12953575611) (lf 806241099449761800) (lf 12953575611) (lf 12953575611)) (node (lf 139104396091565) (lf 7305757406889440149516) (lf 139104396091565) (lf 139104396091565)) (lf 3195173)) (node (node (lf 11745435815) (lf 8486367050803601473564) (lf 11745435815) (lf 11745435815)) (node (lf 14027399305) (lf 891811143248035872) (lf 14027399305) (lf 14027399305)) (node (lf 1153054011597390000) (lf 7305649331493499338784) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3539303))))) (node (node (node (node (node (lf 155653) (lf 3244397) (lf 155653) (lf 155653)) (node (lf 11745419399) (lf 1117002669220626460) (lf 11745419399) (lf 11745419399)) (node (lf 745539) (lf 1112510064977739808) (lf 745539) (lf 745539)) (node (lf 2007267) (lf 8781388857392947822624) (lf 2007267) (lf 2007267))) (node (node (lf 147336437276676) (lf 13423149096) (lf 147336437276676) (lf 147336437276676)) (node (lf 62126769446953) (lf 8855401018067335692328) (lf 62126769446953) (lf 62126769446953)) (node (lf 16846119067) (lf 1153035865829670992) (lf 16846119067) (lf 16846119067)) (node (lf 68727329366109) (lf 114361021104176) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 120407194837147) (lf 131956428636256) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711688377) (lf 9150539925943575281722) (lf 16711688377) (lf 16711688377)) (node (lf 15906676963) (lf 8781442887394336833544) (lf 15906676963) (lf 15906676963)) (lf 141304358969569)) (node (node (lf 53330676293657) (lf 1008916277895102488) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819325087) (lf 1112503466297262088) (lf 12819325087) (lf 12819325087)) (node (lf 1135037413930598572) (lf 8117459182130410602508) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3162411))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 101716705222821) (lf 9298239962830412316700) (lf 101716705222821) (lf 101716705222821)) (node (lf 131956429430984) (lf 12013830180) (lf 131956429430984) (lf 131956429430984)) (node (lf 8389566565) (lf 9445624766435030515744) (lf 8389566565) (lf 8389566565))) (node (node (lf 10403111059) (lf 14362706006) (lf 10403111059) (lf 10403111059)) (node (lf 8855301943827497320616) (lf 9372062974519473537064) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 139103053766869) (lf 17181892736) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224653533) (lf 8781641074365243818044) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1946378253) (lf 6198808653873847435288) (lf 1946378253) (lf 1946378253)) (node (lf 1548349) (lf 9372062987713613070400) (lf 1548349) (lf 1548349)) (node (lf 1108016365720617126) (lf 8707854069482969071624) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 9482770504547611443392)) (node (node (lf 123708011454617) (lf 8486511163792654336024) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691421857) (lf 1112485874379390988) (lf 106115691421857) (lf 106115691421857)) (node (lf 140203907735727) (lf 9445795892225754628108) (lf 140203907735727) (lf 140203907735727)) (lf 3408183))) (node (node (node (lf 4764803079) (lf 98966247473176) (lf 4764803079) (lf 4764803079)) (node (lf 103915728511141) (lf 1035922483570327592) (lf 103915728511141) (lf 103915728511141)) (node (lf 761941) (lf 1112519961656279088) (lf 761941) (lf 761941)) (node (lf 974935) (lf 7674638258362913259556) (lf 974935) (lf 974935))) (node (node (lf 10268893319) (lf 136351522422836) (lf 10268893319) (lf 10268893319)) (node (lf 134702591025317) (lf 126457260376166) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510321697) (lf 9445363544462503018504) (lf 6510321697) (lf 6510321697)) (node (lf 141304358985967) (lf 140750776959046) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 88521223397517) (lf 900812294651707416) (lf 88521223397517) (lf 88521223397517)) (node (lf 103916399599773) (lf 9150593983432754987092) (lf 103916399599773) (lf 103916399599773)) (node (lf 1621361844068057128) (lf 8707556834106585333772) (lf 1621361844068057128) (lf 1621361844068057128)) (lf 3326217)) (node (node (lf 10773132748219717271556) (lf 8412471988117571960860) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 9445602264933595545776) (lf 1112518859728715788) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7584210993) (lf 96767358402586) (lf 7584210993) (lf 7584210993)) (lf 3211591))) (node (node (node (lf 1188972293469052932) (lf 105563585773596) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1433647) (lf 8855301938875533361192) (lf 1433647) (lf 1433647)) (node (lf 8120967253) (lf 1112518863621029958) (lf 8120967253) (lf 8120967253)) (node (lf 8523833435) (lf 9445669804630327558180) (lf 8523833435) (lf 8523833435))) (node (node (lf 101715631349897) (lf 138551351017536) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564823) (lf 1144040760733057126) (lf 1564823) (lf 1564823)) (node (lf 140752589553824) (lf 8117288043145546956808) (lf 140752589553824) (lf 140752589553824)) (node (lf 70927023743041) (lf 130857722298476) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 18144022454295) (lf 1135001674298916888) (lf 18144022454295) (lf 18144022454295)) (node (lf 9298010295745849426076) (lf 9150666050922397696102) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1639378441600868458) (lf 8117306059743079727116) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3277083)) (node (node (lf 99517413499013) (lf 7084360458003596869660) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736550504854511682) (lf 990890334647713818) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 141303419363537) (lf 120956614574106) (lf 141303419363537) (lf 141303419363537)) (lf 3227993)))) (node (node (node (node (lf 548871) (lf 3162479) (lf 548871) (lf 548871)) (node (lf 1384489) (lf 8486511165991677591580) (lf 1384489) (lf 1384489)) (node (lf 1925339) (lf 16577200160) (lf 1925339) (lf 1925339)) (node (lf 2023651) (lf 8117360113933724549152) (lf 2023651) (lf 2023651))) (node (node (lf 11544002701) (lf 125355600674856) (lf 11544002701) (lf 11544002701)) (node (lf 1369155863667154984) (lf 9150593959243499175976) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 68725987057749) (lf 14764925020) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672658288700) (lf 8707854091473201627184) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 120407194820755) (lf 126459138850916) (lf 120407194820755) (lf 120407194820755)) (node (lf 9150449853405299277976) (lf 8855392024062220468288) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 134706081079461) (lf 8781496930589865377800) (lf 134706081079461) (lf 134706081079461)) (lf 141304224751841)) (node (node (lf 10625756967207516225564) (lf 1117002668952191000) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114325151) (lf 1062924286098300936) (lf 17114325151) (lf 17114325151)) (node (lf 62129856897071) (lf 9445624755439914237964) (lf 62129856897071) (lf 62129856897071)) (lf 3309867))) (node (node (node (lf 106501) (lf 3539325) (lf 106501) (lf 106501)) (node (lf 6789194545579406164104) (lf 9372080982320913285148) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 131956429430984) (lf 1153057305299779620) (lf 131956429430984) (lf 131956429430984)) (node (lf 16712114405) (lf 8781587015776552484896) (lf 16712114405) (lf 16712114405))) (node (node (lf 3557007379) (lf 16107536496) (lf 3557007379) (lf 3557007379)) (node (lf 1080969475564863656) (lf 1008905284121002036) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 123709890928797) (lf 1153052358504087662) (lf 123709890928797) (lf 123709890928797)) (node (lf 139104664527037) (lf 8781713131959281877052) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 51129237069837) (lf 7822122132363240767512) (lf 51129237069837) (lf 51129237069837)) (node (lf 33539064504349) (lf 1117015866312949856) (lf 33539064504349) (lf 33539064504349)) (node (lf 6913040425) (lf 130851011411976) (lf 6913040425) (lf 6913040425)) (lf 3227907)) (node (node (lf 1008911880453079196) (lf 9150611964845915668504) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 141300197744801) (lf 1112497969007476748) (lf 141300197744801) (lf 141300197744801)) (node (lf 1144046262788374758) (lf 87971265249306) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3391803))) (node (node (node (lf 13355786375) (lf 116558433779736) (lf 13355786375) (lf 13355786375)) (node (lf 130304812916909) (lf 1144008874627416104) (lf 130304812916909) (lf 130304812916909)) (node (lf 1761367) (lf 16577429564) (lf 1761367) (lf 1761367)) (node (lf 2023639) (lf 8781442902787499622436) (lf 2023639) (lf 2023639))) (node (node (lf 10671546503) (lf 125356808634426) (lf 10671546503) (lf 10671546503)) (node (lf 1098979476296319140) (lf 1008922876307046484) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8657838161) (lf 7305604282303086018568) (lf 8657838161) (lf 8657838161)) (node (lf 1153061709118619838) (lf 8781641085360360095824) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 121506572230797) (lf 8412471985918548705304) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557138589) (lf 9298185957018279116896) (lf 106115557138589) (lf 106115557138589)) (node (lf 909419) (lf 6493974566855176880140) (lf 909419) (lf 909419)) (lf 3260685)) (node (node (lf 10773348927599102173188) (lf 810742501396086812) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 9445602263833815416992) (lf 1153019920293822476) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7584194641) (lf 8117414153830718210074) (lf 7584194641) (lf 7584194641)) (lf 3162443))) (node (node (node (lf 110511187370117) (lf 125354795368476) (lf 110511187370117) (lf 110511187370117)) (node (lf 7449600047) (lf 1026930677478359080) (lf 7449600047) (lf 7449600047)) (node (lf 1549291054145634328) (lf 1153030368271532102) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16980599003) (lf 129753378816036) (lf 16980599003) (lf 16980599003))) (node (node (lf 101165338640520) (lf 16107765872) (lf 101165338640520) (lf 101165338640520)) (node (lf 2023575) (lf 1144052855360962684) (lf 2023575) (lf 2023575)) (node (lf 15369789603) (lf 9445453616455050592264) (lf 15369789603) (lf 15369789603)) (lf 70926889590849)) (node (node (lf 10805829787) (lf 7084360455804573614104) (lf 10805829787) (lf 10805829787)) (node (lf 4362592287) (lf 9372063014101892137072) (lf 4362592287) (lf 4362592287)) (node (lf 139104396091627) (lf 9445471633052583362572) (lf 139104396091627) (lf 139104396091627)) (lf 3178785)) (node (node (lf 8412526040113757855906) (lf 9297969746852769595420) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 126458200129735) (lf 1062947928685772826) (lf 126458200129735) (lf 126458200129735)) (node (lf 141303419347121) (lf 129752707727386) (lf 141303419347121) (lf 141303419347121)) (lf 3195229)))) (node (node (node (node (lf 9518817198302440767492) (lf 3309935) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 31338833158153) (lf 9371954881531346681884) (lf 31338833158153) (lf 31338833158153)) (node (lf 7449731143) (lf 1112519960582537248) (lf 7449731143) (lf 7449731143)) (node (lf 2056403) (lf 8117414157129253093408) (lf 2056403) (lf 2056403))) (node (node (lf 1294470) (lf 138549740404776) (lf 1294470) (lf 1294470)) (node (lf 106114751783081) (lf 9150611973642008690728) (lf 106114751783081) (lf 106114751783081)) (node (lf 12839492374438441861204) (lf 1071977669606621276) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224768221) (lf 140749300564016) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 981886983952629915) (lf 131956831289446) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 94905178124558541550665754) (lf 9150593972437638709312) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892455) (lf 8781541966586139164680) (lf 1892455) (lf 1892455)) (lf 141303956250849)) (node (node (lf 106113677910173) (lf 8486457120597125791768) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738221944865) (lf 1071955126732570632) (lf 35738221944865) (lf 35738221944865)) (node (lf 110621361578709332567834670) (lf 8781587004781436207116) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3211569))) (node (node (node (lf 11074084997) (lf 11274838056) (lf 11074084997) (lf 11074084997)) (node (lf 828759099802173576) (lf 8412724190796216795166) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14698602707) (lf 936847140595564592) (lf 14698602707) (lf 14698602707)) (node (lf 16980549845) (lf 9445723845626832846880) (lf 16980549845) (lf 16980549845))) (node (node (lf 10182836931263069306884) (lf 126455514972206) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1532083) (lf 1008908582655885370) (lf 1532083) (lf 1532083)) (node (lf 1008927827197329564) (lf 6493884492663606050824) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 9445872513900345131196) (lf 8707800060372300988486) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6241394717) (lf 8486204919017992585240) (lf 6241394717) (lf 6241394717)) (node (lf 68723839311925) (lf 1080990367828803686) (lf 68723839311925) (lf 68723839311925)) (node (lf 8121098341) (lf 9445804897225986129928) (lf 8121098341) (lf 8121098341)) (lf 3326211)) (node (node (lf 303139) (lf 9298239960631389061144) (lf 303139) (lf 303139)) (node (lf 106115557105825) (lf 1112503466565697548) (lf 106115557105825) (lf 106115557105825)) (node (lf 1144045712696983726) (lf 8117306067439661121562) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3277117))) (node (node (node (lf 13355901063) (lf 131951596797976) (lf 13355901063) (lf 13355901063)) (node (lf 130303739076749) (lf 6862999535715749363752) (lf 130303739076749) (lf 130303739076749)) (node (lf 1108003719927611542) (lf 1112503470458011718) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140754200477940) (lf 7674737337554715590692) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 2214797335) (lf 13423345728) (lf 2214797335) (lf 2214797335)) (node (lf 1564857) (lf 1080987067414872160) (lf 1564857) (lf 1564857)) (node (lf 141302345474257) (lf 8707556831907562078216) (lf 141302345474257) (lf 141302345474257)) (node (lf 70927023841401) (lf 140751448047696) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 121508719763613) (lf 810742501127651352) (lf 121508719763613) (lf 121508719763613)) (node (lf 139101174472861) (lf 9298240000213807661152) (lf 139101174472861) (lf 139101174472861)) (node (lf 16846266603) (lf 8117288045344570212364) (lf 16846266603) (lf 16846266603)) (lf 3195157)) (node (node (lf 99517413499043) (lf 954857689472204828) (lf 99517413499043) (lf 99517413499043)) (node (lf 15369576581) (lf 806241100657721370) (lf 15369576581) (lf 15369576581)) (node (lf 62129722499121) (lf 108861986488346) (lf 62129722499121) (lf 62129722499121)) (lf 3293515))) (node (node (node (lf 900812293645844612) (lf 105563719991326) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16040468655) (lf 1135017068535447592) (lf 16040468655) (lf 16040468655)) (node (lf 6241869907) (lf 13959299123) (lf 6241869907) (lf 6241869907)) (node (lf 17114816699) (lf 9445804912619148918820) (lf 17114816699) (lf 17114816699))) (node (node (lf 32437673631771) (lf 136353669906516) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362543129) (lf 9297996781644673400884) (lf 4362543129) (lf 4362543129)) (node (lf 1053968771944571042) (lf 8117306057544056471560) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 70926621089889)) (node (node (lf 10671579287) (lf 8486313005409049673752) (lf 10671579287) (lf 10671579287)) (node (lf 8523341883) (lf 806229004821676040) (lf 8523341883) (lf 8523341883)) (node (lf 139104127639725) (lf 96766418878476) (lf 139104127639725) (lf 139104127639725)) (lf 3293473)) (node (node (lf 8412526040113757855876) (lf 7822284264148849655836) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14027399367) (lf 846764694902824992) (lf 14027399367) (lf 14027399367)) (node (lf 1153054011731837104) (lf 9445795899922336022554) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 3342685)))) (node (node (node (node (lf 1204359) (lf 3424627) (lf 1204359) (lf 1204359)) (node (lf 3825541129) (lf 9298185919634883772444) (lf 3825541129) (lf 3825541129)) (node (lf 184725470322766) (lf 891811143516471332) (lf 184725470322766) (lf 184725470322766)) (node (lf 1728691) (lf 8117459193125526880288) (lf 1728691) (lf 1728691))) (node (node (lf 1204243) (lf 12483657786) (lf 1204243) (lf 1204243)) (node (lf 132503030833321) (lf 9298194933431208296488) (lf 132503030833321) (lf 132503030833321)) (node (lf 12839492374438441811996) (lf 16577822828) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139105067049149) (lf 108864268189756) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 2214830107) (lf 139654083887216) (lf 2214830107) (lf 2214830107)) (node (lf 1126004373065261234) (lf 9150666030031676768320) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 131407143297191) (lf 8707800026287440527368) (lf 131407143297191) (lf 131407143297191)) (lf 9482770506747171700960)) (node (node (lf 123708011454623) (lf 8265105198911463276568) (lf 123708011454623) (lf 123708011454623)) (node (lf 70922862469153) (lf 1112473779751305228) (lf 70922862469153) (lf 70922862469153)) (node (lf 140203907735787) (lf 129751768203276) (lf 140203907735787) (lf 140203907735787)) (lf 3375413))) (node (node (node (lf 1351813) (lf 85772107743256) (lf 1351813) (lf 1351813)) (node (lf 163831125229602) (lf 109962706878504) (lf 163831125229602) (lf 163831125229602)) (node (lf 1744981) (lf 16577331248) (lf 1744981) (lf 1744981)) (node (lf 16443416757) (lf 8781713116566119088160) (lf 16443416757) (lf 16443416757))) (node (node (lf 10182981059645553131524) (lf 116560312827956) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 4094107701) (lf 1080969475228827712) (lf 4094107701) (lf 4094107701)) (node (lf 1135030266232471708) (lf 8117197971152999383048) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 9445872510601273245884) (lf 8707854103567829532742) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 4093878285) (lf 9371648634557661675544) (lf 4093878285) (lf 4093878285)) (node (lf 106115557187765) (lf 8265105231896812109908) (lf 106115557187765) (lf 106115557187765)) (node (lf 1621361844068073572) (lf 7305604284502109274124) (lf 1621361844068073572) (lf 1621361844068073572)) (lf 3211529)) (node (node (lf 15235080355) (lf 6420223628153316507676) (lf 15235080355) (lf 15235080355)) (node (lf 141300197695665) (lf 12013633548) (lf 141300197695665) (lf 141300197695665)) (node (lf 62129856946257) (lf 6936768489915630878746) (lf 62129856946257) (lf 62129856946257)) (lf 3408193))) (node (node (node (lf 9740061028098481635332) (lf 92369446043676) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1062946280693858444) (lf 7822257249148155150376) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5839167513) (lf 16577511494) (lf 5839167513) (lf 5839167513)) (node (lf 140754200477880) (lf 8117504231320823922724) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 270361) (lf 125357211287616) (lf 270361) (lf 270361)) (node (lf 1564851) (lf 1080989266438127716) (lf 1564851) (lf 1564851)) (node (lf 140752589652176) (lf 6493974564656153624584) (lf 140752589652176) (lf 140752589652176)) (node (lf 70927023808625) (lf 129757136912476) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 990895282853224602) (lf 1008900884732313624) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 7084401006900703232156) (lf 9372081019704308629600) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1941613) (lf 9445453618654073847820) (lf 1941613) (lf 1941613)) (lf 3326229)) (node (node (lf 95119098552453) (lf 1135001674567352348) (lf 95119098552453) (lf 95119098552453)) (node (lf 125358554284164) (lf 936833390257528858) (lf 125358554284164) (lf 125358554284164)) (node (lf 70926083956785) (lf 114359544709146) (lf 70926083956785) (lf 70926083956785)) (lf 3244369))) (node (node (node (lf 1155085) (lf 11544100904) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 8855392010868080934952) (lf 1450033) (lf 1450033)) (node (lf 14832853203) (lf 1062963873282097232) (lf 14832853203) (lf 14832853203)) (node (lf 68727732019293) (lf 108863462883376) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10404369013426366930962) (lf 131955757547606) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12416622745) (lf 9298167918430513791028) (lf 12416622745) (lf 12416622745)) (node (lf 59930162520101) (lf 7674638242969750470664) (lf 59930162520101) (lf 59930162520101)) (lf 141304359002361)) (node (node (lf 35736342749209) (lf 8855274908481676066840) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575599) (lf 846775145363636232) (lf 12953575599) (lf 12953575599)) (node (lf 139104127590573) (lf 8117414146134136815628) (lf 139104127590573) (lf 139104127590573)) (lf 3227941)) (node (node (lf 11342766215) (lf 8855301932278463594524) (lf 11342766215) (lf 11342766215)) (node (lf 114362699792520) (lf 1112497970349654048) (lf 114362699792520) (lf 114362699792520)) (node (lf 1007733) (lf 7674584212968361459744) (lf 1007733) (lf 1007733)) (lf 3228009))))) (node (node (node (node (node (lf 286725) (lf 3260781) (lf 286725) (lf 286725)) (node (lf 15503581351) (lf 8412670146501176623132) (lf 15503581351) (lf 15503581351)) (node (lf 876611) (lf 10737836064) (lf 876611) (lf 876611)) (node (lf 2007251) (lf 9445471644047699640352) (lf 2007251) (lf 2007251))) (node (node (lf 94568470126724) (lf 116559507521576) (lf 94568470126724) (lf 94568470126724)) (node (lf 11216124835161333678120) (lf 9150548923247225389096) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1126020867820241050) (lf 1153057308252569680) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 68726792364093) (lf 8707800048277673082928) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 120407060603027) (lf 136354475212896) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416524441) (lf 8855446063959214129210) (lf 12416524441) (lf 12416524441)) (node (lf 130307497681061) (lf 7305757404690416893960) (lf 130307497681061) (lf 130307497681061)) (lf 141304358904001)) (node (node (lf 10625612834976808796184) (lf 1026930676404617240) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 17114325179) (lf 990890333439754248) (lf 17114325179) (lf 17114325179)) (node (lf 1135039063399366828) (lf 108861046964236) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3195179))) (node (node (node (lf 872488965) (lf 3219847) (lf 872488965) (lf 872488965)) (node (lf 97318121808009) (lf 9372026939125384740892) (lf 97318121808009) (lf 97318121808009)) (node (lf 15034097864) (lf 1062947929356861476) (lf 15034097864) (lf 15034097864)) (node (lf 8389566549) (lf 8117504229121800667168) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161207443) (lf 15033794656) (lf 14161207443) (lf 14161207443)) (node (lf 1080961229026328744) (lf 9372080988917983051816) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 121510733455517) (lf 1071986465699643500) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304224653501) (lf 129754989428796) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 4093878299) (lf 774704908015468568) (lf 4093878299) (lf 4093878299)) (node (lf 35738222026805) (lf 1008923977697722454) (lf 35738222026805) (lf 35738222026805)) (node (lf 9076870067985174806694) (lf 8781641045777941495816) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 9482761497348356702400)) (node (node (lf 864779649745649816) (lf 9150593950447406153752) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 141300197744829) (lf 846775145632071692) (lf 141300197744829) (lf 141300197744829)) (node (lf 131407411994799) (lf 9445804899425009385484) (lf 131407411994799) (lf 131407411994799)) (lf 3424567))) (node (node (node (lf 1122439) (lf 102264782405656) (lf 1122439) (lf 1122439)) (node (lf 97318390243469) (lf 1080958479844114472) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832804051) (lf 891816092325429308) (lf 14832804051) (lf 14832804051)) (node (lf 2040055) (lf 8117360116132747804708) (lf 2040055) (lf 2040055))) (node (node (lf 14429659287) (lf 138550545711156) (lf 14429659287) (lf 14429659287)) (node (lf 134702859460773) (lf 131954818515056) (lf 134702859460773) (lf 134702859460773)) (node (lf 70925010313297) (lf 6051225685288554807304) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304358887615) (lf 8781713137456840015942) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 103914654638235) (lf 7822176175558769311768) (lf 103914654638235) (lf 103914654638235)) (node (lf 139100906021037) (lf 9298185950421209350228) (lf 139100906021037) (lf 139100906021037)) (node (lf 1925227) (lf 8781343810401557757964) (lf 1925227) (lf 1925227)) (lf 3178765)) (node (node (lf 10773348927599102173218) (lf 8486258964412544385052) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 9445602264933595545760) (lf 1071933684510515212) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 70926084202545) (lf 8707655920994969059354) (lf 70926084202545) (lf 70926084202545)) (lf 3227975))) (node (node (node (lf 110511187370119) (lf 116558702215196) (lf 110511187370119) (lf 110511187370119)) (node (lf 3288719399) (lf 9150449844055423057960) (lf 3288719399) (lf 3288719399)) (node (lf 6510256153) (lf 1071965570347876403) (lf 6510256153) (lf 6510256153)) (node (lf 8523833403) (lf 120957285662756) (lf 8523833403) (lf 8523833403))) (node (node (lf 828750302635278472) (lf 139650862661696) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 2023615) (lf 1135039059036438640) (lf 2023615) (lf 2023615)) (node (lf 1153045214430625952) (lf 87970057289736) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 70927023611969) (lf 140753327095916) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 34636831121435) (lf 1144008873553674264) (lf 34636831121435) (lf 34636831121435)) (node (lf 9298023808193998979228) (lf 9298240003512342544486) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1639378441399517284) (lf 90169349013516) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3293467)) (node (node (lf 125906229502117) (lf 8412526031313100505116) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027664488512300269574) (lf 1112510064575086618) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 141303419363505) (lf 8707854079378573721626) (lf 141303419363505) (lf 141303419363505)) (lf 3440987)))) (node (node (node (node (lf 286739) (lf 3211631) (lf 286739) (lf 286739)) (node (lf 22542605918217) (lf 8855446047466539712540) (lf 22542605918217) (lf 22542605918217)) (node (lf 1917146) (lf 1062947929088426016) (lf 1917146) (lf 1917146)) (node (lf 2023635) (lf 96767761055776) (lf 2023635) (lf 2023635))) (node (node (lf 94568470126724) (lf 126455112319016) (lf 94568470126724) (lf 94568470126724)) (node (lf 97318524526761) (lf 9298167911833444024360) (lf 97318524526761) (lf 97318524526761)) (node (lf 53332555767837) (lf 16577691740) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672121417788) (lf 8781641067768174051376) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 120409073901723) (lf 131956697071716) (lf 120409073901723) (lf 120409073901723)) (node (lf 1531963) (lf 8855401031261475225664) (lf 1531963) (lf 1531963)) (node (lf 15906676901) (lf 8117459179931387346952) (lf 15906676901) (lf 15906676901)) (lf 141304224686305)) (node (node (lf 10625756967207516225560) (lf 7896161310237346398232) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1581121) (lf 1062947927477813256) (lf 1581121) (lf 1581121)) (node (lf 69826572574767) (lf 8117504218126684389388) (lf 69826572574767) (lf 69826572574767)) (lf 3326251))) (node (node (node (lf 2483134469) (lf 3359103) (lf 2483134469) (lf 2483134469)) (node (lf 828759099802173604) (lf 7822176178857304195102) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14430150867) (lf 846775148047990832) (lf 14430150867) (lf 14430150867)) (node (lf 16712114389) (lf 9445669802431304302624) (lf 16712114389) (lf 16712114389))) (node (node (lf 5704491033) (lf 16644407416) (lf 5704491033) (lf 5704491033)) (node (lf 434227) (lf 1080962878159061044) (lf 434227) (lf 434227)) (node (lf 139103322218653) (lf 5682227753418909384712) (lf 139103322218653) (lf 139103322218653)) (node (lf 139104664395965) (lf 9445795918614033694780) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 51131384569883) (lf 7895909108658213191704) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570860085) (lf 1035953272043389028) (lf 68723570860085) (lf 68723570860085)) (node (lf 8121098343) (lf 140746616209416) (lf 8121098343) (lf 8121098343)) (lf 3260675)) (node (node (lf 1008911880453079192) (lf 8855473066865280729112) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115557171377) (lf 936825693676134412) (lf 106115557171377) (lf 106115557171377)) (node (lf 1080995317913796782) (lf 8707583863400931000346) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3522875))) (node (node (node (lf 1237127) (lf 117657945423896) (lf 1237127) (lf 1237127)) (node (lf 130304007577741) (lf 8412499016312405999656) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839151175) (lf 1062952878165819452) (lf 5839151175) (lf 5839151175)) (node (lf 2039929) (lf 7305757420083579682852) (lf 2039929) (lf 2039929))) (node (node (lf 14429708439) (lf 131953878499386) (lf 14429708439) (lf 14429708439)) (node (lf 1098981675319574692) (lf 1117009267364134996) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510223393) (lf 7674539163777948139528) (lf 6510223393) (lf 6510223393)) (node (lf 1153061708850118846) (lf 9445723872015111913552) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 121508719730843) (lf 8486258962213521129496) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472885) (lf 9150621011627589025888) (lf 139101174472885) (lf 139101174472885)) (node (lf 1007723) (lf 6936696424625011425292) (lf 1007723) (lf 1007723)) (lf 3293453)) (node (node (lf 95119098552483) (lf 837764099160358940) (lf 95119098552483) (lf 95119098552483)) (node (lf 581699) (lf 1153057303689166860) (lf 581699) (lf 581699)) (node (lf 7584194609) (lf 103364428267546) (lf 7584194609) (lf 7584194609)) (lf 3195211))) (node (node (node (lf 110512261243017) (lf 131951865233436) (lf 110512261243017) (lf 110512261243017)) (node (lf 11142328850567662002214) (lf 1035937876733116456) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1549304248956272664) (lf 1153057307581481030) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16980598971) (lf 130852890460196) (lf 16980598971) (lf 16980598971))) (node (node (lf 828750302635278472) (lf 117661971955796) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9076653869361316282518) (lf 8486529190285791756334) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15772475619) (lf 6493992579054663139336) (lf 15772475619) (lf 15772475619)) (lf 70926889525345)) (node (node (lf 105014166282395) (lf 900818891721572376) (lf 105014166282395) (lf 105014166282395)) (node (lf 8523358271) (lf 9372081028500401651824) (lf 8523358271) (lf 8523358271)) (node (lf 132507057873069) (lf 7305703363693911605260) (lf 132507057873069) (lf 132507057873069)) (lf 3211553)) (node (node (lf 8412490009117514285188) (lf 7084387479601361141788) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117661167575174) (lf 1112518860668239898) (lf 117661167575174) (lf 117661167575174)) (node (lf 132507057660081) (lf 130852219371546) (lf 132507057660081) (lf 132507057660081)) (lf 3244381)))) (node (node (node (node (lf 1106053) (lf 3342703) (lf 1106053) (lf 1106053)) (node (lf 2751766537) (lf 8486529180390187106332) (lf 2751766537) (lf 2751766537)) (node (lf 1712209) (lf 806241101328810020) (lf 1712209) (lf 1712209)) (node (lf 2056371) (lf 103364830920736) (lf 2056371) (lf 2056371))) (node (node (lf 1425542) (lf 139649252048936) (lf 1425542) (lf 1425542)) (node (lf 132503030849705) (lf 9371972902526925963304) (lf 132503030849705) (lf 132503030849705)) (node (lf 12839366271999406669852) (lf 1112519964609069148) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224768189) (lf 8781713125362212110384) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 981886983818403986) (lf 136354877866086) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 105016045559963) (lf 9298167925027583557696) (lf 105016045559963) (lf 105016045559963)) (node (lf 7449927751) (lf 9445624753240890982408) (lf 7449927751) (lf 7449927751)) (lf 141303956250817)) (node (node (lf 123705863954589) (lf 9150539907251877609496) (lf 123705863954589) (lf 123705863954589)) (node (lf 70922862567473) (lf 1071931486091722760) (lf 70922862567473) (lf 70922862567473)) (node (lf 110620845065368920025317422) (lf 9445669791436188024844) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3244337))) (node (node (node (lf 1122437) (lf 12482797626) (lf 1122437) (lf 1122437)) (node (lf 828759099802157192) (lf 783720904437121064) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14430134419) (lf 1112503468981616688) (lf 14430134419) (lf 14430134419)) (node (lf 16980549813) (lf 129753110380576) (lf 16980549813) (lf 16980549813))) (node (node (lf 10182981046451145162756) (lf 131953073193006) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 1466531) (lf 1080966176693944378) (lf 1466531) (lf 1466531)) (node (lf 9298167940976811344028) (lf 6936606350433440595976) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 9445872513900345000124) (lf 8781587036667273412678) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 33537319477261) (lf 8855139800492854706200) (lf 33537319477261) (lf 33537319477261)) (node (lf 11658630518499585720348) (lf 1117019164847833190) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 7584129065) (lf 5903651734897633214476) (lf 7584129065) (lf 7584129065)) (lf 3547567)) (node (node (lf 811043) (lf 9298275989428408090648) (lf 811043) (lf 811043)) (node (lf 141300197728433) (lf 990890333708189708) (lf 141300197728433) (lf 141300197728433)) (node (lf 1974385) (lf 90170288537626) (lf 1974385) (lf 1974385)) (lf 3326269))) (node (node (node (lf 13356032135) (lf 136349643374616) (lf 13356032135) (lf 13356032135)) (node (lf 130304812884109) (lf 7084360464600666636328) (lf 130304812884109) (lf 130304812884109)) (node (lf 135254360244374) (lf 990900781685899334) (lf 135254360244374) (lf 135254360244374)) (node (lf 1153058410315284664) (lf 8117459195324550135844) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1677910025) (lf 116561118134336) (lf 1677910025) (lf 1677910025)) (node (lf 1515687) (lf 1117015864433901664) (lf 1515687) (lf 1515687)) (node (lf 123709890896033) (lf 8781343808202534502408) (lf 123709890896033) (lf 123709890896033)) (node (lf 70927023841393) (lf 8781713142954398154832) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 121508719730829) (lf 864785696656195608) (lf 121508719730829) (lf 121508719730829)) (node (lf 103915996946589) (lf 9372026976508780085344) (lf 103915996946589) (lf 103915996946589)) (node (lf 16040943843) (lf 87970325725196) (lf 16040943843) (lf 16040943843)) (lf 3227925)) (node (node (lf 125905692565667) (lf 963864888726962204) (lf 125905692565667) (lf 125905692565667)) (node (lf 15302557896) (lf 1112485875318915098) (lf 15302557896) (lf 15302557896)) (node (lf 8657969233) (lf 8707755000186771390490) (lf 8657969233) (lf 8657969233)) (lf 3342667))) (node (node (node (lf 7379454317793297612932) (lf 123155906297886) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16040452263) (lf 7896161319033439420456) (lf 16040452263) (lf 16040452263)) (node (lf 8255152219) (lf 13960110160) (lf 8255152219) (lf 8255152219)) (node (lf 16846250171) (lf 103365904662576) (lf 16846250171) (lf 16846250171))) (node (node (lf 10404224882845128286226) (lf 138552693194836) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 8120705081) (lf 8265006135112823734324) (lf 8120705081) (lf 8120705081)) (node (lf 1876069) (lf 90169080578056) (lf 1876069) (lf 1876069)) (lf 70926621089857)) (node (node (lf 12819095707) (lf 8855247886883911794712) (lf 12819095707) (lf 12819095707)) (node (lf 4228243487) (lf 806232303356608520) (lf 4228243487) (lf 4228243487)) (node (lf 139104396091621) (lf 8707655913298387664908) (lf 139104396091621) (lf 139104396091621)) (lf 3326241)) (node (node (lf 3154452519) (lf 7896071240443822080028) (lf 3154452519) (lf 3154452519)) (node (lf 13490512009) (lf 846764698862321696) (lf 13490512009) (lf 13490512009)) (node (lf 1085498367919390896) (lf 6493992592248802672672) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 3318163)))) (node (node (node (node (lf 1335431) (lf 3506547) (lf 1335431) (lf 1335431)) (node (lf 97318121824421) (lf 8855473069064303984668) (lf 97318121824421) (lf 97318121824421)) (node (lf 1513271053890756686) (lf 936847139790258212) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 9224480056518695862450) (lf 108862389141536) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 188435) (lf 12886310976) (lf 188435) (lf 188435)) (node (lf 132504104607917) (lf 9371981909726180720680) (lf 132504104607917) (lf 132504104607917)) (node (lf 123709890978005) (lf 15973376110) (lf 123709890978005) (lf 123709890978005)) (node (lf 141304224719085) (lf 8781541995173441486908) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 18143888236557) (lf 138555109113976) (lf 18143888236557) (lf 18143888236557)) (node (lf 9224227824150620029082) (lf 9298239982621621616704) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1108016365720846534) (lf 8781587002582412951560) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 9482770506747171700928)) (node (node (lf 106113677893785) (lf 9150548914451132366872) (lf 106113677893785) (lf 106113677893785)) (node (lf 96718788228421268288241712) (lf 1112477078286237708) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 132507192090799) (lf 130851279847436) (lf 132507192090799) (lf 132507192090799)) (lf 3424565))) (node (node (node (lf 1105927) (lf 92369177608216) (lf 1105927) (lf 1105927)) (node (lf 163834346455074) (lf 954857690277511208) (lf 163834346455074) (lf 163834346455074)) (node (lf 6241820755) (lf 1062947930162167856) (lf 6241820755) (lf 6241820755)) (node (lf 9298276040562678857908) (lf 9445795903220870905888) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10182981059645553180676) (lf 123157382692916) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 4094074917) (lf 1116998272247857216) (lf 4094074917) (lf 4094074917)) (node (lf 1843297) (lf 76974940848136) (lf 1843297) (lf 1843297)) (node (lf 2089087) (lf 8781641079862801956934) (lf 2089087) (lf 2089087))) (node (node (lf 6241361933) (lf 774711505085333528) (lf 6241361933) (lf 6241361933)) (node (lf 106115557187741) (lf 8412679184486756958292) (lf 106115557187741) (lf 106115557187741)) (node (lf 1621357445350457384) (lf 7674539165976971395084) (lf 1621357445350457384) (lf 1621357445350457384)) (lf 3227913)) (node (node (lf 1017911383462019235) (lf 6641584557038233780252) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 141300197695649) (lf 9396215820) (lf 141300197695649) (lf 141300197695649)) (node (lf 62129856946225) (lf 7305703371390492999706) (lf 62129856946225) (lf 62129856946225)) (lf 3522881))) (node (node (node (lf 1188963496369373188) (lf 11544002588) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1062952877965025420) (lf 9297996775047603634216) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8120967255) (lf 1062958370958917683) (lf 8120967255) (lf 8120967255)) (node (lf 8523849851) (lf 114360215797796) (lf 8523849851) (lf 8523849851))) (node (node (lf 204809) (lf 126456722931776) (lf 204809) (lf 204809)) (node (lf 1466535) (lf 1117018063457157220) (lf 1466535) (lf 1466535)) (node (lf 123709823778976) (lf 6936696422425988169736) (lf 123709823778976) (lf 123709823778976)) (node (lf 70927023808609) (lf 130856648556636) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 990895282651873420) (lf 1026915283241828376) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 9298023808194401697964) (lf 8855473108646722584676) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 68727060930661) (lf 6493992581253686394892) (lf 68727060930661) (lf 68727060930661)) (lf 3162395)) (node (node (lf 125905692598437) (lf 7084333436405832597532) (lf 125905692598437) (lf 125905692598437)) (node (lf 15302557828) (lf 936847139119169562) (lf 15302557828) (lf 15302557828)) (node (lf 141303419363565) (lf 8707800036183045177370) (lf 141303419363565) (lf 141303419363565)) (lf 3260753))) (node (node (node (lf 147336437276676) (lf 98967321215016) (lf 147336437276676) (lf 147336437276676)) (node (lf 35737416622121) (lf 9150539916047970631720) (lf 35737416622121) (lf 35737416622121)) (node (lf 16846135515) (lf 1112518864292118608) (lf 16846135515) (lf 16846135515)) (node (lf 70926889492573) (lf 8707755012281399296048) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10404369013426501148690) (lf 136353804124246) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 16711622837) (lf 8855473082258443518004) (lf 16711622837) (lf 16711622837)) (node (lf 7852630117) (lf 8117360100739585015816) (lf 7852630117) (lf 7852630117)) (lf 141304359002353)) (node (node (lf 53328528793625) (lf 8855301930079440338968) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953575583) (lf 891811141637423112) (lf 12953575583) (lf 12953575583)) (node (lf 1135039063399416036) (lf 103363488743436) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3260709)) (node (node (lf 15503532199) (lf 9150449837458353291292) (lf 15503532199) (lf 15503532199)) (node (lf 647235) (lf 936847139521822752) (lf 647235) (lf 647235)) (node (lf 111830139851395718072385586) (lf 8117306070738196004896) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3309929))))) (node (node (node (node (node (lf 155655) (lf 3309933) (lf 155655) (lf 155655)) (node (lf 15503515783) (lf 8855401011470265925660) (lf 15503515783) (lf 15503515783)) (node (lf 876635) (lf 12013797408) (lf 876635) (lf 876635)) (node (lf 2007219) (lf 7305703374689027883040) (lf 2007219) (lf 2007219))) (node (node (lf 10470137988) (lf 117659019165736) (lf 10470137988) (lf 10470137988)) (node (lf 1369155862660497448) (lf 8486511172588747358248) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 1810525) (lf 14764703795) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419804) (lf 8781587024572645507120) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 120409073885339) (lf 138553498501216) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711622825) (lf 9298167921729048674362) (lf 16711622825) (lf 16711622825)) (node (lf 15369789605) (lf 8117414143935113560072) (lf 15369789605) (lf 15369789605)) (lf 141304358772929)) (node (node (lf 10625756950164884652056) (lf 1035937875659374616) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12819226783) (lf 12013600776) (lf 12819226783) (lf 12819226783)) (node (lf 1957999) (lf 8707754992490189996044) (lf 1957999) (lf 1957999)) (lf 3244331))) (node (node (node (lf 73733) (lf 3375485) (lf 73733) (lf 73733)) (node (lf 101716168319113) (lf 9298275991627431346204) (lf 101716168319113) (lf 101716168319113)) (node (lf 16107839688) (lf 1071955128611618852) (lf 16107839688) (lf 16107839688)) (node (lf 8389566517) (lf 114359947362336) (lf 8389566517) (lf 8389566517))) (node (node (lf 14161240211) (lf 15302230116) (lf 14161240211) (lf 14161240211)) (node (lf 1080969475564880044) (lf 837768498280611892) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 139103053766813) (lf 1112519965682810988) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224522429) (lf 130854501072956) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6241361947) (lf 6862891440528599253016) (lf 6241361947) (lf 6241361947)) (node (lf 35738222026781) (lf 1035945575461994582) (lf 35738222026781) (lf 35738222026781)) (node (lf 7584145509) (lf 9445723832432693313544) (lf 7584145509) (lf 7584145509)) (lf 3162371)) (node (node (lf 1008894837821505688) (lf 8486529178191163850776) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 106115691323553) (lf 1112492471449255948) (lf 106115691323553) (lf 106115691323553)) (node (lf 140203773485231) (lf 7674566195271317061658) (lf 140203773485231) (lf 140203773485231)) (lf 3522871))) (node (node (node (lf 10134560903) (lf 105563317338136) (lf 10134560903) (lf 10134560903)) (node (lf 130304007577765) (lf 1116987276863143976) (lf 130304007577765) (lf 130304007577765)) (node (lf 16443482325) (lf 1112510066856788028) (lf 16443482325) (lf 16443482325)) (node (lf 2089207) (lf 96768029491236) (lf 2089207) (lf 2089207))) (node (node (lf 10671546515) (lf 105565599039546) (lf 10671546515) (lf 10671546515)) (node (lf 846777897163571364) (lf 138551888281724) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 53332555735073) (lf 6493947543058389352456) (lf 53332555735073) (lf 53332555735073)) (node (lf 1153061709118619886) (lf 120960238452816) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 121506840682651) (lf 7895963151853741735960) (lf 121506840682651) (lf 121506840682651)) (node (lf 139100906021021) (lf 9150593984532266614870) (lf 139100906021021) (lf 139100906021021)) (node (lf 7449976939) (lf 9445426597056309575692) (lf 7449976939) (lf 7449976939)) (lf 3195149)) (node (node (lf 10773348921001831055364) (lf 8855193845887406506012) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 9445602264933595480224) (lf 1071955127001006092) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 62129856716849) (lf 8781442897289941483546) (lf 62129856716849) (lf 62129856716849)) (lf 3293511))) (node (node (node (lf 110512261111943) (lf 117658213859356) (lf 110512261111943) (lf 110512261111943)) (node (lf 4228259887) (lf 9298023796645367906344) (lf 4228259887) (lf 4228259887)) (node (lf 8120868889) (lf 1071965574978715718) (lf 8120868889) (lf 8120868889)) (node (lf 17114833147) (lf 8707854084876131860516) (lf 17114833147) (lf 17114833147))) (node (node (lf 87971199107208) (lf 15302459492) (lf 87971199107208) (lf 87971199107208)) (node (lf 1368215) (lf 1135043457082949752) (lf 1368215) (lf 1368215)) (node (lf 15504023779) (lf 8707583853505326350344) (lf 15504023779) (lf 15504023779)) (node (lf 70926889590897) (lf 140753461313646) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 1288063580369010710) (lf 6862972505321892069400) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 4362592315) (lf 9372063008604333998182) (lf 4362592315) (lf 4362592315)) (node (lf 1639378441600868452) (lf 8707601870102859120652) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3326235)) (node (node (lf 125906229436549) (lf 8855247889082935050268) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027736546106338197510) (lf 12013748250) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 132507191877809) (lf 8781641055673546145818) (lf 132507191877809) (lf 132507191877809)) (lf 3490139)))) (node (node (node (node (lf 548883) (lf 3244399) (lf 548883) (lf 548883)) (node (lf 26940786647049) (lf 9150593952646429409308) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465223) (lf 1112518861070893088) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 8707655924293503942688) (lf 2023603) (lf 2023603))) (node (node (lf 11745353863) (lf 131952670539816) (lf 11745353863) (lf 11745353863)) (node (lf 106114751783085) (lf 8486529186987256873000) (lf 106114751783085) (lf 106114751783085)) (node (lf 68725987057693) (lf 1062970470351863900) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792886373586534460) (lf 129754184122416) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 837756402579759250) (lf 136354743648356) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4094124059) (lf 8486511185782886891584) (lf 4094124059) (lf 4094124059)) (node (lf 16443547813) (lf 108860778528776) (lf 16443547813) (lf 16443547813)) (lf 141304224686273)) (node (node (lf 10625756967207516209176) (lf 8265096191712208519192) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35738356260897) (lf 1062924286836965384) (lf 35738356260897) (lf 35738356260897)) (node (lf 69826438291503) (lf 114358605185036) (lf 69826438291503) (lf 69826438291503)) (lf 3440943))) (node (node (node (lf 303109) (lf 3383707) (lf 303109) (lf 303109)) (node (lf 792726454291169416) (lf 8264898036627138740254) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14698586323) (lf 891811144321777712) (lf 14698586323) (lf 14698586323)) (node (lf 16712114357) (lf 120957017227296) (lf 16712114357) (lf 16712114357))) (node (node (lf 5704687641) (lf 16912842876) (lf 5704687641) (lf 5704687641)) (node (lf 483379) (lf 1135006073687605300) (lf 483379) (lf 483379)) (node (lf 139103053717661) (lf 5903588682303826657288) (lf 139103053717661) (lf 139103053717661)) (node (lf 139104127525053) (lf 8117504250012521594950) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 2214830093) (lf 8264843990133075312664) (lf 2214830093) (lf 2214830093)) (node (lf 68723570860061) (lf 1080989268317175908) (lf 68723570860061) (lf 68723570860061)) (node (lf 7584145449) (lf 8781713103371979554824) (lf 7584145449) (lf 7584145449)) (lf 3293443)) (node (node (lf 1008911880453062808) (lf 9150620972045170425880) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 106115557171361) (lf 936847138179645452) (lf 106115557171361) (lf 106115557171361)) (node (lf 1144046262788374702) (lf 7305649328194964455450) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3178813))) (node (node (node (lf 1368199) (lf 123155503644696) (lf 1368199) (lf 1368199)) (node (lf 103915460010125) (lf 8486285992607378423848) (lf 103915460010125) (lf 103915460010125)) (node (lf 135254360342726) (lf 1071960077420576828) (lf 135254360342726) (lf 135254360342726)) (node (lf 1056889) (lf 8117414159328276348964) (lf 1056889) (lf 1056889))) (node (node (lf 14429642887) (lf 136351925076026) (lf 14429642887) (lf 14429642887)) (node (lf 93696104730989123072213014) (lf 1117010366875762774) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8657838113) (lf 8117261021547782684680) (lf 8657838113) (lf 8657838113)) (node (lf 1148555360443678910) (lf 129756331606096) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 103914654638221) (lf 8855193843688383250456) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557073053) (lf 9298194964217533874272) (lf 106115557073053) (lf 106115557073053)) (node (lf 16040960235) (lf 7305631306099873546252) (lf 16040960235) (lf 16040960235)) (lf 3326221)) (node (node (lf 99517145063587) (lf 864785696924631068) (lf 99517145063587) (lf 99517145063587)) (node (lf 15369674953) (lf 806232304564568090) (lf 15369674953) (lf 15369674953)) (node (lf 70926084186193) (lf 8781496940485470027802) (lf 70926084186193) (lf 70926084186193)) (lf 3244363))) (node (node (node (lf 756688309476966532) (lf 136349911810076) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11879702695) (lf 1080973873006903336) (lf 11879702695) (lf 11879702695)) (node (lf 1549304248956256280) (lf 990906279244038224) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 17114816747) (lf 140748495257636) (lf 17114816747) (lf 17114816747))) (node (node (lf 101165808427144) (lf 123159530176596) (lf 101165808427144) (lf 101165808427144)) (node (lf 4362543157) (lf 9150611976940543574062) (lf 4362543157) (lf 4362543157)) (node (lf 15504007331) (lf 7305649318299359805448) (lf 15504007331) (lf 15504007331)) (lf 70926889525313)) (node (node (lf 10805829783) (lf 8264952076524132401176) (lf 10805829783) (lf 10805829783)) (node (lf 4228341807) (lf 806221308240166920) (lf 4228341807) (lf 4228341807)) (node (lf 139104127639781) (lf 7674638245168773726220) (lf 139104127639781) (lf 139104127639781)) (lf 3244321)) (node (node (lf 8412526037914533249156) (lf 8412553052910864777244) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 126457260597382) (lf 806234503990509600) (lf 126457260597382) (lf 126457260597382)) (node (lf 141303419117745) (lf 140747824168986) (lf 141303419117745) (lf 141303419117745)) (lf 3277149)))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 1204357) (lf 1204357)) (node (lf 3825606697) (lf 8855464061865049227292) (lf 3825606697) (lf 3825606697)) (node (lf 1513271053890756686) (lf 1112485875990003748) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1859795) (lf 8781496943784004911136) (lf 1859795) (lf 1859795))) (node (node (lf 1425566) (lf 11678351406) (lf 1425566) (lf 1425566)) (node (lf 132504104607919) (lf 8855473075661373751336) (lf 132504104607919) (lf 132504104607919)) (node (lf 12839492374438441861148) (lf 1153042462899437660) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139105067180253) (lf 9445795912016963928112) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 981886983952621714) (lf 136355548954736) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 138001394393243) (lf 9371954901322555981888) (lf 138001394393243) (lf 138001394393243)) (node (lf 108203214782563297027211302) (lf 8117504215927661133832) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 141303956119745)) (node (node (lf 106113677910169) (lf 9298113859841822457880) (lf 106113677910169) (lf 106113677910169)) (node (lf 70922862567457) (lf 1153019920025387016) (lf 70922862567457) (lf 70922862567457)) (node (lf 110621361578709332567638062) (lf 120955675049996) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3309873))) (node (node (node (lf 11074117765) (lf 16107044931) (lf 11074117765) (lf 11074117765)) (node (lf 3959808035) (lf 837764099965665320) (lf 3959808035) (lf 3959808035)) (node (lf 14698569875) (lf 990890336124108848) (lf 14698569875) (lf 14698569875)) (node (lf 16443547861) (lf 130852622024736) (lf 16443547861) (lf 16443547861))) (node (node (lf 10182981059645553180690) (lf 102266661453876) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 1466515) (lf 1135009372222488634) (lf 1466515) (lf 1466515)) (node (lf 1135030266232520860) (lf 7305541231908302716936) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445872513899808129212) (lf 9445669823322025230406) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 51129505521677) (lf 9150287705672744402968) (lf 51129505521677) (lf 51129505521677)) (node (lf 11658900736126696767516) (lf 1135033563357347942) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 8120999977) (lf 6493947545257412608012) (lf 8120999977) (lf 8120999977)) (lf 3383707)) (node (node (lf 11208532131) (lf 9372062965723380514840) (lf 11208532131) (lf 11208532131)) (node (lf 141300197728417) (lf 1112510063635562508) (lf 141300197728417) (lf 141300197728417)) (node (lf 7584211053) (lf 8707601877799440515098) (lf 7584211053) (lf 7584211053)) (lf 3350935))) (node (node (node (lf 1122313) (lf 138548666662936) (lf 1122313) (lf 1122313)) (node (lf 846773498580074636) (lf 9297969753449839362088) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6510272597) (lf 1112510067527876678) (lf 6510272597) (lf 6510272597)) (node (lf 1153058410315284664) (lf 108862657576996) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 2214797321) (lf 117660629778496) (lf 2214797321) (lf 2214797321)) (node (lf 1515671) (lf 1135030262943416416) (lf 1515671) (lf 1515671)) (node (lf 141302345474209) (lf 9445426594857286320136) (lf 141302345474209) (lf 141302345474209)) (node (lf 70927023841377) (lf 9445795929609149972560) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 846764701413228684) (lf 954857689203769368) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 139100905971885) (lf 9298276029010826690656) (lf 139100905971885) (lf 139100905971885)) (node (lf 16846282987) (lf 8707583855704349605900) (lf 16846282987) (lf 16846282987)) (lf 3277077)) (node (node (lf 125906229436579) (lf 1080958479038808092) (lf 125906229436579) (lf 125906229436579)) (node (lf 14228717700) (lf 846775146571595802) (lf 14228717700) (lf 14228717700)) (node (lf 8657969201) (lf 8781541976481743814682) (lf 8657969201) (lf 8657969201)) (lf 3178833))) (node (node (node (lf 900812294652502150) (lf 136350046027806) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 16040583343) (lf 8265096200508301541416) (lf 16040583343) (lf 16040583343)) (node (lf 6241869851) (lf 13959618640) (lf 6241869851) (lf 6241869851)) (node (lf 16846119099) (lf 7674737344151785357360) (lf 16846119099) (lf 16846119099))) (node (node (lf 10404368998033204142098) (lf 123159664394326) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12953526453) (lf 1035937877538422836) (lf 12953526453) (lf 12953526453)) (node (lf 7315693667) (lf 8707601867903835865096) (lf 7315693667) (lf 7315693667)) (lf 70926620958785)) (node (node (lf 855771900802187414) (lf 9297969744653746339864) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 8523341871) (lf 806234502379896840) (lf 8523341871) (lf 8523341871)) (node (lf 132507057823917) (lf 8781442889593360089100) (lf 132507057823917) (lf 132507057823917)) (lf 3178789)) (node (node (lf 3154436131) (lf 8265006121918684200988) (lf 3154436131) (lf 3154436131)) (node (lf 114912455614601) (lf 1112492472791433248) (lf 114912455614601) (lf 114912455614601)) (node (lf 1153054011731607728) (lf 6936714450018637217824) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3514795)))) (node (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 92919941079177) (lf 9150620974244193681436) (lf 92919941079177) (lf 92919941079177)) (node (lf 184725470445649) (lf 1112503468176310308) (lf 184725470445649) (lf 184725470445649)) (node (lf 2007157) (lf 8707755003485306273824) (lf 2007157) (lf 2007157))) (node (node (lf 221203) (lf 1638572) (lf 221203) (lf 221203)) (node (lf 132504104607913) (lf 9150666016837537234984) (lf 132504104607913) (lf 132504104607913)) (node (lf 139103322218715) (lf 16577839214) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224719069) (lf 114361826410556) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 33537319477275) (lf 139654620758136) (lf 33537319477275) (lf 33537319477275)) (node (lf 1126003273486450842) (lf 9372026958916594040896) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1108016365720846502) (lf 9445669789237164769288) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 9482770506747171569856)) (node (node (lf 123705863938201) (lf 9298122867041077215256) (lf 123705863938201) (lf 123705863938201)) (node (lf 96718788228421268288241696) (lf 806234502648332300) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 140203907735783) (lf 140746884644876) (lf 140203907735783) (lf 140203907735783)) (lf 3522869))) (node (node (node (lf 1543577607) (lf 11543969816) (lf 1543577607) (lf 1543577607)) (node (lf 163834346553390) (lf 1008900885806055464) (lf 163834346553390) (lf 163834346553390)) (node (lf 696403) (lf 1112518862144634928) (lf 696403) (lf 696403)) (node (lf 1040503) (lf 9445804910420125663264) (lf 1040503) (lf 1040503))) (node (node (lf 10268893331) (lf 125356405981236) (lf 10268893331) (lf 10268893331)) (node (lf 93091568025198314593337380) (lf 1135012670757371968) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510321745) (lf 8707493781512778776584) (lf 6510321745) (lf 6510321745)) (node (lf 115457138711704186634747966) (lf 129755660517446) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 6241624093) (lf 6641584554839210524696) (lf 6241624093) (lf 6241624093)) (node (lf 139101174472891) (lf 9150548947436481200212) (lf 139101174472891) (lf 139101174472891)) (node (lf 1621361843396968488) (lf 8117261023746805940236) (lf 1621361843396968488) (lf 1621361843396968488)) (lf 3260681)) (node (node (lf 1351717) (lf 7084306414808068325404) (lf 1351717) (lf 1351717)) (node (lf 141300197630113) (lf 16577036300) (lf 141300197630113) (lf 141300197630113)) (node (lf 8657969263) (lf 7674638252865355120666) (lf 8657969263) (lf 8657969263)) (lf 3547567))) (node (node (node (lf 1188972292462395396) (lf 98966515908636) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1062952877763625100) (lf 8265006128515753967656) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6510272537) (lf 1062958375723958342) (lf 6510272537) (lf 6510272537)) (node (lf 8389615707) (lf 8707800041680603316260) (lf 8389615707) (lf 8389615707))) (node (node (lf 2214797321) (lf 131954281152576) (lf 2214797321) (lf 2214797321)) (node (lf 1466519) (lf 1144039661221429348) (lf 1466519) (lf 1466519)) (node (lf 140752589652128) (lf 7305631303900850290696) (lf 140752589652128) (lf 140752589652128)) (node (lf 70927023808577) (lf 140752253354076) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 990895282853224588) (lf 1080958478770372632) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 9298023808194401697948) (lf 9150621013826612281444) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13429788193594314408036) (lf 7305649320498383061004) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3195163)) (node (node (lf 125906229469349) (lf 8855220867485170778140) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 936833392875012122) (lf 1630279) (lf 1630279)) (node (lf 132507192107217) (lf 8781587012478017601562) (lf 132507192107217) (lf 132507192107217)) (lf 3293521))) (node (node (node (lf 17985282052) (lf 102265856147496) (lf 17985282052) (lf 17985282052)) (node (lf 62125695688745) (lf 8265105207707556298792) (lf 62125695688745) (lf 62125695688745)) (node (lf 14832853147) (lf 1071971072536854608) (lf 14832853147) (lf 14832853147)) (node (lf 70926889492541) (lf 8781541988576371720240) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 87421711769747) (lf 125359358771296) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953526441) (lf 8265006138411358617658) (lf 12953526441) (lf 12953526441)) (node (lf 7315693605) (lf 96766150443016) (lf 7315693605) (lf 7315693605)) (lf 141304359002337)) (node (node (lf 35736342732825) (lf 9150449835259330035736) (lf 35736342732825) (lf 35736342732825)) (node (lf 17114341567) (lf 1112497968739041288) (lf 17114341567) (lf 17114341567)) (node (lf 1080994218402152620) (lf 8781496932788888633356) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3309861)) (node (node (lf 11745419427) (lf 9298023790048298139676) (lf 11745419427) (lf 11745419427)) (node (lf 745551) (lf 1112503467907874848) (lf 745551) (lf 745551)) (node (lf 2023669) (lf 90170691190816) (lf 2023669) (lf 2023669)) (lf 3178861))))))
set_option maxRecDepth 524288 in
private def p37359 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21c35b819311c5416626c8428a0af110c24c5055804e0172829cd850252374a828c5e3209f0974455504d810e412e045803704b140f60068f16a01b0c3c19b4f2f8f6e1d3a07ecf2f02c240f40b58e9b201a374c3ff88230eba0ffc07e503da07a3a6a824c3ff1f3940f670e900d0726200441287930512098c81e8d0f208f011404a503d9c3a40341c98801104a1db479781612079411640887709fdf3fbc2b150438f260a22812c263204a0a24820c78310461e427f7cfef0ffd40fe41287eaa07b04c481dc0d7030903f6187809f01f940e6105806ea06f13d41ee50358266125a797d0151a1e403440088250f26025c1318f2e88a7192c2295033861e2342818c21900bd40be8058015012540b6266841ea05720147958496a05308641455027897a107a812c40104c6408e187823ea0430a2480fc263012d4076268841ea03704e424b5019804a400280bc4cb083d40560228092a02704d404050118e9e403e3db87e1083d403620085631d7d402e0a88086a013009403f5007883e0a2c802cfd10fbd400e3ec841ea00310047f34fff85ba186428f4ffd80fa1d143a38823104a1d7439d80f7000e017a7fdc153035d3fe613980949fef0ae40f74ff5804a017a70dc4cd1c351d8e40887629fe704a47f8c0810e8a3fbe411875d061e03e27f6c6950d4218727f5c04b07ea0fba7f4c2111e753f9e7ed807e9fcb090c1504fe38d0a05047f0c5631df202027efcfbd0fe10eae1d583bd05d93f7615b82b500413f6e77c85629fb312fc2668e2e9faf038c0384fd5897e365a79cc02504323ce27e9c7250b461c7a7e8c7f50f2d3f3e3f087f308320ffc24a4fcd9f9a3f3c25f8ede9f9f3b4c7e6c4cb09823b1a046c01701193f2e0158fc9825e01f27e3c07300e20c140744fc582de05c41764fc3806a0f627e0c4c7083d3efe01580831df215827dec7f5100d3eee18280ec8b37166c2064fb9819211427bcc647070a3de2365c6470d951afe18382328b1b197431f86d50b1a1afa7dbc2b105f60b2218cc2b306313ed62f184289f6706cc77b4fb190461ce27d7c07f0e8e209439d805c8fab1f542044fad80fe3eae20c8fa98e9e1edc3f0431987060c627d3c74900be3e9640f873c9e9319147a4465b8c8a196a7d1c2ff00dd3e8641288008627030407442af855e03cc189482f855e0c4a416c82f10593e7e0d083c69f3b027c07b4f9b8f821ffa7ccc0f71df61d127cbc42d08a51ef63de87bf10551e76410879c8f5320bc3d44f9583fa148232ac6450ca93e4e2ed85d10b8a3b5232bc6450cad3e4631885750d613d1e1c485ac8f3f0b3c7a387688e6b1cd43cf4f8f8c8e199c3634f8d85620d3417b863505913dee3248f7a9f1715e435b4f898c621ad2166c2b105993e1e15882f705913e162bb81ee9a6b049c69a4f83830e3e063a38f7f904a1db27bec6350d69205e322862f05fa195239bc737102e17f27bdc4e70a413de633986ca8f431cdc3d082ce9eef08142d085229eeb18541764f738c720b2a777c2b31ddd0b2e15882ca9ddf19cc7774f718a92158a7b7c96108c6255a104c1b704111d5e40887568d7711fc08842c785620b1a35bc6bb0c021ada7b6c9bf14aa0cac52c4f6b856619b418f4f698c96031421684509ecf191431589949ecb18c435c8f638c2214427b0c2b306313d6e3228f5a9ebf18cc35c4f0b859e3c2c3dc49b78c8a26da7aec649040213bc28f4a698c020f2e309844881df03bc16b80e6878f0f2c16983c694cb29a452f86dd14c93d6e183862d0cb13d6658b8b550dea2d627abc2d305c208c27aacb1b16d21b645b54f5382a23d4601c80868ffb0c1411943bb8602065c07643a987760ea417647318e621ff27a7c2531e9b00dc0444f4b85fe08cc17083c29e930c0c32d478f80720f62136c26d059e1e3c7a3c8210f493d0e3228f429e8b00e40444f43860e196a7a0c2ff060a06b2542c64b0b361034219867108a20b8c365499d848a022211ac1fd0a4508be11782d5046926561838658931f263c4ca899d08ae269253ec3090cb526de18486589343266c5428a8b08ae29f24cdc99b14fe116453b499b88ba118c53a498f931a266c22c898e931b1174231898c933326dc4d0845913313cfe10284e70a3d3cf631586529e7700b479cc07f1e6f0a1c79ac747104a1e4a799c093012a01cc03880cd070e0c147784f3190461e0a797c219050d0f1617b83c49e5b1d2c795c8110fdd3c9e2a78f27003206f4290850d0b560f742be86710c663ca6217861c9e4f08040ff85ac9e4b18c430e4f238052085402f478b8e621e2a790c54f08193c7e2f684288eff1fd43bf4f1d8bbe153c2bf4785904a1e1277bc02d1dee01fa78dc20f1e33010c02f4f178a9609a411e46578c52195a78ac3050459206641488188f83208c3e04f138ef23c46412873a9e1f16f42b04f0d8a921582785c82f0f413c2611280729e0f035c0c34f058f06208c3a24f038bbe109a780c51515853bfe1c586ff8cce1bfa77ec0e105d93bee411875c9df3201c3fa874c9def071c77ac7490ef7207c3bd4ef389fe158237fc6470dfe1b2a778c64903fa0bb2777c385064107861c28673063907460e881e100413bb67768b630a6a2a62776c5270a562a7a59ec1fd0a3d2646231846908ba264459e8eeb818a1142774c05307e1076e0e681db0041) (ReplayFast.packedGroup 6 0x132458a5021800a08f27f8d0650ac520461c98288830b039c20781851d3d1fbe33e8563100a20443f784c1092d3fbe3a388250e7640c225ac68520bd06160c280e7081e09ec25a8fef1fe205ac6ed8775025a3b1a7f7c185096a039c207827b08020ffc7f8816102d63b3c6ed87751d8e1a147f74ff1830a12d4073840f205e024c04b801504c641c42008ecf1d8e376c342906e896b0614073840f096a05840b58ddb1b1e04a41ff8ff0896b039c2079021096943de09d813f1b19408609d8d8e8f331edc3cc500f8356069c18083c2896b4054073840f1a3212d480780e6a0270054810500f881e363c040900f0e9912d60738185081e405425a840120251d5601280810e8e209439d87b2896b103c68c8395071a103c6c78ecf1da6406401284d7010219e419487450e92208c40f875d0eaa43dc6ed814708fe12d435d81a90876026c06880b4a1ef0ffc85850f588263b42879c42d0c390616073840f030a3a7a839c15b010d40ae81585628f67086478c476b843241ca0c2c0e7081e10041ff876b1d8e3b3c713868502720e4c2b18801100a2094408876d0f261ecc3f78339093243cc0b08184a1e70e4c80a90291a3127d64fa80fa830b02bc0c250ef84160a1286ac30f1bc1415600e81eca04300740f450139d8e363c7f18ece8ed740843b584e2940f037c42349f5801a09023b5c0e72042404c2078e270262103c713839318f2104c76884bd04f641540b08a070ed611ec250849d089e27ec4f989f50e2611644fe4a078e321c5c1be83c105ae0c040bb84550296281c49a846114411dae25e8e2701b606246ed814b13f624a420680ef0b3a411a0c4d04901b61d743b58188a0ab0e4c20790151a32010c06f818f0ee2204439f9054a02712f480950c1823e34f2809c40f1b1e389c09a839320261d343a387f5104a1e5c3b682890316426e13190c08b4f169c20650258cfe158c40387f50e9a4352810c0e7081e4084767500da0921d7441187af2019408607390250802158c40088250f261db42078e2702620e4c810816105120614131904701be3462810c3932041404e2078d8f2026389a812c67901ce103c71390ef072631e463a84131da2426c0b090bf08fe376c81290472102346284dc40f072631e463a84131da2426c85f50f189ea1582877c119023e12dc23f8ddaa13711fc84d8ddaa1db204439f50eb88861252874c1db00dd439e0608fc6a1cb0e6c469c8df0842234a871c0df2151438606d80270169039e0738e9aa1bf125486ed03f0fb1436e27a843b07b9436640088250fb111ae225846aa1af0a243c988250e8e435609d8080a1a7037c42988df20970c0407ec3c105c603aa073c0fd01ce412a868c0b5219f1cec3a9c8250ea5433606f80628e7b207c39e90a8a197009403f82191e721d1c1318825012a1cec01e805ea0a70fe47e14e2385c60f02073d05301ce03f413d90cb09aa134c1e38e23219a387a711c4d309aa19fc71190cd81b60e4c01c808709560f5c21083f901de25f2865d05301ce10947a983f91c3a343c1c980dd0432018e01380630516432639e881f0f29431e22384452145431604180dd0e923e9403150c380760f72860c161012d42fe2588447217b111485250bb81b6061285cc0db016942de390871b06060f0285ac2191ff942ce40f8754a163027c07d50af83f209e2856c21921570374854c02700c54286159831a81cf039c75843bb926a0eec4fd508181ae41240c2875d0ed7208c3b540e781fa039c825ceb90d0a3afa807c7f50f2e40a2073d08104f6039c3bac1512096402a073d08101fa19e470e8ebf01ce05848078dd3029611fc25b84bd0eea04c484a509d808a00c4039500f8726047c84e4775a01e1dd284ed0490eba208c3c8876b0516061410580d101ae428468740e79c3a423480a8d0f213a374c0a5847f0222006c0518099081a039c2ce813101ae24d2853c7e1213f1edc3ba509d823e4054687839308020ffc04f80d7004e427c40f875501660ae419682bd01f6395c3ae803710461ffc3c8856105120a2c27a8263041642740f7509f8ec2427a852d0a308193e5e3258f96a147155c2aa861ca1430114018806ea137409404b508181fa414c84d84012101426e6c386851b0542561c9818aa0a703f484a8d851d7e19fc76184d7213611fc8298dd301021d14411875d213f0ffc04f830f01f5427600e8098a13719e41ff84b7096204640a3843b0102374c015809f0e8a1d24411881f0eba1d5407d832d0175426600a801d04ba07b284bc263047d425670e8d850726404c09a874d0e8e1fd441287970eda0a241318095012e01140b0903b1a1d424e0b0818aa1230f1c12e889ca11f09744e7508d9d62422e2088ec0a113097455d508784d20a22842c09f0165420e26a84249e23017c7888800a1033afc7f18eb8a0ff0fe4212507d8b3a103283dc25d1ec22ad283cc4a7081941de31486b88cdb19b418d50758062021a839c0d700b541c60a18086a0df408c83185628f6320943d8506d94ba0c9452b506b80c23ec67d88782a0d30c041e05067861e408c19b878310461eba7d1cfa3035d41961ff87ff100e208c3fa875d0e9a03dc0018082a047100481150639e621ffa830c7670ac61edc404505f8ac6415e40288110fde415a82ec4d91f69416e36883950512098c04a80152016)) (q (ReplayFast.packedGroup 6 0x13c13a8094a05f1734767502b8c621ae2814c42f0909408e0b982ec9fc711ec30e4f7f801a03ea6d3d0f52119237620785d31d7d235e46b81352181235e6a881291b4d201e11f87ef8f161d923d3c2cf0f7e1e9a3f5c72120ee1c8a3afc8250ebd1dc687687708eeb3dfc3f547558eda063a0bec25d03e5039e0be818501ce104c13d875502323a9c8268d7d0eea1fbc09e8ea08fdf135421481231b9a05ac23f905e8eeb04bc70a475582fa0614073841308020ffc7528ea70eaa3a843ba905d0fde3aa23bacea11d4a10041ff8775097a235c2f1842707f238544698d088eeb38547508ea504f610a42f186b71d520f1c46e47558eaa09ec82687751c2a201c2698f9f21ca3aa2403c4131d4e10a42f18ea9073610947f1804301ae009c86490288eab104c7538755100d235e754867d2055201e7508ea51afa09ec20080810e9a1fd440385630cfa414475447559afa235c84183f90eaa3422806c73b1fe320943a348d79afa104c753827b1c2a02043a388250eda3fc425e84d31d520f1c1cd909311ad3fc60408747104a1cec21282851fc70fe46844abb91061e3c550c1dd045d23761cd84c90cfa2c52469c0df01de214a400c0271e3112d60139104863700ec1ec4285804a1eca0f0c2b303c105f60be818501ce104c13d8285023212d4400904d063605ac4698d9b025237aa469c16b11a6025402288dd024a350246ec12919a237bc33f901891a705ac131813b0802367c6a0867f20dd0c6e08c8097012609dc00d900f09aa1d7408781110566120c18d4801823204ec6ce8087002a0494049816b1bd912d682e84b48f07006c049475d8eba365c0968d408ebb04a40a08de2896b046409d8f511b390a160c2817d01ce104c13d84b511ba0a1476d875d209a41740a18ee51bd60e543408783012e0584806478384c6419a3aecedb04f6417435b8ee50d0209744574285882612d446e827b08022a84826814320ba234c2b187ff1002208c412875d0f061e4c1428045202a00c482381610322098c55d806f072a43ba142d05d04f641340a18285012e058482d8aba95cb19c43654abba09237ba142c26315760e5414282192046334255dd0231bdd2a8620984b511ba09ec7f18045202a02540b0817102d6097482e86b71576168c572867f154206544ed4ae588023b7c6cf8def0d0a3fc255dc25d20f6275c572819306522aea7fec6850ac53f8e20984b511ba3ff47f18d21205e34b27f1cfe31b2e367c817c4c122053f8e20090191fc619fc76f4ffd8bc609ec82748dd84f613543ba90830852178c46e8d9b1dca0e5456b83f91a512b5e0128219154b01fc79a828a91bb420c1fc84d50852178c13d8775080223740b0816b154a32f46968cd10cfe3fc2552caa5072a19fc80c900d1a812a961ff8d9f1bde009485a48dd84f61dd404b905f04c609dc2d1825d201e129c55088dd1a592a8613d83950cfe2afc5758ad707861b741818ae691bb3ce46cf44b588020ffc77188dd096a3b7246ed08311ba05840b58ded22120ffc10c8f531b3a2a360128ffc91bb405404b902f1a56098c79c8d9c87c32a8454686dd1549062622180b482fb05f413d818902320f8409a8139209a365a1f0c1191c5e05048268d54831305f40c280e7082609ec0c4839307c23b8c46e84df0bc6109c1fc827b21a634a246ecedb0852178c1e386b720623b921f0c18501ce104c0be8189072609ec1f084bd22063b7481d83c70d6e237281dc5e3084e0fe413d90d31a410f860c4827b07c20f1c35b839321fa23761c990ff1dbd0f8621485e307c23b72469c67f0d0a3b7a3cbc6c504ee16ba1f0c4c3220506267178e371c6a440c25e84290bc6130471c417d82fa04c413d817d0232413409d8d5482fb0614073817d082609ec26983c703120f84826814b095a128446984bd11ba440482f816120fa411c3cb87f50ee6425246ece3920c20e5433f816120be2c721f0c27b09a60f1c1f088d391a638d21f0c27b09a60f1c46983e091af4194250908e87c310046aa8e390cfe158c80c87ff100e339441187f5008a1e0c3a680950106098c810418991a638da0bec0e708260614840827b20fe41340a584290bc60f1c0be816107c238d46f58ee50726133c0c443e182c2178c830839307c2411c3cb88d70fea1dcc81d43e18bc60584830839304ee16840bb80cd07c1235e3cb87f50eca412466843e191ba0f8446b5061880236ac71c90490cfe41820bec27b0852178c1e3904d0296025c13182770b3a16847b0840d08f6129c0be8e351bd621ce1c990fa82fb42441c9887311b22374471817d07c219fc42388d719463baa848cdab1c720e5433f9066863b0acc1c1831c8f2f0e4c20088070f2e158c33f9106a0ff039c0c28413210241fc1c9827b0852178c8485107a05234b283fcd55217641fc67250bb80863fbe0128fef00fd420613d8e37072642ec6ce8425220e05848408ded02964132840d08122130fe46955107a02a025c0498d2b04c600f406b802705124326864805ca1770e4c040874d0e8e1fd441287970e761db488381612175441e1448263202a0264695803d004a441606f805ca0631a04818510388020ffc342902a91a70e4c46951018726237a87fc67f11c543f634288e2a1f70c3c46350f991ca236436e88e0a113132424b5065a112417e83e8096a063) (q (ReplayFast.packedGroup 6 0x33422a4f0f8a8e3c3a904d205092911ae23583f09027024c4098094a40f10e430e52058eb61fca901c27504ee0bb2900c7450f821d343c5908f00123c5a7ccc0451f31204e1c388129e1300cc0228f08a3ff10d422951fd82c2024a8fdc263012947e60b0881aa3ef47bc0f951f582ea47ce20681150cea42828f8c215215247be39d91ed9fe23cca8f5c161013147a62db8560a38b00948e281f2a3cf075c01051e585a605da8b6c12f22da44128f1c54b04794786026804f05d9477e01d8483090243241ee508f8826423a811c175204547761238018a3b7139448351d9803a07ba85cc4432171475e02a82eca3ab03bc41d51d3813e02d28e8c09b022d473e25c8115239b0e0c33651cb8a1a44e28e4c2151e31471e17d80eca38b1cec8e1cff11f9547067d29104a37f094c01b8084a37b093404551bb80fa46e63ab874aa36f42cc3b051b58c5e0b22593c515164d46ce8188fc5202946c626b84b6a35f144c1f851ad882614541f151ab8aa646a62a8861ca34f18e416651a58a2616b28d1c6790925468601a850d048e08941ee801903da18ec00e806f01c60b228cfc47f0819467609e9158a3373f8c30e91998aa610328cbc54b0f4946562bf85830d4617da8c9c61708a146467bd85aca31f08bc441518d803e07b28c5c50d0635462617e82c8a30f083c8c2d009201a3fd28c1c21923034504804517d8432170c8be517f82d602622b7c56f081945f606e90a90e823f441348286a2f7120430e51799fe240228bbd00d00fd45d63548fe3081945ce1c0866ca2e305848b7c1231f3940be0218025027a40ba8b6d00d00f944e62a78247227145ae8069008a26700ec8995121806a44828b4c2690826152c2e1851522cf1654406880f0f0a1f1478b916580120afa8b1c045032205c40b79161903a01ba8afc69d0c394576351857ca2b70fd42868fc2a2b300b40d980831e0a3c5a880c04b006a0fd488051578e2a416a8aac20f01ba01828a9c2f922a318ec164514f849a3d128a6c03b0a1a0f728a5c2b9017519ce39287230cce1b3a1c2c3850ce61b3a8a4c4e70a3d451e1318286a28b08bc43d51438126013417651418e9244fe7d290aaa27b10b4228513b8a9e44e62f0857ea26f00c404451358c763eda899c50d20dd44c623b80fa9dfb038c77e512f9e5e01f2896c7270ec203d2895c7491f4a3c62894c5090b0618cc1ee51278c661ad2892c7c10e71448e21880a8a2430fd40258070a23f1e2c11e511d813e049c07b431d8cee0c7288dc0c70196008288cc6790ac9445e0a8808aa22b082c14351138cfa17442b35111836608f2055c0ab0385443e38a873900bd443631b8510a21700bc0e590db017544260258020a20f19f42e88562a2030f5c0388f6907d91cbe2a481b30e5e1f5287fc7d30fd943ee87d823ca1fb011c03750fb8f1a1f52785c6cf0e391eee1798f0a8f571eac3dd50f580a2098c04c50ef836e0082876c3bf0bca0aa2872c56321a7101c24b50c98a0e143c30e4f0b9e160e7a846c03500964232849cefb08ee424c07b50c1827a020285acefb08ee03ec849c00f0e59424623b90b0a11f145415f508b857e3ffe2ca87f50f8d3e66019822500dd3cce012807c9b4f01447fc498d84e6025a414c051013120967f88823805601fa410c673070a428240fc25d10b92076110822905d9206e0288092901700ec0f647fb801208f23fbc0451e651f9e0158f988fcb103c20d46c188d2263228bc6410a2d0f9e31f86c087c70f341f142bf879a0f9a156c2ad057d0f961e683e48cdb0acc33647cf9b4e1efe207908a8f5b1efc3d647b790421f3a167c821059d1cbe3db872e8f6b1edc3da478d8f6e1e323c0c7b70f011d9e3db87668eb71edc3ad47a5904a1e92394c8250e511de6412877888f31fdc23c47ab90521eaa393c81f0e4d1f8e40f87fa8fa7207c3f147c5903e1f12396c8230e591c5641187148fa3208c40545fd903a17f23e7c81b0bf911e63f384788f9b1f9423c44098fa210223e5c7cf08111e963e684088e671f4c204472d8f961022167c7a5059d004e39680128e531ca4009472f8e66004a395c72f00251c9e39580128e2b1c9c009458d8e2a3d221bbc3770b193e563248f949f7310d47dc4f778c923dda53ec64514f93cf63228f3c932b19144ca4f3f8c923cfa11ac64904691b1e32386c686430acc190431f85660c7a367c6470d9d1b2632386c88cb3191432c46538c8a194a366c6470d9902a615b80a885930ac416445218c921482292c6490a491476324851c967b192459e451f8c92147a291c6490a4506f615a81bc9dd7192c775444f8c96113a228c64b08a1115632584548c1f183c7ff4f998246027c7cc8082a11b0fd403945438c9e150a840c03b088e41fe28783dc9fc711f47f1507d8c9e245a83dc16b202941de1378208902709bc17647f58fea204a837c3fb07b1419e27a90658a923efa830c16b0f071e0c35d4747904a1d1c03f4047808e0124176505b8e8a020a828c5150a7501e60138078a09f054483a504d81ba1f8402e87438f6e1d0a3a7c74f0f6e1f8420d5049895e42fa81dc7d91fe201f2817c07d0e8e209439d807981ba017203bc077002a01e246ec4d3085120660218ff48f47037c261818e83e7010c88241eb859e17f440c87a2803307cc00c81ea81cf039c46e902ea063) (ReplayFast.packedGroup 6 0x7aa995c03907b91e8602087a095972b542338acaa653133c71a5327899e063a991d0450fbb1f7420c4fab9f5601f2990d27d2151476602883ec9f5f0b8c16980ec9d5b21bc435853710b5219e437886508b2219a738c01523b138f620885c70835368e0128fae917721bc231886890e7103c318c4cd083102b600f81ee80db476403740698c6a18c4034862900da21f44618537117d01b634f86a90d5a3ab415e90811ce101a635686a90d3e18d431986310c0201a46d1806d00620f72036cead1a6201b471e8151010e4c8c01b8e71057a22ec056884280db009c756813101ae01b439d8ff10ea621ca6d1c6ad0d3e1aa46d193271a620094756813b00fa1d247d29320a64f18cc3189325806a0f72991c83b10be02bc432532181ba01b274bc73d0e9101b610590a880d31aa434f80691a62034410586ad1d5a18cc31890a90e763fc403648739d5a01f46d19321057a39c44ce80371d2e021c0a8814b1c7a0f1c6f9831f10e54c8642f80b30296027c6f9406d87ba008c01c8da30276020a034c6330c6201b403483daa63f12a431986b0a63b0e2c366531b82aa021298cc06d07f52cfe22886c0955343248614aa7954e2aa44e58325139d2aa6553832706562aa2538cb3f14e214b45364ab188a20fc2553c9cd154e0cc45584ab782a60d82557d319157e2abc1928ab6a6334c64558832d15514c661948333154d4c5e10c8215182d4c5606180bf00414c4e2d083eea623222c29c890ca61f054c35384baa61b084415e81caa617177495f530981920082983c1ef0c060b22595c51907e12ca620586490c8e16ca592c63b0595228e45288a308ba22b24c0c981164a260c22e898a964b118422f8b2a93032c944c08469165127be168865893cb286c4f2832d13dd4c1610c821119ed15764b1895f0aba2572981c5dd0af949b639a882a968f14c450e4b438f52209a59fc5390a5e2cd259dc40b1663192432385aa965f014c1f7498f851206147e8926c8d83263c3608b2f08be116c5a14b2f967e11945a346c188ce1b042308b3a94d729ac5988b2f0a6e2ce2598c5350a722cc2535ca6f14e214cc53553018bb21f9297fc5e308454bf622192f6a5f7151c208872ca5f316f42b152f7827a4bd68608f2d09294bce1c38278a5e312fc20c52ef823a0202976c07100e607e478a52eb80624892974c15525cf092404552e5860a08c27edcfdb01054b8e0a386ba8fef00d43fb511d88ee4472970c16b01254b7e048826f1df94b767d4841ca5b7152412052d988321f6496bcff121811b1e36686c705a6180432a52d58b424b4e102851e8cd700847ee81ff05d919a6334866b08194b4600a801d03e14b3e13b92cd82e2025a965c269047d4b267b38f5b07b51c8e39187210c522652934c02d09fe49a2963c4d508514b160288094a5874b0c5388a6d0a5229aa961d2c30a6e14c459652c3966a14ac59852c18ba61f9295fc54f0b01199e33386caa57b00b403f52bb8bc216b295cc4110b82106a95bc4ff1ded4a061e69280a56b145495852b380864abe84785c1255d4ac629e87310f8d4abe93b87e4a55b0e2c36752ab8cf212c2954c54f0af9473e8e78110a54f102c2bf52a5809a0ea28e1d1c30fb14a8e7978fcea543009409b807ca53f009c94ec40f253713340f9927d08314a6623f8114a52f3e9403c5295808601e2949c12b08ee12528d4c5850afe19a48d452179f1a00628abc1b322ad19b6169866c87cb00ac091809f00fa1d143a487c121660f9490b845f01693fde30b855881733fdc05c405d9fe201743ec8418a52312c4947c5530aa2111c946c4450c39017602187450e921f047d2805ca51706cc394504d804e4132944c0dd0169017602e845f07c91cbe04f84770e5d4a1e2638418a50b172c941c54909fe158493987818f02202293fc5cb24fd4a0684785470f9549fe01491c90fca49f63a187e0a4b715242e58043081e1f943ec87d70fb63e843e08fa50ac2496c15f516d804a45b293dc6a30961477628691dca4f31d343a2877f0f820afc2978527038d49ce0d981c68e8f103c01292670e8e49ca93bc7c50fb546462a785e104e640c48c8857ea4e7010c39d87c324e549d686e849aa4bf3fe4027925ea4e70afc2978818a4e31524937c56121b21f92936c7df083549ae01292698ac23be403f5267804a49963f292639f5201fa930c4770f49497e4c682731f8a0ee411182a0a383009c8e0525d8836209641287d8a4b714ac78c525989ce0fba92bc7851e2d495617d80e8a4a7153c2d752519f6242a2927c3d707da49362228450a4870854921524b8012017a924c0072209491e13191eaa48b0fec3c75243805213fc8e492419e26071a1b7c36f04d9465e2099196a47f001c02d523d89d648ee0ff81bca473152439647cb8f8a1f2a91bc5490f4948d680a8387208d48ce2a4823ca39b04548e68110a46300c4913522f801a08f2916c67d0992126a915c2e704f147d68fa86baa45302d4003805ca44f052c0435225849a0222911c4f103791dc63b88186a44329a42ac521f8906120490e479f8f3e059a90ec5030a12187290dc043004e423c89291048fef012c3fb5219845e20f2873d0e700e1485e22b83e4a42b0fec1eb521382963d42908c7630025267601c899ca41f080427781bca41b18ac28847f787ea0fb43fb83eea417)))) (q (q (ReplayFast.packedGroup 6 0x52ce296890ea96304d40a08e24a95f0ecc1b254ad88161602a55c04f102552a6028881b02de204aa53c6490c9601441f854a582d6044aa51d4a3025205046f354a39b9e04ac7514e13827a04ec70954a184e205c4048549f88ee3342a4ec4111db9526e208840f1a2552662078d0e819709cc967854f0bc216bc06582a70c2a0efc365549784961abc2c254958822103c7105493898a38e2a48c24b2799478e0d991e2a91f15f420584b0a91b10442e08416a9170064968829501295226021908ea90f11dc6ed5485856e0acc08a548389a23b7aa40d1bb017541860a39060a8ff089c037517b890645eaa3ec40b0b0551ee327846ea8f318d416452dda5ba01f2a3bc5151ffd51968e192b8a2873f148a140cb84e6153ca328ff90b5e0a94153809701960e2c17f8ef0a8eb192c06682eca8e70d740808364a8e31a94333546fa85e070aa36c2a5054e0bfc118546b875a0aaaa34c4db03550db636b836ca16b04b485a530d805e4c328abc02d22ad3bd67c78ef485eb1bac17a44038022100a9a7c025269d519e2f788dca8cb09cc95d466589e251421b9c3730cc9518e3168658a61f135c9875091824e4242a30c34b1f0d517e01c83d6964b0bec59240c5818a3e5a7dcc64b1f7151762a582409243247c47286eb1241516e1d982aaa8b30b2400c545788fe051c25b545587360a22a29c6af2889514633a85589e8f3d1c2d553e780664f9aa27c4e7167951362e5841aa8971d344114fc387ea3f0aa24c4ff0391511e23e921ca88b11fc0a684b8a887095404454418fe63cbc86050e787f200d4873543fa02a4bcc823543da75e50ee7d493c4a87314544895437899a470c9ad5399899a4e62a1ac4cd26b550ce0ad8f50a86309647a2542f8ef61e1a236c49f0819112e225846ca85b0e0c8f9539ba7361d22a15d22b02ed47d60a5847f010e005c8fa542984a6160aa13cfcf0e861d6c91451d38236474aa01c0292805509602b83faa847213c23088f6a84318b4329541f84d249cc143941d8ef61e52a0dc445093a4292a0cc4f51e1d505e20885bb083550562089376a8273ce4a08c2632589503e00a8094a81b01441f7540b8bce109aa04d17705094ade10a92b6a80f1cfc03054058b5a16c41c585570d95500e10a9284a803035c077883ca7ff4a5c3a447dd9e561f729fed27d21554fee01380dd24514a8e25f90c1027a110c95153f987e6109a9fbc5ed084d4fd68bb90aaa7e7140c8cd53f1806a0fd41eb53ef87e6108a18ec10d06394fb678981c2a7d710ec97b53e9885a113a038c045202a00d41fc8425033201c28f4c54723d14ade0d992b6a257172c3f250efa25601fa7bcc05521dd3bd63668f7906fe0d823dec6610d150e7e77a927285eb0bd431083290cc20e7c3de8688a7cf08940f653e58c52194a9f1c661105d4f861c486cc87cf19741f353df87020c82397c02f0e5d0db632e836d0f3620b41f34f7f9e623bec11f823b080e3dfa9eec6a7096d199633283e6a7b70be431c81df05954f661aa825ca7af18bc17e8658a7ab06cc0e153d38bce4b1a7c3c63b1f0d4f462f586a50b014f3e1c08f60a79b1abc2c0441d897a107207ec301033a03f29e5c5c7083d4f2632789048fdf18b44db40fb88ee0c3c07d87ef25954f1e1a783c6a78b04dc04053c38a9616529e0c28705e20a229dfc15527514ef60a08080a77712fc20e53b983663c5a356c6ad0c394ede08e807c8f4300fc3d053b580a200829d9c9b7035d4ea601b93a8a7631d7c88e53af898e10729d6c037049e02229d5c0ef108d4d3623b830f01f600349a647a3872604e43d153a9849e02129d3c1331e0d4b2e2a592caa74b00f48fd53a39f4a1f6c81653a1a4fa107a9bac04326ea1f929cfc2fb058d4e763ed939b9f4a438a9c5c4cd27154e6606d8186a72f152c0d98595102a08f29cac273208d4e4e02290750322024285ac30f0a9642d29c8c09f0ea61d7c3d880b301ea05ec19a538f88ee03ea9c6d0dd092d4e2e8e1841ea71318bc7db5387802a021282ac01520a94e1600e8f5d07dd472601491c8a707104c9a24fff88263ffc9a2538196321b945a648158f1a20521fbc3f700960fba9bfc42112094df6273851ca6f7018486780b2a6f344940305377a4c6106a9bad27d00bd3fd620d927d1fe94dce3f291c1a3821f6a7fdc015011108a60218f19224a423a110c045045208847e280909e6f3cdc040440587663fea201c403001e101407d830f0eca4dc63c58240a6df053c124808481f70c3c09680fa82d3028c0b48110a6db0be4163536b829e02129b4c4971e5a02029b3c50b0a0a18729b2d2dd21814d8e0ca881aa6c31a142a38fdaa6bf0bec075535d882216ec20e535b8bb2107a9acc41108354d5e2a78ae508190b160f6801903720b1430e53558a920c3c20487330ec61e2c07d800d25b54d4e12a808aa6a30e4c14550e7808a439c80a534f826a020a9a6cefb1e6203e484d823aa697174c2a49349883a43642b0534787e60f529a2c043057d4c9e1cd9326a687140c2848fe309614d062678982a3ef009409b91f6a67f10b499ec0cd08a14cee0b5881aa6730fcc1eb4fc7818a3f1a99bc497225e1fca99ac0a708714cce3198448a643133406f9321083d4cc63528584a65f0eb411182aaa65b176479c51d780a6475a188c02b00fa3ea43f241eb8622) (ReplayFast.packedGroup 6 0x13ac22483dcabbb439caee561b8c9e2d42b0cc7f71b01585e3fb8e529f533ea495c561589c638e432784cb169958362308850abbb01143fb95dd08225854b068d5f0b82025428a82630a96581eb038594ac1b5854aee8045012a1fdc9ca826304de148cb068d4f0a964444266878b0fbe5232b06c5c12c195856aee84110b824972b09d46b00fd57766c78045012a57743fb8e531bf65846097802b04c6020cb01c54b0e9a1d143c587c12c055776aee9046ac1f08d4291806f05aa0c4aaeece2704c65772b06c5152c17244c14888a8ac1314d40e15607901a203c3c287c52c07580c11e56058056559ab01c009211d5326022809504c613fc2db854729921582b00c43b2649285e27f8a4093cf285c4e381c113cd57fe30986b2a7273bf41379392abfb00bc09882bd01654b7e1d98045294205ac96f9574abf706cca2e55f9808a528477e826f2bd956e615e81c8a8d73fc4adc51c3849651aa318d1c30c61436686c956e844300c416f82eb04420a3404455f797362e6417655f58a2a57ce32785bf16c557c63ab877cabdf10446ce4ad9a7b60d72520cad9148214c456e55998246372a653cca5194e0bb2abac16b2b312ac630d860f156101ae0359574abdb011404881970551578612595e0abd71fd42c855e9818205daaf3c12f2bcb17041884e738b82175473955e3822e04440a290a0abc317acad755698d5e55a2aefc5470b6e3efaaeecfcb2bb73c148f155d98d4e55a2356c69b0d590cf608b8111067a0d0c1555483898e520a509c4c91d8d28464fb8a110db2284a7bac6091ee9575e35995d58c061562ae9c47f02ad574618080e8ab9f2fbc09b8c2094e329c459c8b330a6229baae6c13b02463322ae5c407048151ee265947aab931304a3d55c79fca0876111821d05d9571623b8498840719ac10182ec80b3070c00380590165570e097813b19b9570618795bf87fe10044fa55bd861a517202ec40f00b94cc61259330ab77102c25c55b98fb218c2adbc6a706c956d63578582ab670c2407455b1a72a3b02ad7c3b5055556b617582d901d156ae15882b503d156a610a9272ab4f0ea4154554f8562553aad2cf8100f9568e18792db001a03d2ad0c70b102d567e8e19416867319fc1cb8338ab3b133467446bd8d7a43e436f86e5120950bea179272a9ff17fc304864729fd566e0b58116ab3305140d247238ab21032339c6730e46265430086ceab2f121420655958b6e51da7fac20b1fe9540633f95009fcb0ecc7f244098812564e7958498ab23184c358558f8a8e16e42af558d89aa12daac5c13b1d3d562632385b0ab0f10842f8558582c203d2ac1c2b105660d6aac0c407092555fe2dc85472afb19fc7f355018b725402abdd0092af31d347de8f70aaef3e84ab855759fba3bf2ab9c1af018206aaab8c5470b76158aab7c5470b7615829b0c14126c155b618781291efe416aab5c2d501d5422633e90888c7f18fc3208590aad311fc0a684b698af529c62b55678b765052a95c04528fe00cca5394bd2a553a5e1078e97257902e600681b101715596022947f2365531e0a394c6a94b051c23f94a4aac704f433e8fdaaac30864114555f8736063aaaec1b90041556e16082ecaab314dc50b5557840a148aaaac47f022d554e160830aaa7b1044a9e555182a612eaaa7c2f705d9553601b936aaa9701441f79549a58a08149795071aa7241c2aa3c0dd024e02d2aa2c30f2595550e186867906bd550663c8c751f8954fe187868111a154f62a38594aa77096488b5539802a4b82a9bc30f10c154d686c8416a6d7093c9b55533a0624b3c15882f7228554c63428566a1f709a42a581b321f54b8e0b592e2aa5f18e4164552da26a0b2431a84baaa574b1440d81711f8a19ac10295299f720fc2a3fc03301c651fa9aac47726a942161bd8278823f047c06b82bd2109549e1ca8e2caa4b1a143ba55238a8e104c39655218e320f1a843cfd1210d547e1c994cb81b6532aa8ec37f0d99546e23b9236aa33098c919534d825a4d32a8bc40d2a2b19d418f55138a360fc2a88c1252161492e92581c2aa1f0af40e1550d8ba64d42a85c1b909e554261c99086aa0f082c0f7417f82fe271aa82c11f031d47ae01e91eaaa0712fc20f55018a8e158a872c68502724392a7fc6b90e3953f61aa81eea4570b8c9154807900e03d2a7dc2b1056a07baa7cc4c71d1153de0aa8258a9eb1704a1c54f3883653c68028286a8ab176ca2a54ef85ce0b5407454ed8a2a5312a75c227043e0bb2a74c26329c5539e27a8f0ca9cb03041764109818e0422a71c549222153863ef87f52989537e23b812d26a953761c08278a98b152ca6250f582c243d2a6dc38906f61c7aa6ccfbd0a92535c7864f9d82363e72a6bc78b0efe49cc13f9110a9a311dca6854d58a9249cca69c7810ac91dd60c787750935165e13485968f6b1ed4404514ba29607c2a68c1210929533e06080a30d75424e9d790930fad53360a48258a99704c40c754c9a0c644423c8c393023e0c3c1448f7f0f21531e23f8112a5e7206c97992c4a98b09a42ca54c382c220a2084c383021205daa60c39b051552fe09a818aa97b01140198fdca97709c404b837d054d36a6091812f027a36a28f3c1e723cd463600b918ca9730ac415a81f0a96b5214a5a8114a96f045c15b94b5814e46aa485c90b121a)) (q (ReplayFast.packedGroup 6 0x4aaa8b2d5e722c947461ef9132a35b19e424d51a1804a4a6a8b2ceab07be01ac95991332c0a339a8b1c6a3291d3aae0358eab22c637ec67891c51ac1458e209806b256633643188cb0a2c311eca23515780ba01fa2c5c58b23c53aae3da8eaa9fcb048c04f9156841b04c415e867f04193c2601480df04253aae64f8f091d553e6e18382309d5701ac7558caf2546338a755cfe507be01ac0778eab1976131c06d83fb0b82260c4c485eb09c93aae2098eaa9e13327c8b0806b195e3f941ef858701de036c7cd806b195e036c0778fe507be32d415e83fb1e11458664f95e7225f01ac6725077aba612ea81dc4bf26c93f967f2806b19793f96209806b1fca18c46734fe5805a104c2dd93769f37092c1fd8515130e4df428e85512b693e66186816123a13c264b682cd0a1218ec1ea4c9f80d6346244cc899273e20fa3dac0290f6930262f78428980b0c3cafd4ab78086203e20992808f6b08541144715a25e2022280c67d2b1d13ee28a85b7042a13fc19cd2b1270509ae12481490115084e021821526f2423a106c3390f6a159a0f5d08f1f361582050c2bd036600bc3ac87510efe1e2c38a81c90386538ca2e80a1013a13ec280820d042609ac0f547c5827e197e342849a844313a42ac40e18c6a0b32035d39501c2327c07082211e1201ac1fa95b08627172c9c5406b81c208849ca899d1b3a0c4c03580e1272a21cc71b431381c24e546a28ed081c30384a538c5b01c2197c64d8221044a0c4c070860d0c1217fc172914d048e14348d08449231a0ecc35792e306422ada32fc22101c226745df80450cbe16ec20a855b044208941898f9901c2191c32293950a2a11e413180912bda05ac0cc81970be21c7c33c8f710ffe20243e08f2f211e0004041812317d1197e11080e11e120fe463c44798a8e104c2ca880d101e1e143e2916524650386189806b84423e64070952b008a51fca50822500663c249ca806b20ee09bc0db937d0a3a3f9498343138442267478483f5062636141108f0907ea11e402280950b821454b05447986263514110899d1b1d113613190468627088478483f5062611e470e4313862608847cc822500664e5422684790a2a105471a914d048e14348ee81ed27ae44d47ae95e12c2917f68d595b488f35194189444da0760c4c1108f99272a16ec068802b089a36ac04f812320ca020c27a87492166580405a444d980a30242ad841501e2113408c813b027a38548b08e2e889b00ac28a85bb0a8e0f34208906501063f6c27b84fd0e8a3fc43e092fb0fb20f8c32f948d089a17f425f8478a2c3533c12180e9265e0c0417d95b70be140eeacf831384423c2418983f51a8a3ac2189cd451c4e58448234221a72a08841898c9e9d5751ac95e4e178e6215023f1c16b01510c4e11094a718b60c4c20885150b82411c3f282630fc50c4e1108c790442182c2ff83f920a64fdc2884221808a27941108313272a1fdc76042218442351603890e684430c4c81d8d45272a367402294a10441351681d8313272a39b48b091ad081e4e5496f92eb1ea23d1408c82491c2e351471d8eab013e036c18790472bfa098c8b14e17836600bc2a493491c2e13fc2e582bd03921e042b05349899a27a296fd3951b3946b69ca8d931c56377c7a2809f023609248238e9f01b6098c18795fd22c73dfc3a8516187be4e546ce87cf1da24bac9188ee31fb227a26a2cd4525d637c281dd03b008a00d40498045294205bc8b080e3102540ee18993951c6e40ec439cfcb1fe21f64439503ba72a3b42508c4f524e527a62a484ff0b964d22189c0450626279601a8fdc903b04a429dc02d0105107653e8b4c8627011418994a1083a08860188221272601ba110c0452942088440e441d862601c420e853b0fee395a29dc313083a14ec4f289e9258a36124f4c045294209bc77e803522c20b5c8a149e5808a02540178045062652841378efd006a4584037816f052606940d68119097a40eca46453b805e58642a581b30a76020c3a6878b047a26f613192c51d6114ee09d81231d3e4b7c3fb8dd0883b14ec0228035012a170428a8413008a0c4ca50841c8fc71f7c3fa93c28a7739740228313006a14ec6c780950b820114a50851508261076131826f1dfa152c8b0806f0b2a05bc14987f5035a1f7c20e453b808a024c01780450626528483d8413272a05bc8b1881d22c2034477e95f9032e066413785b5054226f429d87e3013e048c04187450e923fc43e090b30fb246b405a8457082d1f8e6f585eb049615e43668def1b9a132c09d8a108a771454209854709fe15843ff88031f7a1f043f187df235a14ec22e8416937b577476785eb049615e42bb8a7d1ec24e7c74f813b057a27944de853713d1577627f95df2993048c6ed4313a1ce5324aee92eb2c0e397c2e087f71cb2145418956078b6e151ca6495dd00621fdcb0396171bf2104426680db082e1f643ed8fa10fa6158427a83dd087611bc2948312ac0f16dc2a384130a2a411c1319606a993439cb0795dd25d653243fb8ebeac431ffc2b0561f9eba06f48c983f0ac1f5774b07851507be4bac18985c11d9d587627485590c021442b07c5b70a2a0f7c189cf45006201149ca960b0122583c189806f0536244ab05d39504de148cb0543139ea200c418980c105aa0b4c0bb923101fe00840de86170c06) (q (ReplayFast.packedGroup 6 0x308c603827b05b60b441e083931139535e01d82512b6d4dd62868256a4df3d3ca218c18980300c4a2148b9841e21ea0bdc2db05a20acc158835b06c61a941e4401391724eb4af6804511723d1412a95ed02f6004c9379375180149beaf68c2304f622e47a2825502f6004c16882dd045649bc5c2937582aa3d42937cc2305be0b445bac0e524dd05ee6118bef184a2ddc2e9805122ca306a009c8b918463d1412a95ed00262dd4606820f0052174cafd40139ea20b7c16880e518460b7413d822b11723d14af6803d02920d3c9378b73036600bc108809f110220cc41e817b00261d8c88e526f841e424e06f883c94c3009c46ac5d904324dd245cd5ed008a22e4af688d500a2311246acc2304f629847a2825911722dec62685490ba6535c01c82b5056249bc96084f50fb607bc7d2820b2152037c5bd48b994c2308ca6b827b05b60b441e086150c0e0b7c158839321263d4445c88e30d7212bc46a80e5015e211a471c2b30562231e45c88c7065a238aae9cb93041e309a531cb7d041e306a530cc2329ae09ec16d82d1078229848498b7b2c163064014820f2bda014462285d926e9298661195ed072629840228c230726582c13d82dd05a208ac5bb821911012986611960b04f60b7416882b1045a298444081c1117129862ec821114c628e42bb8a60a9af57b4a6b95f917de574cb0095ed007a308c10780292c23017c7899272abf3582c2a48c0ca9af308caf694d717de582c60694bd2bf2174c01c827b05ba0b4415a82b124de13d4b07c23303dd582e01c82532b6d535eaf694d72c0301145ba54d7aba657b401e8c23041e00a402f960129ae1d02ae9d5ed1846574c5ba80290bb25802ae9c4f50f1e57b461186190c0e0b7416895d300ce148432c82112c0f2244294888cac03308c10795fba6ea57e60288bf8abdb00e47ee55eb804a172c9bb55e785660adcaaa55df887613d499555b9836600bcadc55dd8492056aa24c1b3005e0af4a2455d380624422ae0c6a506b956de15a82b10a1a07c2ad8c30f108951367de87df289954f627f85cb0ac1308e6118c06979f046409e81231802419c5e7546b842a42aa611cc3900d60ad415b946b2a7a0144010803b18462dbc5bb812f1f961d343a584cd01b61e2c822818702c220a4131827323c62e4aacfc2151079308e15a82b72a7a0144010803b1776308cac7c12f23e3035c8f8553d856a0adca9e958f17523f2c06b916d0e9200f47d28021215200ec10a8c1aab1f54f45dd91a1881e4682a9ec06b16de21cc5be552d8a220f72a35cc3928d63fe400a922504e64b1403586150c0e0b4416f80e5133a3d14124952d244e2e1c64c8c4919121ae406b868510ad54b6a6780d7082a54ae1fd8848a99f0acc1588b7316ee2deca42c2bd061e22daa35c415056a0adc64e81c918b2014401c8020a57709cc2a792ba9f5700ac7d55109856a0adc884545d8296419aa23c40f008647049435395808a27929bcc9ff065a27b297dc14d20cd446606d8842a1270ad415b8039008a0082042c2550109419e23f94849fef3bec9c74c9fa3521aa42c247cd9df255ba3dcc6590d811e8610a90a88ee30484849465f89ea4464258463f8ee242a21edc7ff0fd2158424a84f508760f6a225cefb2b8242d221fc1390cbd002e0e4800b193e567c6c2400b8016327c035959f1979002e64f959f099a419c099800b1b2d0636289853108960fc2005cc9f2b3e133440d935d0fb63e943eb818d096a1034005847125f50636028855b0b0e06341f880cd059f11443098ff6831b13349ae87db1f4a035c85487e1213e05840c682f10fae12d400592fb007e01042439067023604c420885bb0a8e1f7c3fa863f0fa609ec289953d0b220da43318bb90f420b3c3dc87cd073a10fca3d5067a6ba1f8484f80d72535327e64f854703924de46c085b724d2394c2db812f00d6419c4c15379a6f2035c03580ef09ba213c2618ec6a6f34de46c75393a27a12e29c1c4ed0a3d4de62c380d7025e3f2c3a590450e9242cc7d2874d1f7a0144a538027245210ec9bc83f10c1e4a6c2a384bd0b6e49a48ee8e5ca6f3206c2ad8587019a1144309861708661c8a955c6050c2e10b428883d4a53747e40c34189801a0622796cfbd0fbe4eea755cf2d093533760129566846b08d49be8f5d03d92616af587c69287453c67341c992864aac0e48f45049a38d20e4d2ab130a3aac4a1806b26f233640d9929b19b200bc66e82bd09fe07229bcc9431d560f7c03594890f863e84ab7930789ea49120e4d56f0f020722955c9432556486c03592df9e8a093469452ab80d6250c755898525be4c1c1ef8f4504920fec9555373aade3ef43ef92b8a60f4a0496fc5bb22c94ac68a78cf6a55701ac3c784f52ade200c3bd802f0366072415e8d08a53709247a2528180d633d28b2c04326e5425e1868f31212d3aae0358d191c4e261401380d7042639724c5c3a9055526164ce894380d6250c4c28d51243632e24c4c2fb2a5926164a18eab00d62614670806b025e0f7c89989831a3613d4aef498592863aac03591c507be52243e18fa1226638a42a385b721e2260e1fd831a92873aac1ef858700d6459428a85c1226603bc1fd84cd01b6260c4c38989046a4df42f887131286261429b898aa2cb459403592b3195d4776840803b07ba13d4283855f1fc6) (ReplayFast.packedGroup 6 0x4ed67e183f5009649649da55fb825e3e0e7c18fcaa3631a8c8d855d39fee1fa2ae7d32b011615ec25c51a3a65615f421d91a2ab8348743c750ed84e643b2adfc4e90a210c3618692caab6f04ccab5c0072171557e12a931aa84f110ca135517a51e1032806d105201a4a82a27c04b07de513c03954e9802a01548a483d8a9af1d9c3ea54cf8a8e16f47fe54c3807a3fe2985c2550d4a4c2aa35c4bd25fd4c4e9898426a78343c499553b59f8644349f8536b89864bf297dc5df08514a5e12a8f44a5170c7c33b9516a4f305249d450d3808a0262277c20109de1482591d0d30ac9030e0618b2316261b8c5ac4b238dc21be459140c38dea1bcc36d8b168183030406180929a7335ec0938d38a4df1af448445518aa213ca908c2e72ad5448e06380ff2245469604a83870125202e286880aa3431a8c98549f58992557a3c6c435019202a23b3c7670f1a27d28abc75f0f0a56fc3d251318a2a11e2856c5cb005a49a42009376a08306cc187802f013e100c9089090a06b38f42e387d926ee1e14800c0051e2d2e6610a8b989fcb053c9a948c1857a2302610c2b5056e4ed2606c22d00dd2fae15982b1049230325e5c8c9117a0cb44834ba5828641d2531c07f24f24992419c2dd05a256dc0c182470465060615982b10496570202fc52d0a72223202ec05d0302017c5f543e5881e499415f85b52349017e02f82b5056e0084028803d272a004c30382dd05a2186c1598a63106608aca6b914d089252948c28b7d16e65734a4c83e51f5520ce531805f056a0adc010803d272a004c1588183106621f48c28b77057a2dec5e58fe516e5298e02f82b5056e008402893950416060c531874716ee2e661088b7894c7298c6174183856a0ac428681ee80bf0ad415b8021007a4e54009805f17763d4c838960b24de3d446108bd116ee0464187809f22624a5c3b0405f85a24e5416e81bf04560ad415b802100a200f400982b103062dbc5d48ba10052083c1e6805f10fa1cec15e8ba5179631345cc418385a20b740df822b00260ac483894430306533c107900110fa0af46225001879a40020c1cc2d03062f4a800c029056221f402f873b057a2f5c626c09f25152fae0c082b5056e008401e939500260b7416882b1171a30f45f58c25045600a4107805f0e763fc495e8bc11ea221f40a782bd18992fae61e8181056a0adc010805118be4e545c6801305ba0b441598747178241c49b58beb189a0c3c119821910fd162e224932a80bb060415a82b700d60084028805d171a317c2c58c25133a1d1c5e0458b83020ad415b802100a2017462f806b171a004c014915717824dbc8388c4d03062faa02ed001229e0ad415b802100a201745d4806b16de186416e85210f6a4aec5e3405da00200b403f87491f4a0ad415b802100a200f4035805d00f22df202ec02d00fe1d143e0874d0f1601ac20782bf24ca144c95d805d0b162e4a800d14f056a0adc010805100d640041238b9f16ee1d1c60d500180260ad415b802100a201acadb80cb16ee306c9598c26984713d4ad44c0d87660d6a02cc00900b106060c08035170d2f2e15982b702d605140874b758d4a095a0c0c03903022eea412cf1704d20db6820828683070acc158948483030604011807f0e923e9401d90ad28d630520c0c0151ff20b7c5588c590046455a0bdc0dd1d2d004e16e82d105be308c13d817b002630349ca8b8d03023f7401d8c2504562dd20c0c17b00264e545c68c0d179601448d08c5e80274e545e588251846004c5e585d31c7a107c3f2841b030240b45fc418188020b6c30d82df00a24b1440d8fdd04c6008c03f90010e9a3ef47e8856127820a241438623206a0db41f892fb0b3a103460381771dd6060c0c0810310754bee295891286db0acc15885a10b522334460891b064a0db281ac03b2ba5004e81a8013184609ec9ca92c505a206fc16e822b17964af47f887d90ba605ec3f28a63253b096c43d503597964af43a6878b29d10db61b682aca00b530c3f349e584d232720bdd5fb13ca4a74603900525f605ec7f887d91f823222802c2db05be05dc04b417b97964a740bd8c229797004c5dd49e5a53a301c0098c2304c657ec4f286790d5e2f2c26894550f263f4481f87df200a2ed49d783ff206940166118c0704c62f2ca2a87931fe24a744f286af02f709ec04092bd0232573c128817a97974a744f286af0d4a19e4afd8c0700262f2c64b84c7026e4f143a58ff11e561f6424b83ff275d279616e929d184609ec16d827904c6004c16882b3056227942ee83c906ba09448028c292bf22f2a802cc232bf6098c8028c0693cb2794afd8c23253a004ca6b827b05ba0b441168b9f0422223a4f2d29d180e0acc15889e501024af408c811d06c60944ae7906717a12796afd929d1846098c15982b10e9a3fc47e887d905120a1c1c6835d04a21f94b00805104c6084479c89e516ed58061088c1aa00b1344a2a9005083d1ede21e87b6abf317647f4529d9846301c94e839304f657e416d82d10782238c2bc88df2bf71764611529da72a2dec94e95fb18894a760098ba5004a4a7460355fb8026308c13d95f904ae014401d8fdcabf3004cafc8ba51846301cafc827b05b60b441e082dd272a2dec44e900907361d247f88ea91f4a1f64afd8c4525e617742ec88aaabf71f941418818abf3))))) (q (q (q (ReplayFast.packedGroup 6 0x37347509015249a05849d887929f3b028c74f83e525d639d42ec854f202a493483a8161081a1e4c23881030ebe3e746e6524da28e411a8aac02922a93ffe10c8ffea3233f2c70a50ef837214642a84c23804a4dda46acff900a246421f2cc2311aa34248778d7d1cea028c74f802500fe3fc43ec83e525723a9a1f2c0a31d3e01fc3a287c10a9e3fe4139803d00a20f9474d51a381ba20fa877c8d51cea453c611c0a31d3e3a942e58c229de73fe481892a49847028c74f8ea511aa39d46848c231d4e505c3ec8ff11f423bcc728899d201235f2779cc231d4e151c7794c2381463a7c46a8e751a12308c728899d1afa00949328da71d35308e68480a328063a7a46ac0a31d3e34246118d7d004a426c46a924ca137028c2ec8e9e9847342410c8c231c2a028c74f8d091fff17649904c239ea204640518e9f1a123d4c7508abb804e12fc06e94268857185c28840a3a1de35f484d80a31d4210ac7548abb1d4a3d3c2f48e51042206cc2138429097a2094753854f27f20fe42068e9b1a1211c48e480290e7640fc3bc8c23234520962e188249577351484d8d09043217342158ea92c2e43bc6be827b15760fcc74d9419265651ac7ad85491ffe3a9c2f1905d122e243470a852901be244c42981fd0ff93ffe28a82691ffd51ae84d82190b9a10ac754888f0bc63a9c92bd5612912001492b87c2a8333a6c84d8d09043210ac754961704f62a8444785e31d4e4df428a888c8857028c75086d128d610ac75286b70cfa5062215d46b2136585c8778d7d04f6028c7508f4f1ca2084421583f9045e1304444442b885615dc3c75617a1de35f484d827b226e3d34684822f11723942a35d09b0bae43bc6be827b01463a84a35867d1d4a3d3c72882112c2e44dc117888f0842220ab0bd09b21de35f40518ea128d619f47528f4f1ca208442eb86d10c9e110cb0b8f4328422212b0bc9170aee10843c7546ba136175c36890ef1afa585c7a78e51042251ac3278f450af258a648b8f43111d585e36880a30d6e51ae36880a31d42110c32788f528422472a0cc4c1120d4bfe2d58f4715c943be6a28d09004a01ec84d80a31d42506475390ef1d4a173403f90bb0e9a3a6c7de83f32c2e00ec18d83d709ea10ec2b3911328d63aa470a84d925fd585e84d8ea50b9a342410c827b01463a84728822f04c213fc52291130bc63aa2877d4191d4e3514684909b0432177c8778e512c2e4af42eb87491d523e941428e9b07e6108c26c90e31c2943be6a28d0921360864012918b07e643bc74d5617a8323a9c2ef8d451a12426c10c827b1ca208bc95e87491f4a0a1474d83f314dd56161cd8ea8a833351468480252136170cab08e9b07e65064752918b1ca209a47f45419a136351468480252ac23a6c1f985c30a8e01fc934874d1ca23ef4a0c831aa5f3151c97c546b81463a8409b909b0cfa17349e28ea90e9a3ef42b08f0f080e3a9ca3592f4a5af175ca60509b9cea4b5c75285ed213638540518ea1229e4fe46be8e9b2c524b5c9fb8ea4a5af4b5c728899d1afa426c70a80a31d42585c74d95852c530fe48fb8d08ac2f0fcc9fc84250bde137a96bd2d70bde426c70a93f91d3656141fc8d09042a13fc014804301be3c4e0308f132b51561696b85ef084d4b5e2a480a31d423aa433e909b1c2a132496b813309361fc47de85c90ac54b5e05184431d41426e96b8d7d133a39440d990711b9a027c0358d09005e028c750914f1d4a110caa387590ea21e2c77d92332136447296bd19300d634240518ea11d3604f406e844325ae3a9c82e85e704e626348188429032a50140cc8521125650b630b860308914b5e0358d090086423c96b87c28147028c6a28d08a557585ca4450e787e6420a11bc2691e71028e9558ea70a96439c70a92c70b6a135421280270146373404f83f31ea63a6c6be83cd0086522428a81230f863ffc3af872904c608dcac28096a557439c70a84d5084a4f4c73a83f31ea63a6c85d8d7ca49b504c74d50e7a49a35f40bc90e71ea2342407792ab084a12aca2f52ab804e035c0518dcd07e63a6c0f9921b0e763a9c3a991d308764cac95584d31d523cf43278854a55710a442785e3099e3aa2926c0a31b9a05e403d81572499493e2d08f3ea49b046c0bc80db21ce4752051cd451a12028c74d804320c238548fa916d1af9028ea1683f301460fb400a91eda67212ac21240a381460054029924d2671028e7dc847f081a0fcc05181170cea47b422882e3214147b66248c4b0cea58ac01d83ef255619d42a790a105c24e0a051d0611c2a50b40a58d7d1892312c1f9847f0146342406d811902c20334228924f007658a425e818723da1db2b14c42d268e108c25885752555028e23f840d006a012cb15924f07da19d405180cd022d50b66258c4908fe10341f996290cea58ac00b942d0d7558ae1f983d9267218dc274928cac5311fc0898115002e006c063924ea6d304f49b44b398c9e2ce2b13c1410a7558962db85150a8e104c2ca54fda9fa07b27aac017003601ca5b6c1c10dae39ba590d1a504f12c764908b211eaa2db458e4b218db61b8c36a8b2096db1bd436f8b6c963b1b6c3698b1c96db1bac5b656238da61b7458a561985be186c22856178f921d0c03c519387e6476402883ef084e206c04a80cd23264b52b0ac3af035d58062d282052705) (ReplayFast.packedGroup 6 0xb2431c82af06e2118c517853714650dc602f82fb11760b841e0819710ed0abe1b882ae8c3f0bec02f88bb05c20f040d189072a26123e89a88f505f6017c45d82e10782068c89a88ef10ca0bec02f88bb05c20f0c36883c1032e595c89a848f132228c4581837101e60cbc330882f0f5a20ac164861f0f792646432848f05f6017c45d82e107861b441e0819705d2595c89a8621142a14dc16486050c7226423dec32f0f7928565168a5b06e203cc197868d8cc21a343de4865a712017c45d82fb05c20f040ce81a3226a219443449c5938a2d8450c49c5942a270c29489c4942b14c429b8a1490cb54844324989949614dc56f48bb9312017c89a8b4b078e068c0ce8865102e22eaa90c46310dd4f9e37486d714512d2e17d82b127ce0b941d580e8968b14849614b4188fe12c2513c1a32a41262617d8a27131112365a0848d091e2d125a0cb4109222d2a4c4c11927ce0df4b2b91351f1a2624b1a9655021e005c04380a30276365ab2ac11913124e7cb29875cac6b0464b2e9654ab3304fc74f552f8276028aa89c46312394f9e17d965f2a9d4c461be81769a730bec5134b4780aa544a515c3a7144b1b9c3698a24944f068c0744a23836e07b23aec75d144604f4acc4a238eba34e250fc8d71d3d242e32286470e350e9e5118a270db628aa02fd3d700bd089611283a7138a14b44e343a78a722d1a112c9c9144214bc50f405f85f654bc17d80eb05f60b242ff805f053a4e7c9f381b72a9e0e9c074405f80be4e7c11282a52c6a0794988890a80bf242c11282972cc2017c29c96638a62244a02fc05f111d59861bd8649040a553a8e3c52f12293bc60d180ec921758d47db8639121d08969cf8225238e4e7c0ef829f2c6a0bec15883a71de2242ab2fc5ff059155560af955502ad58d627a939f226a430a776ca3f0a6e2b525b0ca1f0a562722549d6351dda2d845498b5eacbb124424788ee988f311c5ce8bb702722e9a623d65d188e04d4601565d826e05045fb565b86f24282b2cc04f0125595e17d837905921804850565590e223d42468906aa8f009c2219546aca700dc0435651808a01bab27c42d07d947b61f991eca6274c4caa5564d8aae1032b25c04320994c4e0289313258959263278b629dff153c818827325763dec04b85af1dfe15f2b23c6531e7a18a42be40118f0a48dc1348011246513ae2758020ac8b482c7dc844f0866045a211c5df08454ebe20885c1275d590e26b86a309751f7625f87dd093549d62639275250d58ce40d96330125492e01487930f2a1de47d2924a839700a402d41c5839600140e25641ac7e391410c8cf2ac7f084410a8cfcac7b1d7c3c295a29bef13fc6fb563b88ee2ada7b1c6011ec558e627581bcac6f2bec1928b14ab53185c3088484964740fc7d08b22ab2f00a4ad44dadab2620124dac0a3061e36b24cfc71709bd13c60de86170c2213c4acb4997936a265c22c899e952714bc5495635ac6a58dc5488529152d58de29b853116b958d629c852d0a662a3a1f4cfb900420fa4b19c0cf08a958c602b80ecac5f17bc32d562d8ece2022b15d2732c471e0478656178ece1fcaaf4c5af0b5608142904faf9f5e57a2ab5c3f91e053a6e04f8477004e3a6a7fbcff70ea153862e09376a9534a843a490b31f4a035c097844321d1524e2178722a8d71adc48350d9a1b24d72a26c1331575509e28a89aca83f036c8e9541984ee0262a0ac74916873e9485990e88d1f09d4811468d968620ba2fdc68d0bf61a3a9c8c5a91e7d4dee15882f905d9443e1e68043221d18fe06f863e9c2f385c3e34f1b80523c6a03ac03507ea012c03a53318dbe588a419c03b10654cbe0bc81c8a63b131ca4952f584864cba952d4a729510bd61b382f4a32f0f348cb50ef8a0a43ba5f5c14f17d52f3e0978bce830700ec0c14181876a0602914c5eb266147fe00a9226819303248ff4bfd80262ff263dc05d18f5263e20a898ea32304c49c850eb804e4dea874c02724510b16a7d82c48f97152c3e59488a13b19bc206509ba63a4f8404b473d84321cf27ebc4c325e93a9e06d846e842700a41094e9b888639d490295469ceb12fc8754e5183ba427270ac4c726b535f67f887d926b5312e02291fd2731312681892cf22851dc61e6952287cb01147eb91b281470f940358e752136385475387711afa312c62480a30fb23fc495e8e512aca4642051c3e501463a7c3f291011d3538561f28e1500d639d270ace1501463a7c2e38f9d88223a9628a94e10fc938563b88d7d01463a7c2e383e51d3638548ad8fc31ca213d4108802d283d38561f28e9b01463a7c2088ea51c2a028ca268e9e9c2b55bc27a8fc28fef171ca0a477187ca01ac73a87710fee3a94134854b1e9e39440d9823d0f161f7c0518e3d1d3d1fde0518e9f0ee238543e883e518921fdc74d80a31d3e1dc40358e750b8e1044a764ea1836608444124e158fae505a6e6c0012ad51dc67ce83e50ee238546248ea7189655923b8c7711d4205e47ce83e5018f00c40229015246a48c40448177018e0304874477182f24a9473a8f9d1d4e0f940518e9f1892121c26385d9208e40543fb8f4f20ea05840c28ea50a9213743b889031b9a16749d8c10308194a964ce8f9d9d4e39447ce83e500d650c27cec3e525d639d410880a31d3e0f949758e750bb23e7470a8ba5209e)) (q (ReplayFast.packedGroup 6 0x8cc6198c7f008a09a414387931fe2208c5d780311fb9150e01b88c281e700dc46188cb01e6150c10c8b808a8700dc07988cb0a8617d2465c037119503ce01b80f31197230c61940f3806e03cc461c05d0ab617d2079c03701e617d245fc2b3056229541968a5881e700dc0798c7e83af0acc158906d05660ac4194833314a503ce01b860f0c0e0b7416d82d104d209e451a8a4f0aee2934294865914a100de30c860705ba0b440eb9395006e156c2f085df0bba01744d28f4f046630cc32a88d1183a03cc2908c5123921cec3bc96072b2d03ce01b81d7118a00dc2ef855b00ba075c9ca85e11e9e30cc46885dd05a2181c32a82dd0466014404a85a1111900de9ca860705ba0b4401b8c7b134a179c2f182330caa32a461e82190c9e224201bd39503ae00dc2f380f300262e044ce95ed007a3074450c029042a13fcb0840f385a2181c01b85e50caa4e540eb86190c2a0b745f5899d0d6608c428888a109fe03cc6148c190cfe224a450c2b3056222fc46588a71222243c14e832d1436236a079c2b3056214dc27f88cf118624741968c18806f03cc16882dd272a08cc0eb86190c0e238c4508b81050a004c01b88d10a22222a01bc6150c0e0ad415982b1006e07a4127900b16f63d445c286b902861a148198b72914316d40eb939501e6238c2fc82d105ba08cc15982b1043221ec43e887f114223dc1278e9f064a0cb4440870f112523de30c86070a22285460e48a184321864303801302f22284288888b11ee0962450c03711423f7427a803d1e1a009c78848e38c2a181c1598c3300263d447a9814f028630dc35c8c2d17a61a1481940f3a72a075c2f182d105ba08cc30c860701e6238c9d68511182a2e6450ac4ff1115238e74986150c0e0b6c16882b305620f0c3598c2d0cfe068c47140f385a2181c32a82dd0466185416d82b1142a4eb41e186b301e60864448887d1102224c1998a1b8dd63aa250ac6190c0e0b744688511111a14841f9888294070fcc3c740f3972e03cc5bd458b8a22162a45cc74d1f7a3c321a5c4ff173d0a1627a84ff13362dda0ebc5b505ba0b4415a82b1050a075c20a85e70bbe30f45d0854924d230549ca834b0466009403f874d00763ef487881ee83af4e5414288b918f616d45018a1516f22e840eb9403184200ec60a4a1584e64b145dd8b870e8e3162501c285117231ec2da834b175e30cc01285490bca01fc9348fe719061d3460e867f1f7a00ec74f8561048613d4a5c48b98ab6178402e8c32850b16d4142855b0bbe01745d79395134a009445c80512812314245cc55b00ba2ebc8fd8f388a87156c02e82b50562082c1088c1d00663e140f442858b6a0a142a193950c32181c45c84f50a2200ec6108fdd007a280c5d792711751280e7f78b7d24e22e0245cc2d105ba09ec11988b9133700eca7d48b985a20b7413d823311712236448888d0a52222a2a1c2d104f60b749ca82330a8600ec45c4543a72a0a144cd85490a85266e16882dd04f608cc15a82b103de22e6468929c8a870b74168827b272a08cc30385e30caa30849ca84f50b6a150c5b7856110123cbc41145438c360b7c10c8891110610841e7845313350a1613d85b505ba0b445e08c7b0bc632a49ca8233171a086445c803b184253ec62f84f5050a1d043988542917309ec612825b1171162e303861b0b15269602e8b810bbe2e3247bc4ff17de23be0a78f5091a308641088b76918b15dc7a248a1806e53ea246c421134910d61f9931286972e042f38b7883cf00ac93241d7985e499c5bc41a3918a0c9446840f3872a238a032c4cb1d25017e48289070da62422023d35f1a72068c02f834b06760d3417d9255032e0e8c1db8f7327b6079c07981d700ca011a0ebc4bb03ce4f6c1e7807281e7068c17d92551ee6079c9ed863900be0ac407988a1079e012403940f380be068c2468d3924aa0edc17d8f7303ae079c9ed83a3032e0d2c19d834d086a011e15880731eaa011c08780f2886b019447b88f311de008422e843511d923de50189050042116421a88f69407115c23188fd004210d621a8eea9403598c48b49c19406270429c8a009413048c6e145698ad256fa44ac6d311292816add93cc932300ec1eb48f58daa28a2464c37b052e0f2245dc16121a521de1bf86ca86e336a443b8d3f0236354a0d1d35f00be0d240d18b250c760dc417d82b1043e03a4450c3a31dfa21e63068448843f00cc10f4877826634d2432c7190bf10cbe015832e8f7b0df41bd90d2891b18bc02f82fb0919068e02f82fb034618bc246c8650ca90abe24682ae8347017c1a4925503461ef243ac6e90dae2ba2432c3b701d11ef645288ad08c622823d6c47f08f602a2312c43327250dc669c935f00be0d2c1a684bb164a0d240198371043f087c511437180be0d2c1a6833b056249540cb83a31dfa0edca6380f38c8a2fa465180f306e1187e17494aa892332cc10a8d5c891f153c2c1448b824e048c6cc40f38916123c07988690dd221c2247c8d10dd22322245c8750dd221e21b8c86f119e03cc43b432f827a43048dc80bc855f286c502848b1411017e17d88bb00be4e7c10f80ea80bf3e3417d91b5091e0abcb2b88cf05f6017c45d82e10782068cb2b846311910abe24782fb00be22ec17083c1034621941e186d1032e187c2488625065e19843de88270f52) (q (ReplayFast.packedGroup 6 0x309496182150842299454e86df15310f865618ae315c2108436e8ad0869703cc14f834b0bda32621a5c34b01e60a7c035883318f50d2e19180f3053e01740358339030600dc30c82dd05a20f8429282b507ee17b41a58231184a085428a81d714862a6c14e88be87ef0a7c02e8c7487c30c8c14f80f30c2a181c15982b1258a0a5c1488aaf154e0d2c63d85eb0ad641e435a434b8c2a181c2f685ef0d650ad614f805d01e631442f68c5e853f156c14f80f3006e186430a86070c3626747a885110ab24cac20684a508910a7e16d8615006e03cc1a585ef0d920a7c14892c50536183c0c1854700d616d415a8ba916fa31ac01283e1048655f462243e18ab618643038511183613fc10a83e1151e163c54a42b581e60a7c148834b012a00f416886070bde195414d829d006e183c0c185470ab601ac2da86190826145415a85112586108484787c70fea164428a83f709fe13ec5af864f172d0fde614864f27010ad60c18515082603cc14f8291069617bc96285470ab601ac01b85b50c32185415a855909ea103423885750f9652243e187c71f421fd439885670b221b4c828434b81e60a7c14892c506960fdc628434b8ab600dc079829f05224b1414d829d0c1e01ac0c188cf1222232c28a82b305620d2c5848af71602090c19280a28697156c30386190a220d2c465851516592446079806b053e0a4496283fa9197232c5d4434b850a33741a548cf8c32181c12280390a2241ba36bc00b17f90a7e01b86d7118603cc7a2806b03060a7c5b78ba9291213ec3e18b9f1f420ad427a956e853f00dc30780f300d6060c14f8f01119733745be429f853e03cc03583fa91870b7c0288ab08daf03cc14f80370c1e181c16883f718a23084962940d00760a541e98c1d0cb2285a1fbc0f300d62e040c185470b6a522427d87c3183a3e8487882b4853f3d1401b860f0306156c079806b0b6a186430a860707ee13d4288803b11b656ac105829f0ab2103423886d70f97151c5be83cd2a46588236bc6d717524ad4a4446d78a8e0acc15880250ac22adc4048f2f010604645539583188915d65cb8c6b079a104c3e543f785a2181c07985ef0caa00dc307806b05ba0ac4a4582310aea0fdc50b8c288aeb2b74523852b15c10fde079806b05ba0b44158948b04620b6c30a80370bde1b244c480f300d60b7416882b1291608c430385ef0caa00dc30786dd07ee4b0c2108eec87ef0b44303865514810f8616886070caa2934577853115d90ce65c085ed17190ad601d899b053652e20c1c03703064e545c94183806e060c63f805d0b6a0ad45e390090e9a3fc43c587d90fca319c61092c50076098ca718c26856b00dc0c18c7f00ba03cc4ce9403184d060e079806b006e03cc2f78cab05a2181c32a82db0c2a0b7c16e85ed194e183c2da8619056a0ac45c981832b0e0ce49618511133a00ec5e381e907ae00941218c4f0ab2152433f840d1fb612740a08c92867300dc07985ed0bde060cac3861505ba0b4415982b1053e0a6c1188991263e0d745578c4e830700dc5c980f305a20b6c16f82dd0bda329c2da82b50562060c14d8231133a15245e3803b03e213d49354183806e03cc2f78cab05b60b7c16e82d10bda329c2da82b50562060c10a8c27133a2f1c012803b03d2090c62785492af9060e01b80f30bde32ac16886070caa0b6c30a86c90bda060c14e8a3f14961b74523418399560b6c30a86c905be0b741688ca70c0e299444b86790d661ac49748bc7004a060c1218c2709fe53520c1ca3f0dee291a079c03705b60b7419c88c3006e15d407983f70bd232ac16886070caa0b6c30a86c90c1e060c16e8b930466086446584210c9e291c5518a8b0af21b5c1f048cb934a4b0a461c8cb258915d616d803705ba233c16d803705ba0ce416880f307ee17a43038655006e183c0c182dd0466230c46889110aea2232488c18301e60fdc16882dd0466230c46885e90c0e195448889a58aee28ea488c61905ba2d1243ac279012d15d616882dd01e60fdc11984210c0e17a432a82db0c2a00dc36481830aee15d451f8a4910ea2442461c8c329f524466359257172d232e16e82db006e09e244bca6507c21b6437586f116b10fde4658897178200dc65281830b6a0fdc62f88f7171a411c13194bd1fd2309247bc0252ac10fde46588971782060c07980370b6a183c1fb9413171922ce20983cd08ee1f2a44bc0370306232c16d82dd04f2411c9798095002a186429285b5112e2f1c5d482690a2a22ca44bcb8705ba0b6c13c90090e9a3ef47e88f0d09ea279415a82b1112e0a1ca83825a91c72abc05148cb806e186430a82dd05b60b7c13c8559012a025c2068015010e040c465900b02ed232e16d803705ba09e404b8095002a021c08186150c3612122a1c8bf14cd060e01b81830a9631020c1c03705ba0b6c0c1833984f2411a0c1cb79119600dc07985b505ba0b443078233030630545cc88db188230bc2a1833891b70fcca0641839882060c61e85610ffe00ec3e08c21291230ba465c0f3006e181c16e82db05a213d44658c3d0bd2183c7498655272a08cc46d8c15119e53ea46dc4f525862e641f985430c9e2a62465c8cb01e5233e00a82790129232e27a82dd05a213fc60a90530466266a461c5772b55150e6208515185d03ce01b854301e6082c2da82dd05a2) (ReplayFast.packedGroup 6 0x17e401a8ae315d6174c03f8ae90e9a10042078fbd0ac213d47e18dd295d737cc2ec907c95d3174c9bb4ae39e7a50841ee43e5824600ac09d83e51b76176493291011b910f9608c8123025e36ac56f8abd0056282435783e504a201fc3a6877f15c613d46da8ae7842249ca571cfc315c612f425b840b0afa16d49328dd295c735f403f43e58d5e0f94a3e95b50b0a46c42a785f687cb2fa401a86af0ab6017454a84b923624a3c1e793cd07ca17da56fc1230d3635146684add8a463ddc1038094930b14544c2948895a351f425b4ac38c9619241f54a95a2c251f234dc69b152a532234dd18301ba2af409781231b5604ec08c8ac3141213549e980a300ae0ecc20281ab2ae603ac0b882fb0d36090c6f682131b692b1635786a70be52b0e8738dd28d370d6ca57869b06412b0621d846e957f48742be4abd824604f46f14ab196b22d6c3758b169547178495f4a958056048c54a807f1fe21f6495c8dec953b00ac03f873d0e912a5606e8123005601fc6d18749007a3e94854821915292a6e28c950a95333f8c85e4a959ff2370a3fbc02b0fed238e1ae88e2951f2a3c55f86d315792a3e36f86d915cd2a2e5758ac10dd62ba2502c6af140929c6108828a94cb0bdc17f81ee94b7101c2af4a5585c20b4c1194091a5c605ac00d809094a70c841af4a51a0164b1c88b8a4f802a0a4404a4a4d843a0aa23eac5470fa9292e01a944e94934a3c8ae4a4385fe07e41154a3994d24caa51ac515120128ce1f9918a9463178c46e4a2fa34a05da516c5cd29cd28a622293f28a3719a498f43ef958a2a84537405580aa146c1f74a1b8bbe16ba50bd0df082d285628a8269272d2796a08932c934b17640f344798a2a09a423c4991902a3c5a4c4c633130310bc224436d86da4ee24bbc13b1f5524462a48ffc91f30ed438e48db8956129482448cf8a9e1784a4848cb805a45dc8e448c39e8a57747a841eb8a8e16dc0f548bf888e506a3eac5b724d113b67fc8097009a05dc1c585b10b5e13b429047cb8bda502c1f98eff1e3d1cbe800807e8daf085470046c99ed20fc2152c095009a0a94a5d821c86070c0c32a437f86fe2b920bfc17f129d1ad61c394e48c5f189c19982ac8c3718bc8c4460f82020c622d6c62f05fa0b2a067c0cf261107ee0fd81da8b2b00140414591a37e14348a6928f095e50a22c7cf4529ee3d422c5c15526a515d62a584130fa903ce61c806b01e5149623b92fc87c305ac4c6434b8a92144c20885bb0b290ce621d8fd6856f42cc0c1c09f2a8d03ce61c80370c32185416e82db05a20ce4079827303063fe496280150a4216c4365905d077e43b4153823103ba41ba0c1c18304e6039404a92c5007a0d2a0c1c273006e186416e83df0a422e1c16f82d101da186c22986070cb2025c0c18429056b0fec4c0418382c200dc2d6840b0b620b6c16f82b3056e12f4a02870702ee0aa408a820b023218fc60340f3867230e4072803701e6060c9fc8427056a3f7401e834b07c22e1a1fbc9152c1a23e21f0c60705a219643078037004a0f841fb8c9287c30f849508c0687ef145411489150a72244a1f0c0250e8a1d243e08fa529124414608434b98aa2df45fc80252019060e009860f01ca01ec01b860705ba0b4463f81c90dae314463d8c21281a20cc1e98231030503ce19c83e10ab6017463a80f311860ad47ee803d193a316484787c319120d2c8cb43e181e6230c3078339006e181c16883fb08520ad426c86591fba00f41f08c55191e324c64b85150b6e59221f0c34b193232744078c58869711c423b8be705660adcacd40f39186183c01b842701e620cc63d834b18a231fc28a85b716650d2e01b83f681e7183c01b860705ba0b4411880f2867330e45c3861905ba0d2c29080370c2a0b6c19c852528ce0f843658c6704e616c2292c03718a20fec02e83f78b9623aa1f0c60705a2196401b82df258e519c0768bf918d6037c32785bf13610ce630382d10cb2039401b861905ba0f7c021852106720fec63a8a7100ba172c2078ff48673181c1688659006e0b7c963946701da301c1f08ca081cb0ce40728bba856b0fe416e82d100760f4c11882b487c3193c06f885481cb181c30d803901ca453c4ce808707c20fdc255844887ef00dc21443e18c32181ca9640e58072185430382b3056203948a78beb1ea626740438c7b1d3e31bc35c8c1d02861a1415e8bdd061e2bca072c03917fa01ac7a28b81133a48941248c1d18f63a7c0d9802901ca2f7418792db0f0e42cc08f40e59d3e31ec5c08bfd0c2a181c16882df0562517463786b901ca1a1406b82bd12ed0ce630c8607002601742ad83391ea626742c5433986722ea41a5c0511ff2230a19cc33900722eea19cc33917763f7401e80132016021c644811900262fac8388be70696103c1e6872f00b90d2e20783cd00ba30649aa8bd0867326745dd42b5806e186430382dd05a20fcc32c829f8a422a4a0c1c659152503ce32c8a70806f03cc035829f056a31ec41982b5053e01740798c7b0bd6320c16886070caa0b6c30a80370d92183c1a58e9f049601ac19c818305ba08c460e82151486292c523858f0dbe28d414b8a38856b00dc30783e111b60ad21f0c0f305a2181c2f7865505b6185401b86c906960a7c2f680a31952183c02e806b0672060c30c851507c20a7414d82430a22)))) (q (q (ReplayFast.packedGroup 6 0x1906342901a87c7190432183e2a3830e4ca8251b984d248ca3d2c1c91a5d15362a687a491ab093446a51b5808647024c0c509130146c63f0909f2995462615e84432311465e15e8002a313036c0015177805e507a317c3930c5d459e1c99584a2c300c402292ed208d1ec63d8873aa27734942e38cfca25f176492e506fa0de387288ec2432b5d43ce123914d0a1a111494785830d2e3a6a837d0f300d641ba0f3c5cb03cd298e016840f0366298a887c5cf221d445e43880e110bd443e26292dca21719a424250f39c1a269487950638a92538c831953ca2133e8491b8f0d1ee211c427a867907ba22fc85f510789fe49c2879c0f51aa9439e1c58da89c674c7471950df8fb21cbe7f887850e5d42f62a58b96a17309a42a59166a13b095c2bf508bac1256e2806c5492019421e2e58f2ca0f3052c05391cea0d350b41ee4eed8fb240fc5e34e319f42244207aceed225e03d266fc119010d03d60098cdf1ea204648379015208e05841318e31246230340aa8dab0b1e03d42a480a3136b0c3c83440f5a10236ac0aa8119181e26d446d809f265603d428387651fc61e2c2068545047d38c6837901502c23d4401c907928864eb40a48dab210e38c47055087a23a3bec3f48bc69c6337f4718802f04224a1283cccdf20de011482390151e8a3d4401c943320a2040c07f8259081a00840ed96010b3a075403783dd0fde2a4a837ceed19c941b6790847b08fa48749224f2d9e5a2442834c09f100d30369189235008a00c480a90311e9e05dc16b80c11819414680a8f21020641d2810c677063d337e66f90211c391e269dc87891e562f1a824c40329bd40867068e371fdf174c23c48bb84c622ea710c7530ef2442a66fccdf1c0e388470f8f4f1d4237e266fccdf082a3fbc70682690b8e40847a785f50a2a22d4aab89129fdf38447f790338bb240ae10887e519cf1f7c7e8924c99bf52547768cdb19d2337c67385c71e9e285466c47b18ef2543a19ac30f03661f643eb87790f623dfc0e1827d0669408671e87d90f0a4ee46ff501da1020f641eb850715314036a6995b8a0031fb485980029feb152c23b830f0ece15d27f7ce031e9e38ea7ebc6492b113f06124931a9f570feca2f4fa7804e496a7c6c24504e60a927c5c47b088a4cd27c2c39505153dbe28685849ed34a8c6a54f55a2762a8c13992bb1e4219a47bd921d05ce0b5417084811ab93c9e3428563220654d2788c3fb11053bfe2e3836c9de34e948c24eed80ae3bae20a80ef01ba54aa1b6c269041e0db274dc1ed003206e431d861c878b18ec1e241fd83fa3dea73ac4bd0ab601742f586a30a0614244858fe30962111490e928f292212dc08c850d099a13d4040874d0efe028c73a95b91bfd39d63a6877f077e1c843618fa92b7239b2711c5d52039384e31b90f29b77137448140bd89fe391a05bd36507fe4bda001c0bd000602da103c445096508061008207004136a6572909d0d9524364868537122d368e0158d7b8246020a6aec177169534fe1088cf89a7313fc9b9434b80a24b14131834b07e134d61fa91d899570fcc1f694e907d532a62e58fc0994f086410a8e468d130ccc3444ca5876e1c9264ec0251f4e3cca64ccebb0a2a3b8264bc2d71c45324e02e8c1c8d13189c177926d0d11323e0a4808499130b64a3c4c8386b23e2a637c2d905ca0f02635ce770a2a3a1a633c5bb1aed317e32286470e3931669d6815a873b0b5c173823285e30bc41b383290739112e096844a95d7054c5754c5584964f422bac3cd0ae91646b05859086030c047784c4f824e3a6a616c6d118593116015957e98830fe45474c3d8e0e0dfa61bc43326792cee59d8f2680b3000402c4c339df64d32225cf31089530be0159562985b10547e64c29826642e2613c02d2acd002e0bc800a984b1914a7f411f8052047a60dc40b296d306620594b4982b1084272433b86f20bdc19d83c298230d0c41043c585f20b2a1a6c34d078918be84387de85df0bbc317465585a2181c32a4b7385fe2dca5fcc63b05992fbe00681c297d7082c068806e83c706cc107910e83a7074c0f1802097d334f40938d8c93e34de4192833313e12f9e218844897a711fc7904bd18c0a57fa5e3c477024e39d250dc54f14352ea62f49058972717547494b7d972604c45be4ba196663dec2d54b9f893e12b48e64b999f4240fc262867d2b02441a5cbc41321152e4e7098b7d027e354a5c6cf6f08ca11a45664b85826635c25becb7d025e04cc6bd4b7d9c2635325bdd02100fd2de61fa852096ef0df41bd809696e70dec14983c894870a4c521439d8dde0a0c1ce4b618af640aa5afc4af1ebd2d6e1a1860e833b0674834429985fe0a641e04b598e9e02025a5d1e101312d1626184c11c592cce2d582050b5d2cb6286857e962f13bc0104b09a85e4ee24e5c32d13952a3e01a83d695172a3c5454b038a9e2cc4580cfe31e412bce12885848dd706c4a8345fd84a217f234dc47d0cd212e21f2cb5116a61bac58841238d36048c1f28cd095df1c7c95681aa95d7135c9ee4adf8c5a4eca1f2cadf299201ac1f24abd920e241437588d8923b193c490891d0db223821f2ca0907ca2af456f812f024636ac015813b02322bac26b8aef134a374a577caed096e1a9c0514aeda7e211142238fc300960fd401a847d1586442492c861c95d7) (q (ReplayFast.packedGroup 6 0x78c0b2815522561f647d09075277e33b20b2cbe301460cd43d2811b013e33fc2a4830f208e40541318161100d058e187854902361f643eb87852c7a3dfc120816502c607dc002826d05764642676cced199f1524a9e4af782c2568a3d2caf700d6340c57b833502f2105466787a524363b8a667c1e3066a340c08d8af7082a0f341ef8ccf013e26747fc898d19ee4ba401e8161005e06cc89680a29a07453c57bcbe315ee3a3a667d35326252bde01c833502f22f8c0f18f4f2abe028c57b8c0d1d221704723802f057a0c3c266919120052bde5f1803903c6557c05183351e9e017420a83df248a14241668ccf15ee010c25a921b0e76499c7254af787be4df420a8ced1a060af428a83fb15ed333e20a8c3b20d90cd61ef833520dd2f8e20783df066a41bc5f185d308361ec426690da902311344084be397c60cd41ef8fff20dd2f8e1ef833520de078c5f193bf0146176464c4be397c60f7c19a906f03c617646678cd31b6e084481687df1fa24d440518d2782aa41d2667c33507be176401c906f03c6557c0518c99899a46c262cd0a72a3d2fae986941d26a12f8e19a83df20de078c5f193bf0146103c06d84cd264647025f1c27b03c6163c19a81e307be41bc01c955f0bb209ec5f58c0d01461e441348be31cd92fae1ef841500262fac2ec840f19ea28546954beb971241b25f2c51521712f8e1088be2866b3d4c0f1c40f07be1f7419a906f03c6230c5f293551d1631649a44be583c60cd43ee8be517d6326462c8db2993317648834beb87be0cd48378be52256046c0f185d9099a2faa5f2c33503c6316419a85d903c61f749aa902b1ccd2f8e0179351057a0c3c8c887929177459467e41e383c60cd43ee88c31d11078e0f187b18bb210541ef927083c70f7c19a906f0fba078c6f28ccf0086486c10c84b51bce1d047d28fd10fb6388c6f4930b2712372a0f1c3350fba078c9d6815b237e298469141e38fba39941ef833504f61f74b2085d920de103c20a87b1005e027c50a81e31a4634949858d271c461f643bc90908f630f7c19a827b0fba590483784152482491219ac8bb1e8a1f7419a82451d110cd63ee87b1066a22ec0358e4491770cd45eb87b10fba174c45d8be317ca36cc23c95651bcd22ee2078bd70ba6106c3eb87d90f623d440a7811901460c3cb1e88bb1efd32462ad8bed84f64de25ebc7b10fba0cd46488bd717d93246975899d1ccd2fb66e78e8a97af017420783df1cca3d3c64885d92aca3b8464c90b8866b1f746f187b100d61f747448f51029e028c0178f5102320af419a93008f631ec43ee8fa71a411ec601c87dd079a1ec49b79225133a028c6f28d231cce010c013872b813e0c3c0d987270e56101c9b847b180721f745eb8dc11bca333c0428dcb0f623d3c6d947b1804e06cc3d84bd78fba2f5c6918a611d152f5e01c87dd081e02145f68bd71b8a373e7a78e449b8b00e40428bd71e9e393c092830f252a1cec3af8785216255142388f211cd12f5e0138043013e0f340d98bd697db33f468381251e9e33cc01782bd066a2fb489d841a97db0af41878f21259e3d8445b82cd0c0a18042424bd78e56028c3c5830f2b961c9a3eecbd711862f5c0358bd700724dbc4ce938f1ea204645f687dd157633125f6cabb19911f7601c8bed271e37147a88119081e1a1480684f507ba10ec3ee4dc59ea2046455d8cd297db453c5ebc3df1e362f5c9e8938f1b8a2fb4207954d210e028a5f6d06f288e31646634bd79e364f449c78a6117ae2fb462ccc5920e92fb698087d91f42176420a83df19a62f669838f0c97af553453085d9081e4f6c5f684791e5a373c5eb8bd92ac92fb602e8bed0146559499e8df0a7b733247968cd2a7a33c6c20a83df04a6462c89b83faa79b04fc55d53b38b96441a78dcf1b271e370a9cfc5cb0b823a52930c4c720dd3c6e78d938f206636d278dca6126021f643bc841507be3c6c662802f0422424698392729e37298467a93010fb21d7c84883cd081e49843ef8fd10bb2084411c8286810b053c04247b1841e1ec478d46398c724caa9c7c40f1ddb3bb4978423b836600bc04f830f271e0af43b2877f0f16070c13f823aa7273bb420d5271a60e49c29bcc8ef28614d56018944320e51c9e092809f03660c3c393876121613c8e79185cb24e13c8e7338d2300864d54791524189ea4de49c48e4f1a0e06cc0218f23005249029c4c5d926a14de63ca8fa51a42010c7918e64a6ab1cec3bc959694b7131c2e58a5aa6a710ec7d55349a6923912889c5cb0bb23a2a86dd07502322faa5cccfa12226436c5cc4ffd8d0a56047fe534d8d0a3aa299ecdeb1feb04b47fa53138086009c06b931309692fae3f0909f0fbe3f445f5531b899a547a989d0cf23a5296e52d9309abbe10fa976d44720dd02e63a987852372001405c4e9b885a3a6a971c06b1a49296e3428a5b0c8146d626691b508314b762688d9ea56b153c8ae51ffa3fe3fe2896c30f22594a7626690d8a50b09ec2c7526d80d6163a935c5c723630e4c8d8841ea4cf1d4c08f525ba2ce3a4c1cb80a2a4b3405482392352855495616a8202a49b1cec3a98002a4671ef414c4c678ba6319a8f0c06b20ea533489b4beb80620114823901504c605841438beb030d473e3f0909f2731406e15e8fcf898e110c06d8fcf0eb6000a321c2731fad) (ReplayFast.packedGroup 6 0x2dba5b8c7e309260f7c837837501a610545d3803b16e2058a52dc37507be105452d805722660ef252dc05d0fc60f7c837837501a6105452d8ba7977e5592530c6810145124e249837507be105402b83fb2316010c530904d225529860698a611ae9296e1fd918b197d124e06987e307be41bc1ba8a5b09262e9c61c8bb489271f8c1ef906f06ea034c02e8493176b2e8cab28cb2974f174c069837507be41bc3f18a5b081e0f3420d87d9197a011480a907b20624b3ca3f816f2a3657da249c0d306ea0f7c83787e300ba2e9c98090dd09252e9e65f8bc32ac9124e20a854f231614348a683fb0876124c33c857d0b0617741288bb50d022e9cab24bb5979a5592249c4bf092611c47904a5b976e2ed4ab28cba8fc7034c3f18d9c862f051418b81128fc7296c1ef906f19ce10542fa837507be4acc66a8033008a53d4aab851d0a462c5c869861705ce1f8a673c06b01a64acc65e4cd581a632cc7f78cbe998b11148a640ad802e02b252dccc514b5331e0f8839d26f5331602b8375082a47422cbc54b0b2d296e069840f17ae01ac6ce8b8b1d4a35ca1bac0d306ea296c6b2444f8866113a52dca5b081e472439c87c1268a144c93f837501a6331466392bb1b35331e52d805707be10541fd8215231d17562ea9016998b296c3da837501a636725f1c4431d4d153623a854c94b72f8c0358a5a98b34c647a194231209296e1ba80d31ae608442ec8be314b6103c25f8ce70831312e8d982d3111236a418382ff24dd296e52d8be386ea2f5e0698cbc9723132c9e44a5b94b601ac1ba80d317222e562ec8d7297232e541ef906f1722153c0698375099a107c20687d90ea6156c02e8d9708fe11f423d8bbf1a824874992843b22ed2e461ba80d31ae613345c8841e972b2e542a7855b00ba0dd40698045234a40c401a840d1b2e2efc23e847b23663bf490e806f264a0bfc46d88bf035d2e565ca837501a635ca5cac7e517231f643c2837501a64ee46ce4b8f95c641f25c5c5c10bb235da52dd3b314b52bde0358cc094b70dd41dec0d31b350dd63a383bd06ea4a024d2c06b19f10ef61ba89a51c8d0dd63a392a306ea0ef452d802d081e538497143bd86ea103c51a8e8886eb2bdc1ba83bd005a103c9328fad0baa2e2c0358d2c9717178473a92b48f631abc2f583b518aa281462f928e8e371a8c26b94ad12164a442c043bd8f6217040358d2a86eb2bdc01683df17160dd4856805d081e28d43d885b50baa3a4c35192b509ae1424281890b1fc612c4222921d0d861c6c39083bd0cb12e2e2078a350f6217047484af795ee1ec452d85c1215a01ac697437586ea41ba57bd0ad081e28d47474a6389ae55a252dcff9007a298a51ac02d0bb24dda4c7ca95097122ee26d89029133005c8e6481180d633ca403c4cb1a651f7623f8aea8f6300b493247a58a9e4272348d2a31d190dd62079612866b0af444c426d8d221c72100c63b089107d6377818e83c7052cb29416387f64072046c14b08fe55a425b8573011a473206cc2191a7d034e069921302c5034e06c80d304da3d3c76d40d984da26740698e8903ea078c136927907be036489587df1fa2034c2ad911320de204405141f587be0364069855b222641bc3d888ba81b341c40f140d387be080406980d9081e41bc26384190fc2427c0998c4a81b32e945eb40d384da2674100826d07be1f74078907124f241bc7a780a3288e04cc20792870fc2427c3ef8fd1098e0f7c5c58b8f1a02176484a8393031e4d444c780d301b207d41ba879e84030f7c1368201066a44ac3ec903f20de3e8452d87dd24f2028a19acba502c509b619a806b066a09b41ef8415007248949838f22866b09b43d28e8920660cd23d2c03907be058c136833520e241bcb208807146a33f469185d9005e323c3d28d06946b058c136833507be41c48379641239200a439d87530ef2035c51a8c8f01460af45f795fc946b444c9904807a256172c27f88bb0fbe00bca6c47a5857a4d4409887930ef22fbc710433584da399215dcc5926b509b60b183df04da0aec19a826b20e241bc3d2840f07be058c838906f250e1f6c7d291c925bd0cd615d803902c60f7c19a8ba520de478464787a5a0ea046480d80a2866b0aec1368163081e10541ef833520de4a1c3ec87df0fb61de47e88fa523921e9467f8039191e176410893511a111e96680802f260a424219ad07102c50aee136803902c60f7c838906f057601ac912944719ed0aee1ef816304da41c483784c70072105415d8335226e1e9440385d90b82392a403c3df09ba240c2bb83dd285a147451a8e6c8f4b105472485f50bb236ea19ad13720ea4144a6642bb99ea0f7c0b1907125d909b62ad816323c208061ef85cb082a49c20fbd3cd014505961008b7882c7058c4ce826c82c707dc0f181631ea60f7c0b2906e82c7078c0b18be303ee0aec20783df1ea641bc266806b13d2331215dc55b07be3d4c837816524da331a0fbc26d133a09b40fb816303c6453c6db802f042a472439d92e90ef206cca8780a283ef058c5f181e3082a07dc136806b19a623540e48cd484db2f8c0b18dc283ef413c0a88cc7237a334a0b1c335253e058a0b2c5cb22c9058e0f1816525d2059419a87a517c601ac0bc912b0fb21e143af8415014607dc0e48b91172a058a0fbc11b15ee26320b2c7a517c6))) (q (ReplayFast.packedGroup 6 0x34a451d930516e308547244a3b81de280606e883c8e733d140518a0120e2417496786b71ec23b6c7478a3b004e08643d987410e723f445798c331be52bce2eb8f84947734c4a9f8cd2940338d407780a31d1e0e4c69480d70432211c41e8b77053127263e9876e931344dc1fc90531ca24582333c0b91d9d0dd65008539238d0a961528e9e85c3136c62542a5a4b6549c70441e783de13bc54940e583ce0a9446a83df0f9601ac05c8cb9004e35848e4821503661cec3bc81c3057a03941258e9e854b091c15241e78a9e0f7c1708f2106ea177c7a781e704ea08bc4c48f031e423d3c0f382751ea2153c2ef8b3117421f941e78ba31042056c077921f2c8a03cc4688885110e116c41e41e78bbe153c12a8f1d0fca079a1bac0b906ea199c4e449e78a1215ec16687469393279c7908275045e02e42a78a1b147626264c4932a9387271c4e185331391222e447888b0a66224251dc3df1e8a153c05c8e9f0a1215ec5d082cd10421d1e3a3889294372bcc67d821119e1279e790827507be3d142bb92448e8f21f4196887e8ccf094c3a343758a9e0f7c12a930b06ea15fc95f8ba10fca199a1bac5b504aa44dc1ef9133045e23bc98580b906ea2bcc1fd8a3a86eb02e41ef837519e2347c6708211005e0e6c145941d212109d60229047202a00c483a82750206056c0b7834589e2008421b80a885c3153c59085df1e422e145c58f1d04ae153c2ef8b8b0afa1a943558d451e422e1411783df05c240c43298a930a4250b4ad4953907b90b862ef854f1a8a3c845c28b8b0afa1aac3528f1d06ae0d644f3834507be0b8450d85ab04c6144c5b88043004e124478c873b0e721e143e082bf080244446b24b71997604cc65749e7845e279c24889c3138e14cc32989c893cf32cc65889e719850b8635286690a9e177c7908b9528e20b845b88f46972b1b2c0ba94190036043a5c5c54f0bbe2cc46a28f2107be2e843f28ba317162e525d1cba915c92e562ef854f170a08bc1b88159197a124442d4b8b9776487a5c2c50d229a26264c4857c93cf175c4f34b71ab521482590c0b91b1d2bce10c82151c85124610c849081cb03947a2806b04e625dc6c885e7206251b24bbd2bb019619247aa42a58172472c7a282731b222f045e185e7054923a6a16932a8fcb0b847bd8f468e8f1d1c7a28d908e8f00ec8a6854f2252058a1baccfb226e35ba0f3c5df1e3a153c5d09471257d02e605c81e68623153c1288b2c83cf079c1888375082a0f7c8998d28846b08d428a83fb11d11a46286823881731d1c05c43118622079e0f380b88d0742cc2afc2b9000506a60a983a303510c4618880b907be04bc091907b20dd0c4618895e501710c46035805d06221a4474a83df06ea017461f95650fca41ba188c3750a1a02e42af831114b654bc3414691881e44bc05c4683881e0dd405c855f0a1a0c443418e90862302e41ba840f0a9e2dbc1f183111d26028c2658976862302e4a9785d9062202e22afc0b915e6157c3484af38172103c1ef855f15e62c84837868320f6528a590c683026e04d47514af38abe0dd452dc50d04a2087ca1f4873964202523f2c8730171157e1ba80b9081e0f7c249855e8d0717645ac4493aaca1824249455fa0de153c8a6850d1e4210bc09784490c6615f42da8b5889fb136c7e68c5889275594790860d042f41ec2424163889210bc79040d382762d6205cc0b902c6124c0bc80d3081e10548da86828173034c6b984fd042e034ca0b87df1fa21f647d0849302c6319c1ba803b29ce0f7421d80db04d2445405c44fd81a6058c6ce43bd899a49aa10bc37502c6124c0bc80d3082a0f7c10b81c900d644cc6d0421782c6034c5c5821701a63e746b94217842e0dd48408163092605e400980d3179236846bb850d198a17f464c8d7e84731abc579416386ea0ef411c82170926034c035803b2102058c89587d91f42172c20783cd09f9058e01d8179002610541ef8bc302c5153601d816289fb48dc2388179002610342a285550ac213d41ee8bbf153111ce23f814d081a15548518a99014e10e49058110877b034c11c84fd077a1f943ec8375042e124c0bc8013177e11ca244c6d109c511ce01d840f079a44221dec3bd04730dd48e580d3172a103c20d80d306ea124c10b83cd04710f8e12895b484731f7c7e887d90ebe1f5c0bc80131ae62efc790847108fa11ec23f872d26ce35045b7811b1b3e42c411c9454842f034c6cb8217288e124a10bc49302f2034c20a84890d06085a1ccc3fb11d5085e0698b8b042e124c20792870fb21d4c0698d77170a37349574217881e124c94387d70f820f8c3ef87f51fa21f647d0903f098e0dd40df80d3079a15342af94ed21ca48dc2a4934b1ee22f142398399042d1a0e0e48af68abf124c20792870fc2427c3ed87d30fb21d4c2638375037e0f342a680db088604cca3d818f00061a2493a4489892605e420792870fc2427c3ed87d3098e034c20a84dd0266036c2218be3273251ec0c792750c9a05846cf838d0cf20ab67e98096842f13dc10b84890e6e1e6c1568fce89fb172c2ec8d7487331a0c27e855e842f085c1cc828a8927296c895964b092601ac5eb4b6f8bba4ad23f1d08100760f74a85928c8927296c5b783df082a124c1ba805700761f8c069964b258230e45d1816296df0dd40698b71297a) (q (ReplayFast.packedGroup 6 0x2cee9518a2e96531d2c8228f06964300b403f874d0f1644442008fac951b04ac23b8a8c954b00b40d990091f5a2a943a64a2f9b2e12fc3db8a2f1b4e08546b985d926b61f7c7e8914725892a96200911e945f1edc0428da7258a32cc13182110bb206cc14387931fa21e143ef823d08024eea50fc5a107e11ede3db80ab1d711ede3db8085145e287c0558215154a131c8378e7b2bf228d48c2826307fe00f48bf80991ba605840958a8c954b232c0558e7a945f287c10a94c32309287e0558d0e8f6f02ac6c24739808a01ac81887b713010216880808507c702ac75840858e7202ac72b806b07c6062c0424981945e024a39cca1f13010f8e88080ab07c641bc6c28739154a4af43a6877f1fa200b410892d71d863ae45088b6e954b4af47f887d91c291ce60358e7a87c740c4035854f081a1ce41f14a1f95da3c82000c001000e1d4c61449ffa41e0fc24fed5e11ece1c724c0c54f27e23f0c4c0840c93ef496c43149ed872652fa4bbc2d50781235e5ca848508662d1a465cd7d257923262ec8b9283c30af409d81e080ab0fd4890908d00aa3c5237cc09f0df11ede02291a505ae030411690fc8e7340c4967907b008a40549ca803502de0d140a987ad004206f4b1c860b264a450c77e88bf2c290f8e2a7840d20f6011480a803502de0d143d680212c724c94251904f07c51cae30980a88e531ce41ee472783660af4017908a888311043db46f9aba62f1a374c2cd0c7614249924493805e0af498695f101750f8e12b8582867319a47be41e197de02ea072c02f0e5502ae07288d501ca472c072854f0bc20784a4880aa83c302ac5e980ab01723a7c0f08d3d1b6200b4072833911ae020c3a48fa500d6472466641e187c61d740ae80e50bc209cc92981e1017254dc74f43e381ca09ec07983df05c3178413992531e42153c1708b6f0afa36a4251838b07ba005404c433981ca0f7c2f08273257640c496792531ef62dbc9ab40e586723d3c0728b2086730ce40554351a2ae1cea19ccbd301723a0c07280b907be0ce41a883e3183a307c83643e3867203941a8858b07be02e419c80e506a20f8c5f08bdd20d90f8e1ef80b9067203941a88e9f07c6010c0148f2108e20f3439343e397062e04836435181720f346b08cb91a7a010c01487b3189a1cea19cc0e51642062e8278c0c81cb062c07280b9008a4054818833928fe550219cc0e50156062c790901502de40c49678045006a4e543d68021037a58e430593251f8a3bf446d88bf1f45062e07280ab00f602e40228f2108fe11f40c58033297a0f8c1a88e9f143e0c7c15283c7229a2b8c27184a3094a27dc4ff89ed13fa1ba486a418b8172389c0c580b901563974790847d08f602e463a8c79243a2dbc19c8ed287c72dbc2ee85050a162c0a1a8cf2108fa11ec2a786af04a20f8c8d0858126ce2ca4464428984ae4682072c0e5037e02e41ef822f14363c4213ac0db1079085e067845481cb02e41ef91331cb90216828808526a9032e04f80dd2a8e433c85440858062021413a8f208157039405c82170512345c0558e810196232c72d40cb848e032c8e28e2481cb156c07242898172085c055806b1d01085e10b85e10ab6039405c82891d3e050405580f30a9e0f7c790847101021d2c79582e10afa19e424c843b07ba00547fc42e18bc209cc929854f16623c8495d863f0fca07f47bd8ae505ce0b548768d5c851302ac07983df042e092c4bb42178156062e05c8e82815702ac2ad80e501720d4417083df0172156c07280ab06a23c84238807b04f6153c14493250afe15f421782570d4a19a410b818b1d9a389472d83398bae1ca2144d395008a00d4790850305122cec5c5418b89ca591c0c58e2d0bae1304b0d418b808a04dc9e2874d0efe062c016821124e613d419c93248317398c26185d703150d462a78b851e410b8617090bb1a2d0b8679084710a9e02e413d90bb19e24af43a6877f19e200b450d822f00f649cc27a857f0afa095c33c835906a21a9409e9369138e26fc37c8d1e8513153c790939516622e84338921f0909062e09b93c50e9a1d2c7e8904507360a24923818a8157124c2ee80370b6a156c07280b901562a9472d8c711d9a08443948e251f9a0b82552c5dd0b6a2a940228e6315ab47ec7f44aa58a9e103423884c125f91ca6016839b04222a92249c55b01ca177401b827b0a9e02e41ef918b081a45341fd942108e2124c27287291c4a3b341cd84cf0c9e2b545898251078d1ca65a293eb229902ae05c8f2108e209ec50d85dd0b6a0f343948577015602e485d8d1f19e200b495e8fe9027a2a943a582631e562e8c21d92f70de212625d1d40f07b91ca613d80b914364512055ce5b1a2e00b48e481b300861cec3948ff10ef202ac7994b298b460252464c2d90c8a321459488c91515012617382d5009202a43354b95890a13c45c5c43700410c461888ac1a24e453251dc21119612726560932a9313120431f932b0e734ccc2be46678986036c099864f13ea27245f1463fa43e1032072c0e507be199c03582730e72179c04a9031012e00540b08d9b0112021c21482490232065425e815b020610342aa85210b62501438382a9041634a431f8e348e7301ac05c8d911a36009c7a2899d0492397c05182bd042a47240d993ec8ccf03943338d9b13121ce447793ad045e) (ReplayFast.packedGroup 6 0x2c52373c6ef0dda1b9c589486f93e227844f5832913c521a6449889511211fe629b886e85eb2184437887105ea218a3a3c1a30e8d1ee643893e710d11ede0ba94188f4b2ac49988b570db22c4a3a3cea90d571af4490426d84da457c38e45e18bc258dc58345e18bc20ccc1968afe8bc32bc41948af48bab237c47086db11c9162e445890d0a7214d448744f9885a0fc20d1c8c703460ca419988b687c71434042436993b6272c4e6434581863d645a886df16210b864e182e10a725562170ca210a6a2862144c13b027e366212ad1cb0109033ea418e32810b033c0558eb105120b84790847d0a9e467c042825502aa1abcada834506420d1416983791ee60d921a2c36306c20bdc7b94085851200e40678e9f010a0b841a28a1b045e3c8423d847d0a9e467ca538f53184248748108b6f26560a941e388db088e0b347b6434584f603cc2ea42e189f20b82198ca3920524caa170c3e305c2033c0428a1b045e014414495ed00720d140288f21019e235c26e86710cd20da419843e385123c842408483019e02141708a1b045e0144a5390712bda0f8cae085dd182a0cc615283c71f9a297a067c289019e0214198855b00ba02ac62d906c86630a24067858b0662021467a833105123c842a780cf233e529c02880850ab601742ea822f08f611f472382190bb23d4c01c921d07ba2dbc2718447094650841e38fe30afa2cac61b8a851052225c1318ea91b721e4470243318512033c2c58289019e0214198855b00ba1754117854f233e156c02e85d519fe17641088f212042028c44785dd19a234b41878f53072a0f1c52c43318512033c2c582891e42153c067919f2042529c02880850ab601742ea822f08f611f47a98039243a0f745b784e311b6111c2519421078e3f8c166857d0a322cac2da8c37150a20a41318215138a225c7548e931eda0cc492582868bab3c842a785e1049a2a8c59891a122ea146497f40cf89f2033a28bc6ab0b0507de33b90a0819f07dc067808519e907de06781f71cc90d16838834489f34a5c14440cf85124a5c06740f5a7fa107a067c0cf010a02ac6878289019e021405580f51e42028c81088d509f2083c810822f1ea23d1443f89e70baa4cac440842f28c21214334874689f336f4187822f042a21fa07ac0ab019e0a2446a8e7b041e028c75c907101ea0e4c26384918bb2401a1a2d4a700a23c84624903105ae0d121b4c54f0bba1e5c85b40cf851200e402883691e42235c06788c51471033e1448f2106d2014401c88d70cd219c430094a70ab601742a78b330afa13c41a282d7262a033c62491d9079e13743dc4369810a0b84248822f0bba0a2479084811e8a15dc9958fcd09b6112431d836889230a242ad805d07c7153c59889891e410da645e8889038223fa170d14f05130b841f18d6109222f4c091849105120b8404284f901560f8c7298a1b1ac233c47218bd31b6200942ad8c9301063cd41b4428985c2021427c80ab07c6394c2488a1b1ac233c401282888923021427c82e101560f8c7298e431ac233c424885b52825124617083e31ac2021467884f91cb602ac729822f143612442ad8c930f4a36c48fc8a8c89230b841f18d611cb63a7c0a084f905c20f8c6b0808519e20094721807d0e9a3f4474f8a1b15e6398c2ee822f183e156c649854f0f2e095c2bf863f092236c227cc2e107c602ac6d38e5287c70b841f184f905c2363a27cc02d00fe0214170851717a600b43fc88cf14362794357854f0e9a1d247e8877f1f4a28441b480370f6d0da6790847b08fa11c4a5388cf243a13e42da8369050d28468558cfa93cb333409190c48ff30b840168517010a369c50d8289810a369c1708e9f17a60a243fc812301061d343a48fd11f4a2bcc8558d1e8ff333ec6df81292189145e17085171b1d1e9e88d89808bab0c94194887d01c2224a28bc0851b4e08bc1708a1b0f4e345c28b8ccd0256175467d80510ff216d4a088fe88ff300b4041874d0efe1fe468f85d715a917561708e9f005a0214666812b01061d347e88cfb0a9e2bcc68f85dd0f2e124228bc08505c2369c50d822f0f4e33ec5c092c504c6175404282e10a2e345a2eac5d50f491e9e0428da705c2286c3d348cb801245523fcc54f0d4a1ede508857c8f4f00b49fa47a58a9e529c31f8f210afa1aac352917b2c8e146454945179e420b8474f81410a2d17562da8fe88a2f206c081885a89230c3c12b8f61146d0bce61b840c85c302ac1708e5705c23594170808519ea0b841798da70a2e16d42ee90091fe21f6424845179e4211ec23e94a70ab6017490e84f98a9e13e2248d0171cdd0b8604282e10156343c042849105c232f2248c2f317a60b840428f211b4e11c467f8cd12bf20da6131900485c30da405582e11b090da617082f30ab6017404294a71e42369c23e847b092248745b78d9f215649f42ea42e186d20bcc17080ab1e422f4c2388dd31cf64af4afc91870e8a098c01e8efb22e20262170c36905e6156c02e82e089f315f435787a486d3369c653918085e702141798cf505e60da46b180ab1caa13e44f28e4489f30da417980ab1b4e39521b4c2f325463592179c085167634845178b3b0f6e02ac2c38da7042a321c6458e89257a1764afc88cb1d2e461c3a68ad7001200fc020873105e60da477b87a709f21fe423485170a81)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x91c840850d198a46a2370d343291d1b7e7e1808527e11b1e7018e69026e35a2181c6d116a61b1c18186d31e922d4236ec5090af91b6e9c183f08d8f1b445aa951d1f1e1b1a181c6d106061b1e36383e48db317141cd86c984d21cbc82146bd8296022a34cc4e32ad1195609480830e9a1e2caa2463d87fe4cda31ad3b91abd187e36888ba8b1723242c5461b9e7a2c7219ccb8d06710d16254914c8657275c556832b1569030e06183450c361bdc3728b6a8c370d140618b1f0dba2c6a089c145022517767e684db06891756205847d08f64d9c2be45a3848e3dba2c5c5bf0bae3a1a2c1c1f70819145ea10914c8513145c14489170dba246a28bc909120a1b6c4814165806a0592285c5c329d91416035943e8317062c93644fd88f641e223cc4131309062e975818a87c7192c709406785ba019a1bed4bd2ac90de62f185a321ce025a0f3c5bd08f1076e2e18a1482c7011c8ca40ab8a922dea042c3cf1495019e173861e80bf19345154047810a156c05580470a0a017c0b185dd03ce0df42a7869d0d4645348c58b2d00ce2f9c0ed41e789fa02140b185dd07c6156c05580470a0a017c35286a306f245348c580331526079ca16947905aa2de227ec3e30ab602ac023850500be058c35285dd010a153c37d8379006616ac277861b03dd0de602381630bba0f8c1fd837886230b64174823282c7156c05580470a0a017c042914d02c6128c7904163810a058c023918b229a4fa427e416387c6156c05580470a0a017c042854f062215e400c880b09de058c34b86af19121f8a0b1c0ab008e02142ad850500be0c442bc914d07c6006431a81628623156c05580470a0a017c042914d1e4219a425183108a0b01746284201840202b2268d06f1c31123e056863d09175574903405f80be0f8c440437991ce220c29a88ea80bf017c042837d0066011c055854f09160114790847d06f215f48a68ae3093a02547bb87e318a62e4463641cd808a024c8d2803305ae0bac060911b039a43f21bcc5050a1615dc581405f810a0f8c02380ab0a9e45342be942109b63f34761805f06f22af2245c3e3091d049e0918d83024e34ea1bfc8ad115e1b4c458437d808e0fec373437986fe166a023c08522b6011a170d2dd1aa9011e04283e306f2094c023913916de153c5e9855b06fa0b4416e803700ba2ebc32a82330afa048c79084a705c10df60428047294e4204042804721de2c021bcc085008e153ca5390ef0afe160c01b9174808f02148ad804686732b2c4ad40cf819e0ce45098e26832f2d440cb8b52808f011c1bc40cf819e3b4a023c085008e0944877854f1e42529c2408483106645ec9b3851686f3021402382510a9e0f8c2c1869911263c8219dd0f90d7a49bc37b891e8673134498e8e2e864f122c0918d46863b53e4706430396aa2d4c36c8b1085eb236448186e312110a2637986e1123d011e0428f4f008d09fe5538e9e84ab137439241fb91be23341948918808f0214286804683b3217444d83271139069e4dc89d70506273a0cbc6d316a9011e45b8046820b00cc11382fb00dd011e04286ef008e19a456040538baa014c37a86e3123d03f687b8e9e80a7245c36f891a808f153c029815d008e041c206404784aa1bbc0238f4314aa3d2c042854f020a160a029c2550dde011c7a18f4b010a156c07e891d1042014c3ae89f705e903f6754828901fa218c43881d90666217a029cf4314aa3d2c0428053022651f4082cda903b224740d18ea881fb3aa4144885c80a702142a7858314aa3d2c0ec8f210346042c6d48ea903f61afc48e404784aa1bbc042858b0ff2014c53e8339020a03f40cb8a27201e0b8c1bc804710d602b408741058dde014c53e810502ba162c790810704aa0214a5380530dde1fe40cf81a7226a45320d3ce710e8e09fc2cf86c8820b014c04282550dde162c3fc810528fa00648c6861b1d5a1d74088811503322084355828901450416029808504aa1bbc2c587f902f2156c082875d14fa0bd48108f20820b162c04282550dde1fe4a34858b1e42095404294a700a61bbc3fc883302da0c74085810505f6475c0e94105810a0954377858b0ff2014c0cc886c80a7162c042885b00a615e490b405390b6021412a86ef0b161fe40d3815d0326041402983030c5a4532082d47d0032463419d811680a7095404286ef10b6069c0ae8f9f1e42041c240837d020a3e1c0298b3e86fb1bbc43641a790b6021412a86ef0b161fe41be84db034d0df604282550dde162c3fc837d03360f0c17b8f21063a21b60518fcd179521ae3ae8eac90b7021412a86ef0b161fe442d88c502ba153c9d8485b810a0954377858b0ff206bc37784da8ff30f1c5be815f10c6216c43580a3067221c4199885f0c361fe219cc579067200622c5c86d0dde29f42c5486d90da1bbc7a4858a90db1bbc43688bd02ba05ac462c4db035922f6377886d09b606ba436cb7d02be21b245bd15b0109225664b95d091271214217914c91171c2c2c546ef810a456c44085dd0ddd21b6436886b0a6a216a440c54f260521fe5598aab064a2ae2377c6690a9e103404290ef16620c4434e88331e524532373d18b010904162a781d3020a103213fc03721de153c31e917b081909f613f89fb138e09f44ef427f8dce0a0413f89be8dcf26ec14189dc87cb0f943738b570dea) (ReplayFast.packedGroup 6 0x4d8c0c9816f092207540108fb901520fc430993910fd5124651c83310fd6169c3674473a412060a215c21908e50fbe15e8e5a862b044c995416d89ae1a9c65241138c0a10aa042c16d062a044a02ad3f11f863d148468055010906763de819c84ff3ee4206960107e101560ee805484cf22e403f426586b609fa11bc4ab1ea105fe077884e802708dc0098e8f02fe09941338f531d1e3a2413385cb097e0fbcaa680a31c62400a1f7ccff045e329c5378a8907f64d8c7a842678b9633fc4698e0c84cb33fc2e58c3b01e63a4c6b98025215a391c13282671d121b9c26b80a320124ddc09d80dd0e9a1d242008fbd1f4a42cc8ee843b21d1099e67f8d73004a498ca8142659ae64e2c706417f9d1e172c05c87951cf5004e0bf823700260994694826720e23d4c6f58c4f1db5099e11b826502fe34a42ec80b91d7e504c6cd4265846e02e400985d304ca099caa680a3007241c47a98f511e8a20dc1f7881b16b6064c37781fa87df028c0c28dd329be3ae2133c2370ba605fc37a4265846e02e40bf86fb00760fbc2e9801302f2529c610864d1b3e32f410c82650dce0974522839d01ba257c18280ea84cb08645de8bb90ba6365c7ea950309221f643ef87db1f423f447d28911050e42a406ac26704ca03543dd464d846e004c0bf86fb017200ec1f78c21294e174c32691830f7e34b437384d70a92028c12e882302761d344eb8fbd11b64772326c5d31016086401290090f4e2b5c79c8ae90e9a12f41c68263080240647de8731105219e42b0816f09ea430c32687251f991936028864d0a8244f48d7480b9a4212fc20f87d91fe21e14a0880aa87df174c68783fb04320fbc1ec4799888a2a643c8d0a315351bee0bf822f046e174c405825b148905fe11b80b9002605fc7a286fb1d7e42347e181dd27691bee7a288ef209e02e42e986fb0f2242340ee8fc28f23174c0518eb9030a3cb237dc8ef174a413c05c93b51d72374c0c28eec82ff08dc05c801302fe1bec05c91011b0a316c1be87988df74ed41ccc0b91b0a42b472b4013846e004c71a8399017205fe8808ebe802708dc0bf80128deb08bc405888e89cf5034273910c82ff1e440bf85d30df505fe3c884cd02fe174c20f87e1213e1bd49df951f014505fe117880b099a174c20f87df1fa2543454480a309ba055414580ef02fd202e653821119e91e463c8910120dd1e46a1a84cd0ba6436a1cccfff1a51004e11b80130bb2366c9c58e34802708dc3c8801307321efe3df87f9ac0a34aa009c2370f22004a3dfc5d321951e9e6be90088027004c1cccd551ffe32f2009c5d307324b14131881b00a2529c21e80131156096c12e87a71206133479c8ce48f4f00ec27188bf0d4e0f74a2281d50f4d1e463c882368f331efc81a8ec087db00d402583f522423f1c1f647918ba61e443cac3f511d51e462e980b920de4e2c6c2476b9e5a028a0e2d5310f0207121f1ca6907c51cde05c8e7a8df7339437bc0ef01ba214a37ac5d3087b13747ec890287d3035c42940bb817609569028498846f08dc76782551da20fa401c843d20163a0c2e68e830146389c13495090f221e4c3ca8ddb0f0a3e949188f171a320014004876a8dcf1a9c840803b076e2bac98784d708fa11ec7f18725219206e4225d3d71eb607ba1f4ce831b1e3b443ea8e5d00761734134872f1e72203468c96251d620fd469a8feb270a0fa212ac2371d06095421e844b2a763b3c72e84ff0422028c2e68beb1c4d112e76780a30b9a112a239c287227e1e52225cc751ea6389c1c9844b1a320864866444ba02a44dc91a9231039a05da21ece831d9e05549df8e5d042213fc47790751c4e346406f95970efe1d048544255846e3a0c76785cd1b1e09542258ecf1d06363c2e6843d01463b3c6c78c7918ea0df4713813504ba02044eb874d11b63ef4a73932484ab3b3c7418d8f046e173412a844b9cba084427f86e684ab3a0c6c785cd04aa10f68c18d1884ab31e463a803b203a42041be83f51c4e11cc6ed92ef0e9a1d247de90b31e1a13d41ee843b0056507a11bc2551d8e3b3c11b843d01463a0ca6788090f321ffc2e6844b1bb641c4a848e26887b3b3c74193ad1cba13fc8f487ff1e624ee211bcecf1d06363c2e6843d046e346221ed10103ce3ac212ac2551da23b1c7418ecf0b9a10f43798e5d1eca084427f8a9115b608bc22682608de700ec377c66909ef1ae47af907e889b44dc3348b611ebe4caa21ec6791d06173421e8e5d09fe159c3ff88031e621dec72e84ff089a565c68c444d8a921134888443d8cf23a0c63c843d2a9a363c27b837d1a3113de2e6957a887b3a0c2e68e27275a363cabc93c484ab3b4476982551d9e3b1c05186851d06173448c42559d9e3a0c12a843d1cba1bbc26e443d84aa3b3c74185cd09ee137212acecf1d8e3a0c2e68255087a13deaa68d8f09ee346485d89bd1e7113de63c837c887b4eb47678e831b1e389c9e2874b1e561d347de8137037e17346398c771e1a3dc431184f70cf6130c5068ad309860c8c1a7834306aa2c445828af907220bbc3cd87a90e6e4f8c21e94d084ab3b3c7418e5d04aa1bbe4778d8f09fe08442e686e7805a58aa12acecf1cba13fc741821104aa3ecc6c742559d0639741088ecf0b9a389c7678e5d09fe3b1c2618b4915a62a247b38255069e3d42371c27b01e6)) (q (ReplayFast.packedGroup 6 0x39ac6f5863d879a03922edc66916be3d949954399931a05ac7fc804d259e369c139863d0732176c2f290ed1fae08722edc0b9004a3b0c2ed8dd2873301ec1cc463d8172369c20a80471d7d176e09584c50cfa18f4887437d86fa1902282d0491d3912d6a68920523a510fe0999001087d113623b854b180a1e2c2018732871f4ae493e87a086fb0c3cb0b421fa91249dca46419d8b9622f20b4c41101ae131c09f93af0fae1f6c3f090b51f4a427c25a90a9274e063c020803f04360e3c3cf40d3a6764f7c96240b78cee1032037c04524660674037406d817239e2024d10101a623bc02488b10899012622680d300da17dc02480b70bb61cda05bc06d0092087c2fa844d0b6a012c05c80b71cf1012603685f701a6087c2fa803502d24c3c5318445008a02548d2850505d201220b4c06d043e17d4025844d017201b410f85f50bee034c47780370b6a1f3c1be8169024e2d621bec0b9146a395a10fd101089a02e410f8c5b06f9087e06988ef00da17dc023821f276a1be422687fb8172208473e421f876e087a37cc44d0172011c03680d311de00d42da804520f6096c04a9015024e2174131819120723cda226c44d22023ac22edcaed15d5087e0a986a709ae515c10f444d81a623bc2268d6f0ff6364c20986f90bb51fee06988ef089a2ecc6b780471b2201141be80951ac2152413187dd842213fc017942f22211136741844d0df20f7c3e788d51da11be603685f514b6034a226c04501a601b42fb83b7089a054c353930f09ae02540d787ef1fa51ba691c905a843f1fec12d871f0b5a0d920b4c7dd028a0edc352914d0a1a09443dd821f28fa0d9404281692ab5113683d901502c23b1c6ed94870fcd034e05186f9089a01b437491010f9e413c2da883901a6361241cc0b90df33a0c03686e922022322374c06d089a17dc8278045006a00dc02b907b012a40542ce816102de103423887ad00421ba41be86f901462ed47f98bd48df31134827804720f640540b0806d008a02542ce840d08e20df437c9101006e16d4073925d174d1be65d987e717c11ba680a816f20624b3c26b81bd2c72182c9928efd0756236c0d7444da20201b42da844d0f9e1ba474186f9174a20e237cce89207635ca374d10100da11342fa85b5115a2e947a791370dd215dc9958a69063e231c05186f9116e02e4467cea11ca91be605c86f91ba5231e3e78e9f118e233c46948d583b63972469cdd1113a3ad2467cbe51bbe521473048ada20201b422687cf119e028c2da80d3115a034c5f28d84919f4404226806d119316d43e78eb117ca3b42463ceaf17ca3b2a226c04700da17dc226825d20f61d740ae885c889b405402280951ea21134a188193032a0df43228fd2918b448c01048c1964a11f452948bb8042185c0de486d87561c7a0e2c2bd042213fc0e246359f7a24422fcc6b9034517de2fc80470bed08ee108928280db01b401a823b0da22b8c023858b20f9176e0ed8d6080eb1f643c2863480db08ec45d806d1d0a176c1fa86d100ea232459c45db917601b4436407587ea01d2036c03504761b4403685db171d01b611d85d7006a08ec36888c10c9e01b448b48c19176397c11d86d10422193cb1448bb806a08ec3688ae30b9241f203aca7d117601d2036ca7d102e3d0c79e806c917b3c9c8818407271a105a45dc035259122e609e867d218230bc3a584072b2502de22184bf016d0e8e1d783a305d91e2604f95d30931197e32f83dc892705140d5423b8926015411d8013092641d40a7904f174a011c3c488399d12028c41c8e7b1fea370a41cc6f91b8d1e2600980470f9e08ec2499075029e413c7a786e90f1222dc2e380b91d32230472a47899e9e41d40a786e9174a22e441c80b91c9a1e246e448398b8e231445d88bd080620e415e8dae918b171c5f248b9a0ea053c5d288b9014522f687d8e56917711dc6e948b981721be46eb48b781723af211dc4931d06015400980470f9e124c83a814f1d3e413c7a78ba50dd208ec45b8ea11ca522de2e18be484773b2c6ef8e610476230244ec09f01f5124e00980470dbe227424988b181723612456c0b91b1122766c784938026156c249805d115a22c474984d70d461bbc38d890b113922c602386df008e1f3c89748ad8926004c456804b0e6d22b602380b900961f3c75c85d92075226e42988fb08c2116c48b8f5b11e1124e009889b09263a4c61c8c350056135c35186ef0dc2515c74f843b251e36fc091915d013e143472182bd2901124e009889b1da631d463c84d70d461bbc37094571d3e10ec94781231bb6457404f84f50a1a124c72e489d8dc24a3c9ba915c91373a0c0098035008e012c4498ed11d62170ca1c404b87ea4fc47e1804b0a12593c2244893a6fa41a428e4879a1be4f2a165c35f06c20944165486d9d0a02e473e486b83aa4caa42dc0df2bf520de05c8d6c904342b4720480ba36e45ba3fdc25b1dde0d8215dd04f20de4efc15d80a28fd7361c51a8e588f7f02e475d44fda33e155423f93bf2102429454c84fc892312449bc47bd80a24bccaa495291ef10d4e1a9810e8f7717fc43c47a784324c823cac7d91f422f6237dd5312bbe3ff237ad20b2c651bbe26b8153076e05b456f930e8dcf547c01595a48c9b08648a08f3280f31fec03c4491aa9a00ec83880511ea23d14962881b234a) (q (ReplayFast.packedGroup 6 0x9417084111dc50b863d89376831b03cca538d9b031a0b84278d081198a1b8c123850d0bba522c2fe82c885c3529c17084f11b390b8625e82e10d4617ac39586e089e31704278472b888e1114947919b0a064572278cd551aca037c278418d9b3a03cca5392a50bba0632339c24b0d5e054c4c7463580a21114054845100420f448ec45dd8076088c879418d81e64a941dc8051294206342e084bd099635946cf82150bd619cc447418dabde170420f87db0fa63e943ef87f5258a098c02880dd215206349e144198bba1062309c5c127461e821a5c0d301e6156c1a586350c2633741898e368c6b33748568e6c86970d2c6ce855b0c2610540058d548c2700ec02892a5258a206c16b863507e23d74b0080210f5a10321a5c4150696184c00594031ad1184ea018d4886974a9416b8d9d258a098c40d855b0c6a0d2c406878529c63592278d3a10f41034e07988ad1b2e034ca4e80251fb23eb2069c0d3118e3b6a069d2c504c64a941dc82d505ae4cec6cb8051119213c43b6878d00424b1499d876d1036098c2288c370c0a184c30b842d01a64b4ca0683d30e562a94732472b882a3f3491480a30eba057439548c99dc2399caed9008918f14348a682470076529c952933b258a088c3b68a691d3522b64568edc917b172c20f48ad99ba365a435cfa920110e3e06e838e8f9b1f3480444c7a7fe131a3d8c5c11dc516a6357824b0f62138c2d48ad090430e1477a86a506c11c6e25e86a30bd639d48ae890b251e458a2fcc41b0bbb1f647f884c68b5312dc25d8a95079e2b0a263c1231e6512462f5871a863b027c09282bd21d505a60b4831d19fd0e66028881b258a4bcc8d2817301fe495218ec169063a124405c8399189e36f21ccd0710731124605c92a31ad90df6090847706f90c760b4831c862b00e40439031275a124401080a922460c52248c1bd2c7223a218ec31d082a121c26e84c710410c7618e8415008e0144a53848701e622b401c907126f23124962881b1e8a021c16b819305ea0fc42d285a10b521034248801306623cf42ee42f580723ee42288021085a21aa032c81b0072021c0c99363294e10540798c4905ae014483888ef0632028c7a292c5008e4de42fc8b2b07e24b542d484910026019417a45f99f7211440e986050c2617e2456c31d082a011c45687d91fe243046b948adaa060764747487181be383a41cc0ef10710c76079831d0f3f00e402885cfa58a4694101d22b00a2529c101431d8b9e1054243831d09ba03bc42780df1ed1173e07985cf00721e7a430ca55215d217e58e8e928f3f0144a5392c5103646940b78203a5e6552416a83f11f72080a088c05122fe05ac0a2922b02224b4c79f820529ba043c00b9068822301441f88fb908a2120408845cfa54635ca263c4c71c19076620a85b50b9e004a0b4c16903b2100e05c8d0e825704ac23b84028e6f14ec782879e8e4b3ea404046758172344a0ecc16900a219d47a28039133a453c7fc8249010e028c08c84bf043e1cdc697841103b1087e01c8087103601447fc899d043d1c562088cad0b824e4a33ac169254632f231ac451186e184c30b8722889b18d43f844038a960c3c20194d683f713fc80641d98146334c2268cf6833b00b438a953c82d3121c0ce816903b23d1401c899d229e0924962881b010e0a44147860f0bb607ea10fc0ff043e00820fdc0a30b8207ea0ecc19d02d203cc39281d8816f19d405b483981ba20ea392c41501e605a4392848709ba3f64410c0ef01ba213a392d2a505ae121c2c3933b258a1db422886170c26206c61b87250ab61c8a3b6c05107e21dae96996010df11c962c392a505ae10447dc84510c2e10b43b5876d027a1c94978476d890e4a9402892c505aa0b5c20a914d25a6587ca06802107a648a47e692d88ed7161c02892a505ae114421686170c0a3ee4243933b258a0b5420a8821229a4b4cb0f940d00420f4c9148fcd09b6194c48089050a5223fa395c40d229a0b34553857310dd1c963ec8ff11e66366a37cd5a908191ae6284872483b307642438b7d1575160e85086750b0509be16b82d52c3d087e02892c5103609bc0b9961e83b34cec02894a11ec24a941dc84870eba0574051886310c20b5c0ec83250652217c88b88710586074c123872b0d7105a620a8169043e1db410f876b02d1087e37c821f10711dae47785bb08221daa3ebc67d26991db6930930721b105a63b68168843f121c7ea821e82d3104441c8f45229e092462e8c6101461f5c0b4906e90731be46c24821989e350a3ebc99d229e41c472c80a3089a37523cfc54b203e44423b6c4bf043d1c968d5863e8df33ea4860419d833a1be439292a3289a1d7e6ac899d2806380a392d2a3289a35648a78e3a8df3369c0ce83988c83037c0c3876d0ede1d7c7d2924901ed0e66a26906e833b06749518398881f4b14137933b1036014401c899d1ea213c4010878d22460fc48a4932a873336748388c4f1bd906760798da7131a05ac1cc8641033a26746c28bbf1a82103c92f9049098b090c051419d882a03cc1cc8641131a011c243872511de3d4408c81950326176c37c80a30d0a067426294031cdd1cde342819c8e4b500c6b246f9a06217948768f9b0e49190620a80470c8226746cd4641882a011c6cd898d02d63fe401e8da7082a011c47780a31d7e) (ReplayFast.packedGroup 6 0x19413d81110d5e058c04992c5234a552c915820302ee0f44a2241638d5e01440a98095008e0144915816307e218942284111882a011ca53800500ca09ec117805104ae0444962847f081a4a3cb0085dd07e23ee410283d3114e21ec29588a88223014420a804723f60df42e58612800b00140ce8415008e0df4032827b05e6044421e9011104510f6660871519750bce20a804700a2019413d84dd0126552421e88a507e215b41794005882a011c96282630b960df4032827b0bf216ec0028d252c822092309ccbd2b9a2d622fcc5bb26ee32ea2e5c37d00ca10446608cf901b23cea2ddc065083653cc3ec80a31fe24ef451d45a980a2529c6248f51258a3d1416b936305ea287c48145a18076420402894a70b4216741f8840d1f7255747f1451984f6096c10c9144896f171ca7893ca85971054032827b008e00ec3de42c99eba2cf428f81ef03da0b5431d8251059102be41e8885015e21f2102c3dd247a00820b1c0472c024b4c79f82050c06058c13c94dd04ae0b4c1bd86af02a60b2a07ac0650432176425f80f48923019496282630bb210aa1bec5d900c90a2613d8219045e223a137c1f91695076612588210d4a17ac4fe9228833b12fc6904169a4562602072c47f0296489c44c84b681a709c49664079a3fa061a036c54906f901a6028881b130203344ff911a80cb01a467f806900f2034c0328415008e3a3c20a80392016011c0ec80dd1c1a152426680e480cb01a40b4806d00d2034c0b48079082a011c74580651c16172c2a484cd01be039620f87d90fb63e847d287d32152158427a85371391034e03c806901a603947a7939f082a17d401c900b0ded039601c900b01ca08bc0ce955f0c72037407780a31c8e085415e893e833b21c474a8e490c26383a072c039201610542ad85f500261b44571909b09c60a22069c06902d23a2205ec0390f7901e6034807901a6039484080bd082a011c07980b91ada30c473e89830b96141c7f1876d2bd50396034807901a602f420a80470ff620dc05ec415008e3a3ca538d73017a105402381d921020094079900926ee1d342008fbd0ac213d43b6840b08fa3f8c28c87e2817b35cc20a804720121d347f88fbd0fb2076420d8401017a1582069c0691d2210442fc8d7280f305a40348d71017239e40698415008e3a2c01292c504c6152403f874d0e921e2c7d2807881a701a40b48e8d082217e46b8406980d205a4069826f033a124405c8415248a13d402380391f823414688899d01ca33ba248cf53082a103e68781c91a55067603480d3033a02e4207441989ea260a207c415008e0b8465b85cb005642b467784191305067603480d32936067433a906f082a07243188cb6833b01a4069867502d201a4069819d04de03cc05c841516fe32dc688913319de103c68283b302a6092c357867309222084a108a8b1a290676695826f0b76151c05c8415196e0674677898309ea41942b081230ffe529484b8090833b418c0ce82630122048a207c18d0276332c0b5873685c302e4688426f817234320c6c18d1039034e6d380d300d209bc4ce840f05c200e47e086391ea603bc31a85a9256118d601c8fc1014516a615e911889e325d44be832512f5103e17080391f82103c6858cf909fe0392207c4cd01b64d743f0909f014604c494d42e19ea633a466c8d39128509be6d3821e81cb333c3c095b881a7369c079816900d23484170826f294e13c465e80e519d2034c4d280db164243d4afd40e5882a0394392426f85c232f402894a726764a94278826f05ae4b1431a82630ce600ac051956d19a10b8669487f91979039608c85a92b85034e38d880680d305a40698069081e105402380390dae1efc7e080a30172484c6ea8ff9131a267401e8f510c1e396417080e48daf1b5c4ce8415248a011c0798f511f56236c305910c8daf267405c94031ca9103e6d3806981a605a4034840f1ea63baa31cc2cd088e18e2207c0b91d7101a6069881b258a01ec7a2899d229e3d44124828f16b60a44146821f1ea603bc20780dd0146211c41e88450dae0ca4192839710ae210c03482cc881f103c06f85cb10a5103e3af85bb26b24dcc46688df0fb237dc1949576843f087c20788c28c830cccab8438f823e1d643c58c048697085418e40d381a609cc1c786e1069641bc26680df22da47acafd434b882a034c1c786e104e6011c414816106961cac71a434b81a609cc41494a700a203cc1c786e1069657ac2e590ad0c8211fc3b6464187fe0584371864121021db461b8b2b1fc5190601286411b691b8e1ff86e286973f642e5834b083d1db6012807f20323fc433c87d9204e42fa395c4cd10b5190608e86408dc71f9c6d54641899a1902370c0b9082a011c6d383fb1d7e3fe400a898d02d60f6427a85cb0246419220cc4f504cd0e3e0698da711610b861878834831b3c1460240d381a622c420a818d226602e476080b9071e395a0c6c0b91d8210541fd818d063613d4170434ba2f21f62170c0b90f9a3afa0c6c0b9031a337472c418d8172309c75f40d382d203cc069834b031a0b8420c94a709e221ac736958f1c6d17e62e08c228833529c278802500a24a9499d881b05ae09bc0b086350ce617e4804874d0efe1b8420c93770e36028c3938e728dc30ffc3f38dec8bf310442e085f88bbb503479f83d485c3)))) (q (q (ReplayFast.packedGroup 6 0x81c318951f1af106160028011015603540c28415009248c492c405d8ab6017400280352abe0764840850d198a17f41028c3083b3001401a955f030b1054002804920de10443188d5f1d4235b203ac0050022105406a8049015641bc0ec80751cfa1334a1a82bb0fb21cbc6c3407581aa02ac03a84f5030901d600881d900ea4efc00280d501561704992843b26b21f643f08fa10ea6427c20a8005009241bc05184cd01b604c4a658641000501d606a80ab082a0014024906f0b824d643ec8ff100ea081e20a8005009241bc7e58d6c83b30354008858f01aa02ac20881d90fd639f20ecc415000a01248379465030a13fc6af4185882a0014024929d20dd03560358004802302ac00888b70156004406a80b9000a01ac73c81d9030a360c7a788ce83b31054002806b0092386a0c2c00500d621e473c40d5817200440558415000a01ac024906f1cf23aec03ac4cd03b1004605c800500ea02ac20a806b009200d40088f451ea2510c0c2401181560014008806b1cfe1054024906f1b1250eca1a4075817200440558415000a01ac02492611cfe3b142e98074802302e4008841101561054002806b009241bc2e08207287a0352103c005015601ac0088415009200d47a28f51030b01bc20a800500921374930906f11b2028c1c98e7a81ab00142e08415009249848378d6d01aa35e203ac5f50309004605c80ab000a004403585c108221054024926126c900460558005006a01d40089443000a01ac2e0855b08221054024926120de35b46af93cb229a1f643ef87e1087640fc3a987f5213e199c06d81330b2e063c0018a170936198c344401188221054002806b009249841038f51275a05247208e591b5e4f2c23b8010840f1054002806b009249846b68d8703b34f2c3ef87f50b8e104413494c5269614ac25b4075800a00d40ec9443000a06fc055806b00e9076605585c108221054002806b0092498420b87d90f0a4ee44f48e7c80eb1054002804924c235b403a93ca833b076426d40d58c5e4f2a055c6df0009019679883da800b035419894990662100417a8065040e035400285d304f6156c20a80ab05c22e1c9348cf5258a132c2d08012815703540ce8065040e0014962826326b61f647f8878501550cc603280050ba61d3c411820685eb0b84032827b000a156c20a84cb05e717d400942e1840e208c03280050ba64042103c20701aa100a144d4c50a560a1a103c0d5197a001403285d3040e0a247a982f305c24d6c3ec8fa129ce420402895ed294e1e6499542f381aa133467242e180ca4d6c3ec8fa101aa00146678cf48513081c06a800500ca174c13d855b033a0a2402895ed0b524de2144c41509ba019406a819d26b61f8484f87d91f42081c00285d31e1a333c27a828905c20bcc671951f1a0d0bce48880a285c34cac028927912060cc4206859d0b3220a499f83f08513035467a42078072001403285d304f6156c20a85f500261b4484d82e11ea62b8c14484e301861f7c1c68fd114e2081a170c415000a156c032827b01aa174c0ce8184840f0b8410380d52b390b8614487e1213e0354032820719d233e49df951f1a150a2606a800500ca174c95c959d083d081e03280051c7a1f7c3fa87d91f4210442e98f0d04d2531429594f281ab019410c80d51de24cb206ac49101aa22c20c2c61f002503d62288c37040d035606a8f53082a03d405c82e109a1035603280050ba610542ad80f501aa0a24aa681850f2a106a144c0651922001207ac06504324ff414494a700a257b407a8f5305e60b8427e8dab000a4efc03282190ba6106c1fe83ff0802028c187812506a242aa179c2e101ea3d4c0328219000a174c855873b1f4a3e843ed841b080254f46ff40f580ca09ec002855b01aa0bcc9bc40d585c238bc17080f5000a019401c82190ba612fca8190070fb21f7c3ed903f1f422e647e88fa50df60a1c8548bf317ea035207ac2e101ea49e46d593a90232019410c80050ba6152485580dd013e1cec1658fa108764f02165c02721a242a207ac065000a03d4a0182ca85e7529c14480512bda312416b8f45258a019400285d304f6156c20a85a905ea30b459583f125aa004a144c41505120bcc03280b91ea6134400285d30f4d0bce00280650ba60bcc208821904d253ca179c28900ca02e400285d30ab6105475e821905e641bc83888ef1bae061428242f3a73a32a2144c06504f602f414442e19ffe0192165cfff1bf90a26002855b00ca105413d85f50ba60a22008c0110fb1084646581c6840729a4a49844882f702e498d8e9c822345447384005800a05ec17080b902223d3c101411182f600146778065000a05ec1088415008e04446894203882a011c0bd80051a26526c0329035196d05ee101817b05960bcc9df80a300ca02e40028c6300ba10547a9854d20de0ef476242f380ca080c0bd9285059505ee0bd820300ca02e40028d870596318c02e84150fee1534762417b8406019405c80051b0e05ec72c42cb817200141018ebb05e602e4a268c4f05950bce05c80050406361c9518eba85973754838906e840b104481a8baa840710540029133082a011c05c80051d82001403280b91dfe395a0b1d6010819001600284911a510016002805d082a011c032827b0f3d04460d98824800b124402e8d290596001420a804700a2) (ReplayFast.packedGroup 6 0x34a2376c107034513260a4907483eb04bc2a490650aca1bb40fa439b89920e6a0a8c1512ca522e62e888b893cb335c33f8cc889cf10b427349e38cfa27224f0c6af0946453412b49df8bbe153c4eecba10fca36a24edc2bd15f5275ea108f3d2655273647790410fb11b8637085d284ab11dc2218255030500462218010919b16d42e880128dc3170434288cc88d319fc34286e0818b2224448846308ba11a44428887018a20f24e5c43b1195272609e84431d564302165c7990dee208416546058c0a56424dcc4431371271e0248416938b012432049c389fe08547894907a18e467a482c67d120e4f9448242cb88860b2a4dfc5e31ab5166685d8e1e87d700dc50183f328be18dc01c844905ea10bc2cc83ea8597037416549bd81ba33aa4ddc67d1ab526e62e488b8934b1724812498f8bbe153c45883590af9261e2f694968dbb10bc36e47a3a216103236ed3330dba112239ec73d0f45261606d884692fb04dc7c1497ba85a080a4bbc5cd21e11dd609c84c301b6110c3ba473d8e7a1dba4afc5cd0bae34c22ccc599081924062128901084d250e81f868526122c8a120c4430266130c06d92fd065e430412084750e9606fc8228f2b13ea063c344849a927f4eb4754492189ba213c48fc4c30dbd246e5dd8bbf21911dd61c9952487370e6c33e8774923313fcacb405d8986017420a490d888604cc06d890c921f1fa45b4490dab9243fc91649099fbe5342481d61d265524062f184de91ff50b491042418e6e04bc01580db0986430497e874d0e921d2c20384710f1642cc82281b31852061c7cc8240866b036c19a48fb83ce1342090c121026e1e62478c5b7122523ae26180ef01b62382474c80701050bd61f9933905ea0f62473cf3d28420f52472d1a7059a18ec99548e190a6237e4248421109d113622680b891b340fc8d6835c91af060c2e3414f829e4b9a46ac8051e5602e2467c443119d23262da8f931191234e09f88ca919f533c3428dac8143028400148cd89fe00a410a94d4891f53ec247406f869e01ba27bc03b09ed232e0139288838b17340e248c984f6004a463c40b25fd142e209850a917b55ac023406785aa019a45bc48126691f2e3e5804691633c7402344238846011a456d2fb008d22a678180468bbf177c023448b9fba122a3a3c71f0e8d078601581e0914f111c54c48a580764072100c4310401073616f81cc8fd319a435847a5a8423cf4861472d89821e920f8c1ed22a607c218bc483062d003e342813f09321fa43f6872d2166003c05a48998a2a385a447c515164e2cd4230898689cf0fcc99c84e707b121f665e8d8509f6366a43dd24d00c121e6ae285a890e3110c4388749216621ac06e864090e303f429d486b81fa465c3ec47b59bea1ed4703437b86f625da165c09f059509d607782748a3f17a446e442d87e60c6c01d8cab2672141c216845105ce147c59740eda62a03b242dcb1d155e3aa241bc4d32bb109962f693f883b7104c0ed4237846e517a002c00504c90fbe00283ee81fb001407e4835800a286a152c005054920c60029486904b00146354821800a2fa240ec0052b31201e002958a8ff70014a5847f9800a2f7a3fbc00517b51fae0028b808fc7001476a47e1800a2f823efc00518f91f6e0028c708fb3001474f47cd800a2eb23e2c0051b251efe0028bb08f7b00146c847b1800a38aa3d3c00518fd1e860028cb88f3f00146a84799800a34f23cac0051b291e360028c848f030014640476d800a31e23afc00517fd1d3e0028d1a8e6f001472f472f800a3aca395c0051d9d1c960028ed68e3700147144719800a3a1238ac0051d0d1bee0028e808def00146c646e3800a3b22370c0051d991b7e0028ec68daf00146c74675800a3b4a331c0051c4d19060028d188c6b00147684631800a3472317c0051d9518960028ed88c3f00147414613800a38222fec0051c5917e60028e248bbb00146ee45d9800a377a2e9c0051b61172e0028bdc8b8f00146ed45c1800a37622ddc0051bc116a60028ccc8b4300146e84505800a36fa27ec0051d6913360028eb08997001472944bf800a360225bc0051d5d12460028e7688830014629443f800a3ada21ec0051a2d107e0028d1e883700146704417800a33ea20ac0051cb910460028e42880700147314401800a33c21fec0051bf50fb60028e5a87c700146b043bd800a39821bec00518390d460028d6e866300145d9431d8fde245218ac04325550c4e2f7905885eb50b41f142e1807247b47a842bb81ba0c72103c7190bed081609c918881ab00acab640bb89ae06aa05cc4430f89004615e8477013e02ea002c00522021054008804701aa02e475f41d9862a056a0bdc44110610356002817b01aa076420a800500920c4c83741d983b222c420a800501aa012483785d3099a001486d902c83b3105400280d5009241bc26681d920ea405408c8161239e22f20ecc0d5106d05ee20a80d500920fb2055c00d1851017622182bd01b610fa008c415000a0354024805d002202e4055906f286e39fa008c0ab02f6001402e80110172349c6c4417b815602e4002841501aa012402e906f1cfe17640bd90a72059061635184d70961017605c805c80eb469c16684472649017603a80ab01aa1704008805d030a3d3c20a8005009241bc20884cd083e1f643f08ff1213e)) (q (ReplayFast.packedGroup 6 0x151c15c80bd0ee6063c1c882ef0f361ea4416882f07ce08fc40a8596836b1fc43f68683017906c613485bd0a8e00bc9dc85cf0f0e3cc43c990b30ffe0a1c00181c10ac102ae00082bb02f600ac411874d0e921e2c85980ab1e2d019602c8001057605ec261806520ea3d141ac85f511921374181801280cb000415d817b098601943e285250bb1019600082bb02f6062401a81330886036c0328799040e0cbc15c81e080cb036c2218035098611dca6892fd0fda1a0c03241898986177429287bc82f71ec438d910111f5048612087bc80cb130c09080650f3211dc13487cd0f7e16f42a381b1017a0fd4a0687f107b6144c844849729a23cc43e88f7f0b2619ec8dc8373036a05ea032c79908ee16f42a3818907c60fd403293b883c3020405e874c8003016400087150c2604cc0f08c0106a200ac0258491104a104c03e87450e921f0485995b7057d078600086130266110c2618059082e009c0f08039191e141423b847283c3184c1a881370986105c06f92a10e921d2c7d2904503e60782000c0590cc60b1415d8c0100961f1425f85150b8609a42a5850b172e000440642c58cc6130c2ad81370576110c06d92fd21823e0c197840708ea1d343a589c90cce05843c5904521a6063c13191110d110aee33182b781de036c4904207a2b2174a02cc7d9040e016438a86130e32130c342854701721fc47de85b70ac5016610380590fb2198c2618393056e0aec01890751e8a17d403788c909ba2c4215dc7d901b60aec39e874e85770e4c09c84c312861d5215bc7bd0f8a2354a6742078c3e01643ec866309860e4c15b8045040e44dc018907526aa3d3c0378fdd09ba0aec472889315ea2c3c15e83bd0a2a132a15dd4a70731081e3ec83930272130c3e2815f0886036c15d942d0096147425f85c30a2a081a15dc92b112a27ca15bc663057603bc06d9133056d0aee02886630fb204e406d886301de0e4c261818f0ede1f4c01c82b70a1a453421d942d059211aa15bc8352431081e50e89f9040e282a02cc7d90ff60adc02c86130e32130c34289c880b31f6402c84c30dcd01663d880590e350ade30f87d90ff602043a59045056e0b14040874d0fea0aea162c4c32a3d0ade3ec87fb00f6057c02580810e96411441c82b685771ec428584d0856f106c261881b02c227b20f0d29b0921003e0078049002310f437d917d0c5d003e007801111de1b5a0d8c5470f3212fc23b83cd082602f439941898f320f8c25f8477079a104c87d40bd84d216f47de8fd10f163c3c1438f1709ea1baa008c0110092190405e861e828342cc04d88ca817b18d405e872a81cf1e2c18640bd84d216f479c40298b7a09a43648081071a1d343a28fbd1efe550c97c4011801e00440148fe500921e848a6942d14d2462c1a88331017a05ac1fd803b229a143412880511052218496984f9058902f610c82ca80533f941a880490f421f141f1820f01ba49449dc40118092004431880dd088604f4a0a90c08023003c008861f04a214348a6803b087604f4015854b04d243043a687490f1642cc11e800d0362452a008c61f009200448ce8400802340243a6878b27721052007c04903120044007862f0df610f401486f7017a495c25b40298df6012421e807b01fa1932007c7d90052003c38a87c50fc641c42ec80bd01ce4122007c7d9005201240a08351138e1c6483880dd0886009c2a38505017a11dc2488413001d05063ec81410d0a533c4028f2b03c21e848388443027e21e20f0c7d9299e200c85987ff1e6207820a0c7bd20e222742ee40298c6a187c3ec8141009200a43a780598a8e1a142de8fe0805340243a68fbd299e1caa008c7d90092016415b80290c620ef43e287e3004e41c4342813f0022176215bd3790ded00a63ec82b706a210444e3871920e200a409f86850022141215bc04926f21f643de83e30f42533c06e8443100642cc43540598fb2012403d80fd00b20adc43883bc80b300ac37d843d07da0fbc041820f01ba1d343a4877f1f4a42cc02c805a856f01ec07e802b0fb20124041874d1f7a0adca67887108210ade03d88710e6d06260c482b70575173e3a98785245e02d215dcf4f06a201243d0917d0f890ade7a78049056e10f407e90090e923e94859914d08764fea15bc7d9009219048a6843b004a050406e9415010507862218f17001a234a0c4c7d90092062431887150c5e0ef40f087c520e21764108c09f1fee060a0f0c20f2c4e1d343a4877f2166110c0f041898fb206242e782110fb2012415b86f70df610f425b9071041e010c15d85c0856f08443ec8049056e1e8420b9071113a16a215bc7d90052206483882b70b42141402180dd041e41ac9dc481986a212fc10780dd08862004867886a856f301415b878684231f6410885cf87da0f8c2089071113a174a108c9c500a21f6410895ed0072173a108c1b300520d4410793b9057a51ba0c6c20f00523e943bd821083131f640248189031a27c437d843d096e083c9dc8fb1103127c6b13874d0f164ee44e3902f0921062602483ed082210040a0802501021d343a4878b21663c5c06e8188831b01ec3ec818d0df603f48ac418d80a2152cb13874d031a1e2c9dc91110a0a098c8bf46e18dc216a24f5c43f137212da431c7d902be0e4c431904b107527a62a78b310c7d279e5c38b890d72) (q (ReplayFast.packedGroup 6 0x6dc17681890ca242920c4d64d2aba4534864848b14820b0c12e8fed091d04860c480a5229a01ac09040c180d6012406087188313440405f80a5229a0014035804909ca004c06782bb1692143c79e87e913ba0f940cb855710ed04863688012819301ac02487df0ebe0cc47868ef92789030638d8121031102fe002800080e701140358387215e01ca052c03507ae0014000901500ea011405287b7017d02960358005009201d480a8001008e030412d83f5006a011481880a5019104060808959159e119c56441018202255c2308acc8203116c22c896081930adc0ac89d513a6116c22c89252b662762060c04520ea47840ec40bf8002011c035804902ee4784395841500d602fc11d861e817f00b436b40a5819222ec229407580ea0b9c16b806b045a00d4060965080eb0014000914d05d60b9c16b8005272a00d4035804927e20f747bd850f09ba196403a840b23be113c05286d10026040438787050b6606f405f81d5262a1b0205fc06b0092325c16b803507ba143c32c800509ba44dc0ac804506c6479c05f86c0837b19dc9ef4101a7e200d41ee9395229a143c002806b0092137416b865900ea102c05281011fa6411a080d39505d6477c205803507ba453417180450cd21bcc3d18321086e00848f381d506b644dc0ac40a580d617dc4ee407585d60b8c16b806b0092011420690a3014a10e406680990b3a169c00986d10792030a002c101000a0b5c035804905c60f2401a8ae30bee01d403585f700921b3427180c30ce901d616b806b00920b8c1e480470026138c6d480c2800b06f402386d102020bac01a9325272a01ac0248045000a1a9ca2280130e720bac17382e305ae42042838fe3081a16742ab90a301320294a3a848a800b040417181bd0b06011c368806b208e00142ce8012800b01ac08082d700920b8c1e0804705d64e54206919f08fa11ec554818b04c201d40ab8004837b1b4408082e7006a4c9403582f3229a140c0ed81bd2236434a0edc06b2455040691a803500d60afc08086d10bee2b8c162806b00921b441e382a516362c2c0ed84631621076e03580490911040615f87d9006a4fc4992939500d601240ed901508aa05dc23f88b705960c0c8a686a30a06142403a84b902020c3403781a2861b2abc637919a8607011423f923100d61f64992801310ca1c342c1825d09722abc07f91e700e90b2e022847f246200d499284f5272a01ac5a084b30d261a7c351811901fe004c27585b50c3a1f7c832833083b740540358e93006a4fc421f8ae30bee012415f82a5078e076c39285cd16162c6c22c920b1619076e023914d0c4a076c20142bf80d6012480a82bf059217dc165945300250b2e035804902ee4052164c6a7288a05da15fc06b0da20b1432782be858b162c02382ba857f00d43688ae300d61b442fb89168577175c2e48718856f0adc091879e856f046c091879885130a2447688fd08ce2132144c28911e61184425428988b6116442a428789a20ff40ed87b0848300bc11dc5cd047508fe26180db005e110c25a421f86520cb44b542118bb207242d0400b801613f2103c663001618d20f0c7650ec61e2c3a5859525b506d60238000826704cc08d85c0836326cc36989b08357019c970902302e6137c111898a833b2644285417b9a42161c6a28000811b02348cf414184d6028a07ec5151a1d03562a385b708f102f633495d6816708541de40aba91239ea03cd28f2921000600086de801f23bc3ec40018002003c8a7821f00f241c402a899d04d61f6402e80a18fc6072439740798002003c03c8001001e087c8a7806b00aa23bc4ce87d9103a02ac34280b30b5217643fb87f90b42174c06e8443079a010c15e80a0816711dc221878881571d3c2ee872f0e6e010c4e6407982f2230a007c00f000101963cf87bd00161f12007c00f00f2021403294a900a901e636b806b0c8202ac06d813709860144950874b208a01e2055c00f0cc502163e281c9097d0196035840e80ab1ec40e484d08053198c31a932f0999004606f8920801f01ac007801100aa4cec0b586d70c821f3c09e8443004a0c5c3958029010611c43a480850282578a02ac6d700d6190441880550e56133446b87510ee218d202ac81b02c20152007c011076601940b58145001d019636b806b00ca058440d86410c6a20c446b84cd0eb615d2032c64100ab20c446b880b0b8d004607e80110dae01ac320802501061d143e086352676012ea4484cc80231f6403580110f4208443cc401180221f3c31a812b0b8d004603592c504c6004406a85a8802300940084029899a0f343744011aada171a007c19d0355000600780010052004402a84b70df645a431740298bf21bec31786f7025e036c015804b0dc6151c2de88231fce3efc3a6874b0c461e2c822932700ca0c8c01480f10d924b2c1c8868c80531bec2fc86f70dc6208c3a490b30c5e04bc01585c102b2027c05982b90051019637d85f90dee208c3a590450fb2247ca8f404b80ca1bdc01585f9025e1bec317804b096e48040414065856e17e2000c0010c3d01660f987430ae900060078059057601942648635001e000402c82bb02f6019409085bd0a8e00d407884c30646110c09980db073602ac13481b107c606d424d84950cf60ffc05e80030eb23ef47e887f50512158205ec2690b7a) (ReplayFast.packedGroup 6 0x13146cd825f080a0344035806f15ee35a4039c027138501be19d8cc31b16084c6b540359ee220247978da2806301bc20d400580ae03ba001c073008e00040188037000648c40a586bd08fe15dcae7809b2489000e03980470002000c3b68590800709341918073008e000431c800508763d4c8a7822d00de015c0778035082a0904001422d80e6011c0ebc00103973d4c331403180e6011c0008f53229e09340eb82530396015c0189101050d072e1268073008e00040e58f5103ae094c00284a508763d4c8a7822d01360a1c037841504c2000e0018714850f011c143861284c301cc0238001039600140eb8253049a3d4c07783230c7210ec01a841504830e3c037422d8b960df43f58bfd071e1e9a0ebc073008e00040e58005088e11147a884af1ea6453c12683230b0a1604281850d234e5454120830c800b01cc023800100724cac00283d70a0614241fd94a718423f8c20685711e89072e03980472426000204dd4a72a2d01ce01c914f049a0c8c7a7808700e63d14117919303ae4cac0e5907123ea239404d8261085215f426f854f045a224c04b860f0346267c54942af81b60af427889710a4e25ca152ce110f6a336a130c3230ada17a420683c70dd9072e0eb932b1e8a00e4043824d064609842b6840d094a10bc53481cb02b5098601c80871e8a075c995809b1e9e093419188e5251610a425582a4813715cc2bc84af013506ee00e81bb10e5075e7a28571081a00e40438577085212842bd9193229e01cc7a7822f049a0c8c1308b3117421f9461e8ae520b2056c31f80f311a2075c2a142619e9e093419188e51e8a15c42068577085200e404384a10af6098494582a582b606840d142619e8a15c42068039010e15dc21484a1049a0c8c838810309be08b404b424d8072510c051424181e61e9c750837c845b17a428f90590072021c8a7822d2cb2024ca6e827900360b9416d815b022e102c4c4422da456023c4c0887301fe07fc01040738072405482388bd07f201ca0f8c3891b5102669ef8321070602620b4c1690129076e95686cf0712025a0ecc6132ac213420e6c873009a05dc43a41cba0e212120cbc17b1a49062629088c682cf086451f409da4b60272090c02f041e035c91f90e0816b09ac461409d878e4eaa04dc6dd081902062ef92a8806b00342e980d7057a000c4a9824d0a0900363208005031204849ca8197001a1db4483400d825e001421d802b01021d343a4874b0f1642cc822803501b602d4006809b02c2247c0c3409b808e1b8ca8c8096806b04bc040874b208a1d24859802b000a50b40cb80f1006a10ec02280db098630a4197897d031e272404d809d02c20dac0b38021012e1da491d879d037e0bba0cbc17900f60adc002843b01021d2485980db0056474c2e34121831204bc0cb81890242190404080db00d61d2c822932705e5065e0c4812f0c6a036c0e58179032e192417582d9027203a428a8932832f19040cb8001000a072c833928f233d048632080010396065c03581890e2a036c097802b000a10ec041874d0e921e2c85980b50136003409041978c8201ac0c4807b000a10ec0bc82b7032e19040c4817900f60adc0e641cb8312190408c806f0fb200040a681cb039b036c01580050876020c3a687490f1642cc8e980b5207a17620e5c06b000a10ec0cbc5050317036c01591bb23a50626320806f0fb206240008d270dad0626320806f0fb205e40c4818b07c6011c3de806b04820d420c5c035272a001483a818b02921eec39c418980de1f649d686d682cb18dc514410586f64212063c8a52102111445383cf0f221532037c641006300c4191806b00de105406381050726059436b813503121b9c26782f2831300140bc806b03120bac16c8c6f01d2097406d8954831300cca5e806b114a229c1e781b904ba07c20b2c415020a0e4c06381650312011c31a41898b8609a486b4165a2b6011c3e29169097d04e6a538440820b01ac30f40c782f2031a037c03102ca0c8c0bc806f0272057c0358323036a207a037c033297a01140358005064605e483a8f4f02b63d14037800114d21eec26e90470f6e3d7c85081cd2406041448f85e082cb0fb403584110002011c3ba873680630c8c0bc81bf00621904000800500d601140238a6917f23d7c12c91a51e8a428409c815f06d100c60bc8641000a01ac0b2923120ea00c4257808900de0c8c0df800517f2068c18c93cf21a505960358323037e095c19181bf066904e609a81390ded0486ade9298819317941398ff9012e3bcc02681751499000e15e8131005e083c06b80c10006070c3ab8009280d030606b877d0efe1d5c3a095fd000e072a05fc549122211dcb1640ad9f7620ea052c55b119901d63a59045099e532a002c06b0092011401a8005014a01d483a932b1e8a40549d681d5004203fc0ad4075806a40dc052914d000a01ac02480750bf21bdc37d86e30b9a3c344048f2f1f9501d609085b5014a4534002806b0092030403a837120ca1e7c3cc84c31e1a110c4844075814a453405f81210b6a032403585f7151e440403a8005272a00d402480450f6e477ca7584dd08aa22dc0c480ad0e02167c37e86c314820abc9ec848e815b477c45b818929d645340b280ad231a4f5c12e835706921c7a0c4c50f2149059645b94eb23be00d4010955d02ca))))) (q (q (q (ReplayFast.packedGroup 6 0xc5600181bf04f650c2186c003037e2fb2137c215043237d2107c26f05d907b66c38cbf1ace084c6d041e38d0a297452b832514cd071e10c8b70838b0bfc9bd8aae82ff048c410413d998e07b2090c1310276356a08dc05701be26f204ec5490fb9016e19d8d2d01ba046c71c867500b63a4c04e8e6f23263b0c1098ee7131a0cbc2f382730659046e04e8e6f067634b410a802701ae046c75482bd27aa1df43bf87570e8248fcafe411b867634b404e8e6f042a450408d8d9f025e0cec7998d2c823705e402d8e93016b4ba405a405b813a39bc19d8d2d042a09ec117805b280238e202dc05b1b3e0274737800311de3d4c7728ea9038a3b7a02dc33b1a5a016c71c864d027a048c8308ede80b70cec696809d1cde009c33a812f1e661d2402d8fa50f663b0a02dc20f01ae009c097853b0e9a1d243bf8fa52166016c09080090876071c27a9346813b19d404e811b27f10276761809d1dce0cec18a8d2c8237027408d8d9f133a3d3c2f9411b8cea02740bf811b067634b40bf8e9300f6027418b417f82fe3b7c04e8ee7067634b401386750bda00ec2738ec3238a522471c87c320c23fc46bd417f813a3b9c33a81e31d2617b4772842d067634b47618ab708e205fc20641e380f60274773833b1a5a0c3413d809d0cea046e51985f2813b0cec6968675013a3b7c08d85e71d260c7c0f18d9e863f19d408d85e71d260d44772833b1a5a16d404e8edf275a0fac7548335089a130c71c411b813a3b7c19d8d2d0cea046c749831f1b3e594c21484df26c60cd218fc11b1d26027476f833b1a5a078e09e864c8237027476f833b1a5a369c139809702fe0cb204ec6750236179c749833b1a5a037404e8a9d1b3d027619d8d2d01ba05449d6809d1c71046e19d8d2d004e328c6508675258e38e41b1855702361d247d288a507e607cc761411b8cea4b1c71c833b1a5a009c08d8def03c63f246cf411b867634b433a92c71c72035c01380f10236020c6cf93ad01de3aa418f95b086c70cec6968027081a467c2388def02360d8c3a487612162020c187893f1b3d0d8e8cf8def081a11f423d833b1a5a035c0138ca3194242cc8e9843b15510d467a78d9f1e4211c42a785df1946328445684bd06a24bf476f435188da175219dcd450ce90cb687385ae82ff0cb4243805709be38e406f84c302fd0cb6761832d1d260cd485d8d9e866b3b0c02190711bde009c06e81830eae1cfc10c8060865b3b0c33a832f1dce0cb4a448ee50f8613ec7f88e6f201226746cf432f80ce4b3c2f382730aae155436585210b610cb62a98319116637ba18cc40b25c205ac00d8097022e0e04af14317861a3b9a024c41f001a01242fe430d9d8623dc6cf41bb91022dd445841898256000c2ef87cb0a9e3c84598818903760fcc51991d9084608bc219830d090a180422882d70cb20dc40ac89c0861b0fcc8ec843308fa11b4b0c8abe8377177c2a78b311e4206ec23e847b060a45745c3921c860b3c842a787cb0bbe000c4ef88b113c215f20ddc003037632f2181ca69205106ee7908471025633949b58d2083132f4c790854f0f96177c0958003086a22b445484df0f2e0624049810b0376220445886ff0d4a16ac12b803b162d06ee2ef89e907a63f720c4cf210902156c4f380150bbe153c5e98f210dba0f72095cba9232604ac2ef8f2103124b1cad492e1002a06ea095cba91a5a193c0018cbd2326343c69580fd082616fc1818cd1060a3c7c2f6806709aa148c6908b6302563d0c32d91c301450c166968d2b0b7e03f4687819d19fd0c0e5d48d2d0b7e464c07e8d0f25c205ac01e809704c642f217ac02b0ca90b9e20590610db906ee2ef854f1e42277c240872882cb111c2228165233606ec2a841898bbe2ea481893f903110b2e173804d10e50b0e28a88f0857f1b4433e85c90c9e194c487419d84d2152c0ce8009172d01260358048850f2714035864084c3179c15440bf861e02fa129c02701ba21ea0d2c72d112e0864744414b879e013400e803b00ae052c9af80eb060a07ba0a5c3cf00764174967903100ae052c21085e7034a10bc12081af035a12940818a690909090600e8a65078608cc82a83491ce1052e1e7801d20ba1e9401d92cf1b520fcc818805708524b1ca168a690f761484af485b10a9e09cc98f814b163a2994a99960e829741740a58e92834b0f3c21d803d003a103401d8429006e179c82f816b034a090408c81af14ca2efc6244241813e037401388cb0eae1cfc03082191ae506962aa8b9b1a6e229c0a5c04d007a007400d905d0f4a00ec1f986f50aaa40c4290855708164b3c06e802704f60864030873b0ea6052c861843b0f760694214803720be0bb40b58a65035e0464465809f1a81069621d801d003641749678da90aae153c205903100ae10842d8808f2bc64c7c0d28a9314ca08ca0d2c1a50232232c58e809f1a8d052e1e784391235034645282f480df054c26a85f3158a2bac1db847d00e22bba01ad061006a01bc12d407182a616340d78a7d0fde4c3a037c071258e16d46b98e8f0a92370c67f8a091b46027c7df874909ea42cc4e590c2806b135496385b520c201aca3393d305220a7484d8095012e4b1400a803d02e22b8c03780a304861014068814b006a08b66948e6b1d7e084c77140358cf200d20a5c15309aa5634460955080df) (ReplayFast.packedGroup 6 0x103425187b88383193c157843b0062070410bcd29117234820e0c03728420abc83084d51712236c0918a0e83131744a60417b870604340bb412b8c025752082c5e70339008e01180fd806234a2011c6412326008a036c4df0851008e07e80230c82041465e8b87171234ac69085e701b209cc6728137085212f426f8ef304c20a9c105802d19ea03241218cd100da028a016c02d09fe0e7c29d40fd8046019c2c3817b0a4603f42db81c11a5a19f40c48d2d0c9e04aa0e0c6410b6e17bc4894189806234b433e84c10c9e06f4ac38188837b2d3c9f28b4c8047041465e821f04e6085c01881c10be208fc2a4829705224f8413185b5048e464c011805b151619e47b887ff0fa2589468740238b6a205c9f2942115c612ec2588b41002a008c08c8471037a024c7ed835d02c21f9c4f24247843e09cc10b8031038217c411f82970522561c47384d527c2464caab86f501de3c040808d1509522a2a11fc21f04e634aa10fc1c1043e339400685e71a56087c672800d0382179c9628add012a005410b803115c634b407e84cf0c9e2cd4ac38b4c843f4b1404a8097002a190410f81c10bce085c84d806709aa2b7401b8ae3171234b407e8fc50c9e0ee49c08b66843f07042f38d2a842f519c32041c18c82519c0338d2d232606746878d2b0a461724327851516c6205c7a18f3d0f4a2bf454b8b5d038233d20cec429232609ec079806728ce09cc7fc8fd7012e005411f4197816e0c820c4c2bf16ca18a45b1412b966a4f9459b40d984e6025c6d385e720ba439c19785ae806303641708ce5001a00c409582470312065c67f8251055e34ac9e2874d1fa2028c2e19508806300c467a82e119ca00340c48d2b05c23394006821719fe28cc68780fd0b86067210bc2e119ca00342f694bb01b23c7c26f818900ce09ec08280f30b46453459686790d3a1c44352843b0556160c1118217079a34ac2098cbd0a8a03641708ce5001a06240cb813708122e24a4f90231835085e1708ce5001a28cc68741fb8b7e509a095c03119e903660188cf505c2339400680d91e3e17b4076c3450b45036606c82e119ca07ec00640d985c23394006818919fe00c42f484d30d46242c9f780d9229a14344198a4881b333e48b48cee806304ac0768641006206240cb8cff042e456469540318c82036401881bf0bd20624051813580ce1a941258c55076a04d4af0412b8c8203642f48031037e041465a81890d4a04ac1258c55076a57840338135a976154c11883071e1504ae0828189026a330206cc105197a03b406c8d21025633fc320821722b104ae32080ed1e3e0b8426f40d98c82087c0bc864101b233fc07684df1e3d036601680ed0c8206fc13d8189032e34cc06c821701061d347e8812b25ae339210bc13704ea3392076c64101da062469540ed826a00c40518105197a00b432085ed00ce06fc125946d04c6261cb1c94671e7a13d418a842705c2478c3c3877b24e6082c1e7919307a6470c10b80ed02010c56320946703120b8467280311a1634cc4c3824b0c9e3cf406d80ef12c10b860958640826b3a8467f4031826a0a1c0184135826a17b49fc818900ce148c1708315012a098c02d8d2b1a1e03f42df8413272d0c5600a8ae300b634ac07e95f2861b467c7c5928f0d720f72170c2af031204d4a3381972c4e17b49fc87450f8234ac687908f274a580a09ac2af0256339409a8cff22b20abc016812b19ca04d467f80830e9a1dfc7e88393037e062406c872705150abe0828cbc84eb062408c812302d64b8404b96590036537408741fb831234ac0828cbd19fe07ec672421f82563392102c6691e4907ee36c8d2c82ab160c0ba8381012d054615e81790986036c10280ef12de1d644b684210efe1c9c4ba4105820a000c694410582aa3d14082819702a2267412480a30d0a07ec2a386850b6e158c40192810ef651220fdc1fb19f104163208105043e179c67f421f82aa19048188f450072021c08280f3084e10a49fc821f079e05444ce8249131a3fe4472942d0f76028c3078195009a137c2908ce501de0ea41579280843f05440aa864127f240c401c83dd1ef610a47a280870ab626741248273131a23942ed80a30b625014307920b032a1c1c3818ce501de036c4cb8685043e204415e896882ab041407980391ea6339400682e102a2519c03381550bce09cc4c684291fae08fea0288bf1ef60f720aacf5319ca00340a8899d0072021c2ad8155085212ac2508903081905567a98ce5001a09d40a8946713ae00e40438155133a18e4913928b014603bc1708f4508420a7437a86c1095e068a0a8c10519fd02f605e846c820b000c3208d29020a0c340a88d21061a041411f905d275a594c0a18119293e1f5c4af90571ee10c365f68104847f041413d9379020a41c4aa681512ca6065c08c823f0146527c4678d2a847f028c669889d1a5d04160828d21047e33946948775014508fe11f93ad19e90416672800d04f603bc0828a31250a594c9d68f4d278e459c4c2410584f600e47a88275244e0554668928b020a00f40b441059a56339400683f301de09ec1868d0501b60c3c1c9826912f204144b3430da11e1f1c3fa850a847f09ec0df80030b1e08fa13acf53046e3394212800c847f08fc13d963f037e08bc186827519c908fe1868ce5062a3d440a4823f19a1)) (q (ReplayFast.packedGroup 6 0x484c830801f00d6041c8c99061026a03aa084cd8510fa14540848d64826b193c01184cf1c6e387407784fb0a2a03746ff87a5135d03ae011906101ba03aa084c7a5166a10845a6410780d6008c6cd80251dc6193c9948067270601ac0118e3501be085c46f8ebf14fa4dfca0640eb81de237a03cc04d02e6024a029c27b01e6014c049801b002a10a403c80eb0d7612ac1ee40eb80f2014c04b80930852007400a801b00ce206c29183350d9a007c26f83dd284202f4205848309e64c7c075810f028a06840cf82030f7618ec8a1830b051a216a075c053012610a403c8015066a019c40d852309be0f7400f801b012e02f4241931f28420134035810703ee0eccaba935f06ca0a3454940bd822e02dcaf14079803e014c049801b00f23cf42148335233e137c05e810f028a068435b8180817b014c0498429003e006c03c919f09be103479e833503ee0ecc05e86030fd2060205ec053012610a400f801b00f2467c26f840d066a07dc1d9957509023cf4026806b01d60b64102818080f3102c2749451022d014e00f833502e605ac03c8053017a467c2148109095a430c03580ef09d23cf403393830d9a008c2ac8609043a04d408dc11b044308844d8894f0a6226b2110c221129a14b44a842218a5e14e44d74109a33e007c34d8221218502f60b5806c80a701e40b58173003e01ac077805300da467c08480bc826b0dd443440bda33e007c05e812b0ca5042600a961d07b902f6909919f003e0cd404a8317051a0a3c12f830b06ae5112029c06b02d605cc033946d011e01b403383350d9a007c8cf842927060c5c0958653017a0eb4029806b01de0afc01140bda33e04ac329961d02aa02f4166885b05fe2a4a03cc16b0852137c255807900364a640aa806b00ce05ac0b9842909be12ac03c801b253202dc047803d233e109c1e880870952464ca1083350d9a007c01185590c160bb41d692f5163a0aa408d820b04ea00948b5806080f305ac21484df233e109c1e8801f00f20424332802080f305cc19a801f00ce05ac21484df233e0c5c04a84ab084e0f441e784a92326148ca1086cd00f2021c09a821f051e0dfa09ac06b00463aa4090811b05bd01e6a1083ad25ea0d7c1e28a92803f0cd42f68f1f27ee01e40b9816b003e04d426f8987079e514a0f4c4832331007e00f807902d607a40fdd1931c39007e3e585ed00f205ac00f8f1f09be07a4605827b01e601ac077802307be482c7c580ed0d720c3464f8015012a098c14681fb023638fc1098e0483f707ec70180dd2b3d07ee2098dff0a2a16fc9cb41e99e3e01e40b084bd00d607ec09781e883f701e48c98f1f02d6007c26f85ed01da01ac07780670f96467c9c192130046037c13a8d8503f636720f4c0231e662ca401140a78a4e14cc4d7401fa8ce01e40b5833527ee17b43e5806704f603cc8c9852303d20f3c00f800302be47cc20586dc803f519c03c81730bda1f2c19a8067003e029c2a887bb089229a41d482ed0ca2076c13641e980f2464c90587cb00ce148c001827b01e6519c0b585ed00d6453445b81e9002e006c07f810b07ba02545be856f0d72317c3228a43044907a603c83352326482c3e580670a46000c13d80f328ce05ac78f85ed03d20f740af801523e6025420592a70afa0a343858a9283d322dc001832f0d7101e619a8f1f0bda024c00d8015244a01e40aa810f022e07a45d4955483d3120c23f840b2c8e137c0d082e707ba3e240c0c21f00b501e61258093009a0cd478f85ed00ce04d40c0807903d24bd47ba833d09bd01e62f695e700f2514a0f4c3350bda024c026813504963c7c0f485810aa60c6426f41e9866a17b4049804d026a3c7c035824b0036019c19f82ab25ca0cea0c0c3350bda024c02681350496006c3e58067012e01ac16c818100b607a411882ab067f0cfc1a941e98c8a182484d801d002a0cf40298b73069a07a219ec3191659060616c85ed0126092c00d806700d652b419e85a3046104d63e5806b026a0604af086a5076a317c10e433baaea137a19ac27102ea025a197cc4702be1914433432d8a1a08ba14dc429052a0a6c7fd80948117021c527808a84c309cc1304325812e0a34185432188ae251a18fcf4528be4cac2108aa113ae0a0c42f431780ce3dd42ac860b0c32204a141c853108e0a0c41e4315832e0d72170c2191a950b7e03591d4857f046c41f42af81ba008a142c02523de018213acd8b1ad6084c6d2424790364b140b08263136908f61249072843711b42be40e98086131a020c4d501de3104ad688bf05be0b44074403f89fe588c48c4009804a44148718009008200fc10d92db06de08f211fc9a70a5a26aa10fcda91639085ea44912503e503f609d864c80634694335809480470abca2582af1f7a00ac07e80310046152467f821719ea25dc8614217804608ec67f41e7a88a05343568f8b014e482c35d418b82d6124a018c0311a52085c0c586412326079c687418b9a56008c67f818b01f90706097892e83170704157802303160b4416e82330b9a2f3c142906483170abc0e08ce50876062c10f8b89120d062e091818b19a1087e0e080fd0b9a339400688eb1a41070632081c1042f008c67f41c1a0ba34b4157843b00620704963821683834b3c6d49421006e070415784bd098234845c49061088e111446d90a30246) (q (ReplayFast.packedGroup 6 0x14441487b702c20b243ec8807030e3e049a740f1803e47fc36b40e5840e1caa00dc0e508fe02ec00f801b029a03c403c802900a2019c206938307e2041c89e927a81e309ec00f80f3008e09cc2f2903100f23f5c04b83a902ea02b200dc0bb04f6007c079806b003605cc07882730bca3fe46d390310dea3f5c064902301eb3eec18382b481e311fc00d817301e2019c02880f50db61032078c01f017600a200dc0bb003e206c35d801b1ff200a205dc01f02d60efc4c68001028e02ea072d2e901c9032602795a681730b5c1718173169502c68118b4a811f00fc1fe407382720724321878080b3024c04b801505220222029cee329123afa00fc0530bde01e400f806700d6008c13d80f30852136402c82731fae0ea40648261041602c4039808f1c6901ce058805900f2014c2f7842904e609ec0798fd70192019c1d4826104163fe401e84bd28ce01ac01188010e7640fc078916d00e639946b280b9028101ce02c8ff9007a01ac01180df00e603c602c80530bde02c4035802300f2019c13d80f304e63f5c1d48261003e519c064833526f63b6c73591f702a205046cd40b1803e464c75f806b0046007c02991930bde10a426c80591ff200f4139827b01e63f5c064807900ce0ea413080b101be082c01380610e761de472b80bd80d6246401140b19c6a22846fc408f9bfe24643bf87411001016602985ef085213648c9801f00d6008c058803d011e04647a88059017a03c407f810f1c3e38ec1098e00821f043c0398d48821f00944e18dfe81ff007c0299467232617bc058803d011e04647a880670852136402c80bd01e201ac11680ff0a46008c08780730d8d043e2f782c281ff01ac0c081371d7a1f5472a40f180f2019c13d80f3066a0bb402994670bde10a426c81191ea24bd45be405980a6519c2f7842909b2023c08c8f51016200f48c9801f00d6008c304860b0ab2103423880f1177e009409b8c5700b23252078cc0f1826203c5fd408f80d6008c06e808e815b0aa4153821d04bd023e033807900a617bc13d80f30852464c29180f101fe02c419a810f076a0a9c04780ad0c8a0c1c10740ad8162006c02985ef01e2043c1da82a7011e045c21484d900d601e403391930a4603fc7dd81450159045e0ed83850ce2045a0a2c0530162006c8c985ef0dea519c47c8347022e12049998288815b014c2f780f108521364035807900ce464c29180ad01fd043e02985ef08521364035807900ce007c13d80f32326148c0788f4501fe3eec0588155021e025c153838d07521c5c304860b0ab2103408183bb126614b449b410f80a617bc21484d90036519c047815f021d03fe03582ab0e2e0c0411040f1816200f48c9806700a617bc21484d904f603cca338079003e0cd403580f1012e03fc0a282a9041605ec176821d060e06ac1358f510bb6040c38e840d0cde076a0d5c023050a04546b24181804607b40398d5e82f701ac16c8c25048608c20a2c523076a1c5c14c822081ff01ac1808fbb055103c68c980670a46014c2f7842909b201ac14680ef107a214c29788508163014c2f7842909b2519c00f80f100d60254058815501fe26743798145051e0a3407782af16fa057c49389351272248c494836705e20ca43d593e2828b267404a80932326019c29180530bde10a426c827b01e6519c03c801f066a06ac16c8645184a311c18b8293081a040c11240ff8162019c02985ef08521364a33801f00d603fc07782af028903fe0498f510072040c07f8021244610320a2c25f16fa057c49240b1812a024c8c980670a46014c2f7842909b21bd4a338079003e0cd403580b1020603bc157840d02560c5c47f92f52c3a042c14689950201045643e8d9c821706040a2894d0a6a269a058c0532326019c29185ef08521364035810b01621c2c07782af044102c602983b5012617bc21484d904f603cc03c833500ce317c17680b100f2120c0bd81db06be0bf438e40b180d6007c8c980530bde10a426c82af01de042c88e83b50556019c2919467081a587447f83dd002e04541a080b1124624d429a8930816301ac077802301ba02c40c0c9ad129e14ac4d440b1828a25cc0588992828b149c297894a8217014c1da80950126464c2f7842909b21bd4a338079003e01ac7dd828d02160d6c0bd840d28e61a5438586a10ab2185c2248100826b24b44958459126d042e0498079003e0cd4033806b05f20c5c118840d0076073c085802081d7326c17640bd80d60aba029c05304e6025c0b5806d8bce0414036405381d6014c19a86cd003e016c8c980bd0bfe1824358818109be019c2918135028a32320c0c16b012e0a5c322891c817b01e40338053006e0cd417680672326148c02d80eb003e01ac01180bd09be04d406f84cf03020516267806b0046037c03385230c9e05140de8515121a3b8a0dec64f099e241475f41819d723b743278515028b10744d140bd80a6464c07585b5003e05ac04b8263017a3b6c75c91311db902f6029816b012e0a441dc805b01d60cd4366801f028a108405e95750d6e298456340bd866a05ac970801b00a602f42418421012e0a4400a80eb05f6067c08781f7295e3e441ec414582d6062c0d686b714fa1cb209ac4df1c5e387471a8e370cfa13043278515037903ae075805a820f014416783f081d7014c033919f2706) (ReplayFast.packedGroup 6 0x9ec079806700ba025404b804d032606540c8829b0616450c30687bb167d0176148828f043d0156304860b0c1a1214391401b8036019402a800f001601ac0118d971a8211dc9fc8d8500d22adc6ce401f8016007a00dc055001e01946aa806b0046037ca33805b177e2eec2ad80670016193c0368d9d0b6e006c08a8d850a46359428a87a516c5006e40d92c500ba1ad400d406980ce002c13984ec80cb003c2f7803700aa019c005806b00462efc6aa805b00ca014440d92c5234a017435a962f0c9e51d406f84cf091a4762032c055001e179c6ce85470bde016c6aa85b50ab6002c035802315ba04546c28d650a2a51dc13187a5012e3ebc32780df135d0156007899d00aa016404585e70bde156c0058f4504920a74051928b02b601940d1805d058d019633484a70d6604ac206405580aa02d405140558ab63d4419184290016056c25084ab081a26740ce89028053002c11e8088803f02541548097009a4c42007c01f005202ec05e800f017e021400592e90fb201541fe85d302621524032824700d1019600585d3061e17944c6840302c219fc1cb807480ab4ba43ec80850b6a002c03580551b56019496285a103920324983820c80cb0a447a24055810a019403992e90fb2002c035802300aa0c3c962928b05220a5404780b3146d01ce97487d900e61ec43bb8f311809019697487d9010a16d4005806b0bca26347fc8da702c2005401e8cdf00ca19fc98385670ffe3bec79895a2810b002c03580230bba1c6c39b80bf25d21f6404280d71ff200f41a540bf8016230a007c01f0e5602ec05e8f53005216d400580c10ba60fb405f800e818302f401480c11ea6033a05fc12d017d033e2da800b1ea23d14477811905221f6496284b7017e1682064c00b0bb217942dd40c1836601ac9218022817b02ec03580230052007c2da80f08177267436b40b984e6090c7fc82a120260e84aa740b18fc21f6c05f87de80531b5c4ce801f0dae00a4005806b0072402c9b787d90e561b8400f86d7005200e4805936f0fb21cac0058f5102321b7c418809b8d0a1524187876710121fcc2b295df093101ce05e83fc80d30ef40e484ca805301cc13d80f3001601ac034802904e626347fc8f8d2062017402682ed26223d5c15440698016267401c806880ab026c02a806b004606cc18792db0f0e42cc08f409b80160842047c06b071e008a042c00b00d6008c3f185dd0e360e3c39b4075866e1ebc77d8f3125b6568c0d985d280cb10fc201863d0b75017616b91e4803f000c36b401b8cb626c2005c00b20c2007c005816b131a0002005c05d003609ec00f80f300d6032404d8075010a002c2a683310f1a032403a801f0176467c2a287d900ca269438d4065803e01d4035809b010a00ec04792148017017400f800b00c9023e035809b003e01d4042898300360f3c27180ef01b64d02042c01b003e01ac0118085011e1c6a042c05d003e01ac011802701ae02143de84bf07c6010c4e14085803e006c03580fe80eb026c02e801f01761f640358023008e015405880750109026e064847f00ba007c05d87d9003609ec079806b004602e404d914d019e03043cf83fd004a08540d982bd03861dfc3a688e88183453401180270fb2039406083e281cb1f6403ac39700ea4d3a067c5fd0f2a100c01280c08173033c139827b003e03cca5380b90192241c23f80bb003601ac27180ef217e2f449f28b3e819f017400f80e48193007c0da80bb00361adc00f87d9019e032439286e30d02476a067c01b003e033a064c01f0036139400f801b01761f64234946a80bb007c05d87d9003601ac011800320e23d14122921311ca1adc27080cf019211a457d83ef00ba023a064c7250e6e1b8c34089da817702ec0648ff9029209249c340c9803e032436b40f18f7a00fc1f140bb803e02ec9748000819303241f080c901e203d4083801f008e006c13d80f300d6008c3af871b0a9a023a083c0f10192007c035801b008e03fe01180d701fe3f2c8e2874d0e961cbc7de877f208a24640fa8419099503d607880c9003e011c0358023003603d48e289eb0e5d03fe8e2843e81eb17f42fc89b90e3503c60648273003e011c00d806b004620a40b080f501fe007c00d80cf09c201ac07780f10bfa17e44f1871a81ff009408c807d0e9641140678f070cc5023e2fe85c9011d03d6064814d08fe529c00f801b04f603cc2718907096503c600d805b01b6133c0e040c980f602ee00f80c902d6039400f80c902d602ec00d86988017007c02a807b00d6008c8e2800a819302ec0a687828177007c00040b18036007c31281c9087d028648f8662803709ec00f80f3003600042f282731fae02e405d84dd00d63fe46d3898d20620324905817501ea02c200dc01f01e211fc05d827b01e6028400d809b00510286909801f017603c4072400b8016028200dc47f0d4612e408c801f28a61f6400d85eb01da000c07f806b0046041c1f1802701830af40d982150182070a083c01f00d603fc06d80bb01e2006c25e80231e661d2c822818702c2206c01440ff8176007c33140f18176007c331847f081a155403580bb003e03bc13d80f30bca09cc7eb8907017247fc023801b097a008c06d80f101fe11542a681e71f16097c3ec880721464d3c34f874b12c641140c7838d06660a8c9b6895281ff)))) (q (q (ReplayFast.packedGroup 6 0x121c00080071e3e12f4007807b001601ac0118159007e36ac0c1844321661fb4949401b8002001c78f801b0bda01ac26a803501da1bd403387cb0a4603bca33909b001e01ec005802301ba012c25584ad02ae007c1259497032e51b479e8999132e00b408d829315b1012e035802301ba0004003801b1e3e135401a80670f96148c07794672136003c00581230bda00fc49989351276162471b401b801e01ec005801b02b238bc01fc00f0016048c035802301ae0b7a00dc001000e006c12585ed28b6019c01f83131e861f2c291805b1d7257d476e401b800e00043e583132136002c01f86f500ce148c035800f024617b403d802302ba006c025805f14fa3d0c79e805381ba042a025c0010626016a00dc00b001e01ec0ae8001000e0c4c0918f1f00d6008c334912727ca3e241ee80150126066400d403fa326000201ac00100ce001c2f68f1f0f96002c02e402d8daa06c2004d1d9281a4b1440d8c3702c500060358023001e002c0918f33000e1f2c31a876d0016171c000827b01e6003c03580230e9a1d243c590b30246027c465843b229a105460280690fb219cc331400780a60024003802d0c6a16dc000827b01e6002c0358023007e105401a87d90766090c0a9804b00a24a94a5082c1032e0d6a025c00900a601ac011802d0c6a16dc01f8415006a1f64121803b046a133201ac009005a18d400585c7001e01ac0118025025255b404182630e8a4b143e0804a805b0024003876d00a6003c00585c704f603cc03580231b4e3fe4967898d206201340b0802d007e10542a6821d0172016403287d8805b001c13d800901e61db462483b91ff20134967827300a6003c03d800b0b6a172415480ad0cea082c11186ef082a05fc01640078012001c331401b81ba04d2003c009001e014c03d8207001200d4266806b0046037c004800f04e6009402a811d00fa1d2c822882902c2061c48f805504e620a40b08009006a04e4003800900a6006c20a4007801e0474029806b0046009403e874b208a037c0c384bd0e923e943a28efb0e9a3ef413d800901e600ec06390812186441428380071fc603dc203865e80ab002400585c6806b003c0358023001603a2014c0510f5a09fa00dc00f00d64adc01140098036002406c800b00aa006c004831300a600a402d827b01e6019c069914305ae464c007806b0046009400585470b7200d49b0867d014601b455b84fb2b2a11dc13195c71b6901b6007807b001601ac011812704aa374a01ac54704f603cc007806b00463ae427d9595188a399413195c7014500a600d800906260364029800f00b626e476e401b80a6002426a92c70626003c03d800b04f6152400d805b0646054c038864f024600d44ec401b801e028c4d2805a8013014c03680090036464c014800b28ce01cc32d8ae305ae00544c04073a32601cc05180670a4601ac01181fb00b6193c27d85151bfe090c5704073801636ac0358023001e009409480830e9a3ef4a80805a803f469400a827100d60f5c1ee8421003e52ec0ee8f5680db002400d8e368013006c8c9800f00a601ac011802504f601b40398c690a92319403f874d0e921e2c7d280088037464c00d406d80da01ce0358023238a003a036c06b0046037c8c980670b0e148c0078053004a002c036807f0faa1d343a48daf1f7a3e948f490e309ea14ac29b90c3063a2142036c06b0046037c0079193004a047403e87490e963e948229105007a024c0b08187097a133c6048ec280a7014c8c9872a80d301ac01191f1001d014e395801b00ce01ac01180691d7e3b8c189852300a6016c3e385150b7e193c3988541042a39ac3d2891480d301a43a287c100e901a6034806b0046003c012806d276e01ca03ac06b00a6008a039c06b004638eca448e1e80db1f243a18e3500d6008c007802503e63afa00dc0d9003501a60058dea80cb04a418781e101f1016641886de8053002c6d5806b004638d4717963b1c39006e2f38068801f006c00780591ff2005406c81050051006e02c87cb0036366a02cc01b001e002c036800300ca01cc069814f0626065c05186b700ea0ee4042808905f621bc0cf819100b210a2044c07300ea0ee4007806d0626053c4ce80890536275c472830a811301d4039806d001e0ee4189814f133a3d447a289d711ca06541924085814604fc0928de480eb01cc069827b01e601b4001801b00ce03ac175914280e7019405f806c80cb003c0368003133a006c9748a5100ca028a036c01b00da366a02fc05f074e23d4510406d801e3c7c2f68067001601ac011806d09aa01740768d9d1b0a35947848d5480bb014440d92c5130201740668ee880db01cc0368d9c80e70994007406d9b0a365c005806b004622cc6a04065801601ac0118deb1dc639ac1c78e3480bb45249c1821b0ed5006e00d800f00d6036403391930a46017418980d300ca09ec0798bbf22860ee403684d50016008c6a08d851b3a58ec6cb406d8852464c2ad80230c9e36146ce81150212145406a8d650dca1e9458c4065801e006c6cf805d8ab6034c13d80f300ce2674528814f062600e47a88f4513ae239402e806505220a341478429033e0c2c8a185ff0c161eeca96406586262674069827b01e6019c0358023012e064c0ca819108520a6c2da830b228600fc615405d8626053c52886b701a6) (q (ReplayFast.packedGroup 6 0x42129053045e10a400e85e900160fcc56e803f2842223201fc001045e0f7400a887305aa196c4d040318062252201ec46508be29d2018c32112890076000842520a6007400584290be600c400a803907a24694049887304b6484419c858d0e1200f49eb803e807b160c02040318002002c02a8425003a10a42f983f307ba3e5c0188259007a0b4c2c188a30083000412c93d70b1a1c24471403da8c6228a018c0010016015421283f307ba3e5c00e80310126025443981ff05aa0084a319123010e0102018c0010016007421485f320a6008c027803d05a60ec413c8097006201a412d803f164a468a034c0011ea24de40a481cc807f51cc18a403d8002015421485f3006e518c176803116ee01aa018c001158a18cc4bd401d8002002c21485f3006e00ec861803f003a015401e946300ce01a4018804f20aa0bb41a4835700d7536c38f838b012d01a61008431106e02a2033c00103de39c40db8872807b000416a82c11ce221ca00ec001007e430c01d8425001610a41f98add006e007402a803d010e097402eca2320aa21ca01ec03d0222469202ac001059500f6176804f2cb20824891866a803b000401f90c30076002c21283f320a6008c16b82d51f2e21cc00e8e7108960bec01e403f8002430c21283f320a60e747ad8f9700361ff48298023007b037401f40358002006c00588728037013c0fc8094801700048298023003600d40058425085240c401b805d041608bc18887fd0466430c7a082ff02d606bc08c88db14d240a4206859d012a00f402a405d8002006c0058429006e22b401a805d0076430c0348c4900ce05f489a825d21320bdc8c692e12aba06bc453815c80d3000402e800b20ba006c3d2919320a6008c0328c3a80cf017401d800b20ba006c3d290c3085200dc45692cf18920b041d781ef1ce2062caa981b9012602540cb8191114e16741af86050f45019610c80c480bb002c00d919320ba00d437a88ad00ba000445692cf27ae29f47a493e5035a05ac0cb825b11c5017600080408097439c0f880968017000400d88ad1f6a00d4829802301de03740258f4327ae1e9432d93e505a636a412d800b1279012e82980230036464c06e80ef0dea00fa020c25b114500fe42a884f08ba213201ac01b007210a49958f51006e00fc01a84a5244e236c82f82eb05ca05da01ac0011ea2006c7da8f45007e4f1c995842928420de46418034807f00047a8932b00363ed4214942106f2000c9bc81431ea623bc3798a392052417c0c980358d56016a00dc00120a6008c00d80030f1e280c9958f5120621084255803526f2050c82e819f0f4a00b4290803e806b414c00d878f14064cac7a890310956108401180ef285a148401a820b00a500d682980ef2656008c5008f5b20a6008c3c7842101de00fa00dc001003604648298023008213540d09363259e41740ca8da90126005400e803d07b20f742109421006a29a4a1695e90a360c6458e815d1d26012ca7e820b00ab32740a5404b8a32008a020c0010036414c02084ab094212b486183d51e42096c210822f00a9010600084df0bc6414c0778023008208bc18d90c307e63d6ca168f95007d010600d815f131e137c2f1905300824f5c385804b0686006402ac00101de008c157855d038e24f2025c00102be267c9eb84df0e16414c077802306ba096c01d831b29fa0fcc27780528083414c077801b09be178c0af898f008250b402583d907e640c414f404b87a229aa020c00121864d1c37a825b0201006e00090530046006c26c85e309a60104861934707ba03bc00a822f20620254049804b04b6014c42e86490b4a14841b88b7d081a186434783b1021a222c1b040418036136482980ef0082153c2aa85e3004601541f990310a4201747ad803e80bb136407785e300a6008a02ac00109b2414c269831b04b608bc4e88b7d14d6267c2d6870b06c90106206801b0bc6134c26c905327f20102025c00103750106818842f004603bca1684490a4218b401fc0dd007e26b44d88529135100fe053823e8037006c21083d907aa005404a859d081a127453484df25c240a200dc0010036430c9a383dd0dea00548d28da9007e0104182825b0096180c3298100809757a4add93e5020100fe00091a51b52024c37a84df25c2066c0cc8197005a57a42a7825b10ba1d7408085ad06b500b62aa86f8803f18442ab95e88037006c30486150c22229c534401b806a414c01684df0002508400f88bf05620acc16882db079236a416e82331336006a00fc0010622007a016c001006a146c82984d5084e4b3c81893f9285a1eec1e894211b5257a418c803f005a000496781972062312416b804b04ba0b041d1835e8097000416b8197027a0074049819b043e0d8474983271d5207140d3403f8002096c42e837f064d00d6790854f093a1b72016c2d1046653ea00fc6491525006e000931f04b60d7c42d400f800209ba005c95b12ba25944a98b6d12c5001e12d80018002002c003801f01a6065c00d8487001e048c78f84bd0bda01ac011802500f60374221802d02ba06540d0824b0126516c01e820b00c2094c39d82b911b100b600d800f2882001c000801b088601ac01180dd1e3e12f401a87d308de007c3e583132136003c00581230bda00b424d40358036003c3a490c0805b289402d401f8036) (ReplayFast.packedGroup 6 0x76000800f001600541e783f31a8a008c7a28aa10dea00f410c805c801f0054210801d0002003c6a28023002a0fcc005850d0dea143c1e7806d00a6019c70785c31c75019e00080530b9a16dc70840538002014c10c8e0c80a729ec541845b08b2253c4db8a9e803b3514011803f1aaa0004005800f1e8a07946a28aa1275a3d4400a83f320623dec37a84210a1a143c1e783d301de007400f85b1174209dc02688dd095a2b8c9e3821f137a0c7a026c4df09ee056c45b804d18be1c744f790a2809b000463783c105a2428a00ed0310c8e012c383870314621b14185815b00f2301c176400f8002002c00a83cf07e63514011800f045e01c40018f451ea2044c7b186f5007a108400e858f04b2137c0778149069e0d541ac8485005a317c28886070c561c7418586c50b4e35740268094803b000400a800b079e3514011800f045e0fcc03880030dea00f42108e35000208bc011800f01de0a9400e85cd1506116c4a7403d934218ac4db8031806200f40298a76802b00046a28023007e002c2138067002a00e401d80951a92352c02a822f04c6493ca068d4f14da14546ac85df013a355a033c001084e00dc2128d45004600fc00583d70c6e019c028804f009a3dec7cb806f06220cb411781dd0ffa1afc0398f451a9e355c03d88a500ea354a03dc88f1ab101d60008d4b24ae22bc6ac867d137d01be000806700a2002c0278f7b07ae18dc21284271a8a008c03a850d00e601bc7a28237275a079403d82e517e2303c6018c6f17ee160c10c81e280f71094213806700a2002c0278f7b00ea0f5c31b850d00e601bc11b807b081a2404213806700a2002c0278f7b00ea10941eb86370a1a01cc03782370a0e0f2c2ac407b884e019c028800b009e3dec03a842507ae18dc286807300de3d449d682370a0e00dc8bd815a80df3514011803f00dd01d603380510016013c7bd83d70c6e10942138d45004600fc0078569081a127403a8d4f1aa629b428a8d590bbe178c0398d571ab619f45394075884a002c31b84270ad2103424e842f00063d8c24280011ea23d1400194cc80cf002c1eb8637084a109c04980670ad2103424e807100063d4488681032b5101c66a28023007e3552033c42707ae019c0058095249e024c31b84251a8a008c01f850d00e201cc037cb9d00dd01ce38684a90fd101c67a28f5103aa2312037c00b0a1a503401b8d45004600fc6a780551aae29cc53685151ab222942f189bb1aa5019e0008093234a002c31b80371a8a008c01f8311003608bc0ee81df073a08cc0e885071e8a0bfc21891230c3a08141b280b7038a353201fc03f00ce015c10c806ba3261bd4005806b079e01b4443888508ae116c22c8889107a224426c8a7c80db000400d8aa11ece1ff4080406b8002220c550889e80cf464c01f800b09ea019c2869009217601ac3a4406780ce166401f406b831a37e2033c067007d01a601d94a707e6476461080d080cf40243a68fbd145a002a01fc03f00ba00048c9800b20ba277c7498061004a13d42e4826680c30004747405d8002383201fc001004a015c00584f500ba38448c9803f1c0e145402194890f8e1f24398874300ce14fc030853d08ce16d42db84271c1e0f3c1968a7880cf0004a4487c31f4213d4007850d23d2383a02ec05d0002019c5d48e8e80cf00048c9806500ae002c7498e7b1d1e193c2df850d008201a2032c0011d2101760008e910002156c012800b09ea151c8c9805d21061354963806f20c20f3c2da80a30ac220247978083023204a42598dbd08e22ada02ec0012326002c27a805d09b210a42da8e89004a4d8405183b70316000473d963b1b8501760008e9300ba14043ff87c1015501760008e8880ab0004170405388b629fa00ec0dd1289002e000801d00a60c6c210800b232600fc01d90c300aa414c549801b0ffa2a4c86193e907ee226c29394b280ab4f5c7ad806680a7000400e805309b20174829822f0016464c01f80550045014e000805d20a608bc0059193007e008c5498a7d00a501760009053045e002c8c9803f003a10841ea805d28424b0a02ec001084208bc01f8713258501560778052807f555c291804f012900d6000800326f10076000800b20a6008c21283f3003a1914188803f006a01940008c311886305c27d8c3e806b000401f842520a60074188800b08520fcc56e85b5004601b46188c43262e00d201fc00120a6007418886470c8a0ba41728429001600ec01f86d10be621cc02e824100d500fe000842520a60074188864505d6192c005842907e62b74011803f1d2630c462185e90a2a30fc2a3959504c60254738935f07ed00fe000842520a600741888645001610a41f98add0046086444640358c9601a428a8a8708ba2a0200ec001001610a400e9053084a0fcc2f4909b007e01b402a851700762b740118219111a295400d803526f60904968857904a2160c3a3406d800217a456e8023045e086444693d7284229f4057403f8002002c214801d0bd2426c749803f00020074212800b08520fcc56e8037218605942f485170076414c0368067040201740e98579009e1aac5bb824080bb000402e406d8002002c214801d00aa17a428b803b20a6295400d803526f60904968806b8af21aaa01fd053008200fa034c899291101060008ca7004500fe21283f30dea))) (q (ReplayFast.packedGroup 6 0x3406f80030fb202bc21d86d7025e50549a74039805e002c02087d90726026201ac02f02f2002c02087d9072601ac04c402f800200d401792c70a3e012c035861b00b500be02080030fb200bc33140358002020400580030fb2198c02082870dae18d4012813b05ea020c2e3874d01ce529200cc06f0cb5000635180010082000c3ec801900d600be36b80fd050d006600080030d461f649f2802f00820e54029864f1635000621486a3093e12b40008ea9006a4b1c206856f00d615cc00c95a10cae19b45534035800600be01780488003127c79084ad0d521a8c01a92c7081a15bc03585730032191432b82d505a6160c60c8000806b1a5c25684a90d52000c3ec914d059a017401a965b00a60caa01ac0410fb20e5436b813b139d00be3ca813b00f1006635486a31162426c01a8039095a12bc017803d00de00fc00c8fb7067100f601a804f012900e601a804f0d4622c4354803d0072025403780548073426c01c802e80ab516401fc1f9007d013e027804525a2415417c803e807b4b1c3ec8055154e51e417c806f20aa025201ac6a31162426c2bf86a9006a4b1c3ec82cd007a2a9c02acf6b22e6024201ed2c70fb201040a384ad095e5454017887f002a086404e40358d4622c484d8035007a030c017807d02ce086402a84af013901563518ea900aa038455340558d463aa403e8f6b22e60234090827c807b1a8c01cc00b09c500d600a8045010d00be06184290091008661b96328027002c0108013006a0ff4017805904760102009c0210016075c010800b0396002c02c80550042004c2fc80a1089a0292009c059001623bc3ec86f3007a1b4401c8037002500f602a8fcd08d2136c0398b528073002cb29811920e2016402a88ef0fb202c462482d70de640c436883ab002600e40c8819f06120ab201ccc4905ae41c447787d92ca6046403a90311e8a00e4045803d03ba0c1c1ec932b284a0c0c9b1859b10d900f601e85c1009a0c3c06e8940807b00f42e340598042002c0208c7b0fbe1c6c01c88ef20e23d4c01a80590fb21774371830f013e544407d87610fc642cc6248183011e022a010c00b001a05e4002800b001a024c0108015009a424a010c00d009a035c02080a30fb2008403140a3a77e49e437180cb0bb9024e0058093001a0054020821902f20014849409380160034051804d00aa003402080630fb2093c9df9279026642a439d87411f421d4c7e8828b071a3c347b884f50cf24cac049843b0abd018e1c98062814b4eb43ec40a381be003204cc00d02f20014503408b8116008a049c35d25a202dc04c4087803602aa036c06d21422aba00bc045012605aca77865b00ee008c210801700662e7c02e82c7010d027652384631479026e006879e80df0b54169806e80af011404a403f80ae00fa00ec0570039005602b801480475944011407780ee008a047c0e30045022e113802281130fd401140338066008a022c0450045010e02b8042810f0d7442d40858856010203cc64d008101d60aa928a80e345f4020406982e206a2032c04d21550186026822880ab029402040538da2022a026c2190081010e013800b01061d247d28b43215210ec8a680888083002c038402d9e4202aa010c5b50136004a00fcf5d0041003e0ed866f09061032005d1930016010402190311ef635147a280791ea2000c00781790046037c00f808500aa03bc0a48359005a014c9068220803f003c00580411e8a3d440018179275a0794051804d0de6014c214801f09be1c1c60881a2809b003c6a2802301be010c0208f511e8a01a40bc8a3101de275c03e8075010e193c4bf401f801e05e402084290016010c48083cf275a000c283850f232640c47bd86f51ea257a400f85b104ee0132029c041001e05e40218901001635147a280791ea201a401184210bc60de44eb807d00ea0272021d19300d2014c6a280230086002c020800300d213d403081eb00c90106020808f00d3003c6a2817901de3514011800f01be002c0348f672326212442a81fd079e2144425852d08c62382034cd450046003c06f8219107901060078d45004647146a28023008201a4059821900a501060598d45008102ce0078d4500464e6c059406980d210b2059cfcb001d02be93d86a320ed000600081cc815b00040b440a580020292055c00110e502a60008164814f00040ec409d8002069204dc0010575025e00082f2811f00046b940138002004a045c001058902260008834810f000492d40858002163a03fc001215d01f60008e9280f70004915407980022a8203ac001278d01ce00085f680e3000430f406f800209e2036c001078101ae00083c680cf000412e405d8002095a02ac00104b1014e0008e7a807f0004119401d800208aa00ac001045d003e0078d4500d6000400e800f002a3d4408c8f5320e223bc6a28023007e028c744868504aa00046e1403f9a8a0864011403d88ee026a00ec001001600741e791930dea351400a8f451542000c011803f007a0864030403f8002002c00e83cf001e00547a988ef1ea2000c6a2802309b2067c0d0804b0d6e037418f401d8002003c00a8f5320e23d440018425084e517c26c81950606417c2f9401580023514011803f1ae635140118219001e3514035400f802a0fcc6a28023007e007402a800f00160f3c37a806d0079) (q (ReplayFast.packedGroup 5 0x2400b800f01ba000400284870032001c0df806706460d641a7834306aa215c42388451086189c33082ef0e6a20ac34586d10de2138c42740078002001a00cc0170002001c0078009002e03740028019107a20ec15b90670002010401d81dd07ba42a439d87411fe23f4400d812f0f7a0cc40c48907012d006e00490090f3d00660268008802f000400940158e923e94032400f80163d4c004804123061b5a004c00900160a1a004c00b002d000600580090002177c0018015004a003c06e85b5003204bc02140198f62029ca088084801f002400180150002002c03986a309ae515c06e8123008500260058287001e0224004400f808a00042ef800f0032015c8d280ab003a01fcab4842129de01da00cc0010bbe0062007c0010bbe007c007851f0033010400687b122d21342007c00f002f0034331400f80d611fc02280030002177c02b801903d2003c206802d234a01d4037856d0ad6006ca7780170d56008c7548033058e01b200fc045003b00042ef80ac802b002c00a828701350056026801d00a200042ef800b00e64b148d280dd002a001403f883c802b4b14004881b294e014426b816f0052007c0c29643229a00840c880150061007e00085df006e02a41e8801e803b009c00085df00161f1403084be8033006402b4001801600040208047003a00ac01a80490c4a170c0174035808e18d402080010056171401a802f001900d601580350d220002017c04104d2011c1b688b5115601bc03d82512c620fa41fe402b80020c8c12686d7003a011c020802b009245f4312402b808e0074015951d0002054c35783af0cb6017c8308122805700e40008153003a011c0208323049a1abc01795bb140a15f41288f3d09ea2c74015804880730074023909a805f000400e80470d5e508458e804900e21892015c7950c4a100c10c802b1611007602380010d5e00bc00e816d261e2bac26b87ef08fa1c8403486ce803b00f400e8001064609343cf802b0d2200e41fe401d805e0004006804701be001400e8251107d00f60178047000208e401e801d8082003404c80df000a0a0c4298281108201bc0fc801c807b000411c8035806a0ff201cc0470f620104134854b22221e1c3bd84f515cd00be00083b7005e00d434883fc806b011c3d88ea1008100be00083b70646093400683a50da2011c357855b090e037c002885710a617ec413882d005e55a415b883b069e20fa017c7170e0e215442c853906ee20f403f88408003156c2438001005e05e4005800d006a1b4401c80df000a215c429803d0e2e1c1c42a88590c4219743438827105a14e41bb883d10820bfc01f403d82f2) (ReplayFast.packedGroup 1 0x1000605e4005800d000a0042001c00b000e000c36b4007800e0a1c00a9008800f002c33140038006004a000c00b001e002400280dd107e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37359 : (runProg 6 (evenMask 217) (s37359,get4 s37359 0) p37359).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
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
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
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
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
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
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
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
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 46] [58] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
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
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h22 h36 h38 h44 h47 h52 h71 h72 h74 h85 h98 h102 h103 h108 h111 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s37359 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3811,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z977 91),(R Z5153 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1880 37),Z6326,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2931 121),Z7408,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R Z4788 u8 8) u72 72),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1210,Z5392,Z1210,Z1210⟩,⟨(R u101 Z2320 101),Z6624,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3174,Z7661,Z3174,Z3174⟩⟩,⟨⟨Z647,(R (R Z4884 u8 8) u72 72),Z647,Z647⟩,⟨(R u91 Z1426 91),(R Z5667 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2559,Z6826,Z2559,Z2559⟩,Z3295⟩,⟨⟨Z793,(R Z5013 u36 36),Z793,Z793⟩,⟨(R u91 Z1590 91),Z5998,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2803 u102 102),Z7001,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3496⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3861,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1021,Z5187,Z1021,Z1021⟩,⟨Z2054,Z6378,Z2054,Z2054⟩,⟨(R u57 Z2947 57),Z7459,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R (R (R Z4804 u8 8) u22 22) u72 72),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R Z1248 u72 72),Z5415,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2359,(R (R Z6686 u47 47) u111 111),Z2359,Z2359⟩,⟨Z3197,(R (R Z7718 u47 47) u111 111),Z3197,Z3197⟩⟩,⟨⟨Z675,(R (R Z4903 u8 8) u72 72),Z675,Z675⟩,⟨(R Z1499 u85 85),Z5750,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2644 u116 116),(R (R Z6869 u47 47) u111 111),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3314⟩,⟨⟨Z819,Z5035,Z819,Z819⟩,⟨Z1634,Z6054,Z1634,Z1634⟩,⟨Z2839,Z7034,Z2839,Z2839⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4737 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R Z5321 u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u44 Z2129 44),Z6486,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7503,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4834 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1344,(R Z5463 u22 22),Z1344,Z1344⟩,⟨(R u44 Z2447 44),Z6729,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨(R Z3234 u47 47),(R (R Z7789 u47 47) u111 111),(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩,⟨⟨Z691,Z4940,Z691,Z691⟩,⟨Z1531,Z5796,Z1531,Z1531⟩,⟨(R u52 (R Z2672 u36 36) 52),(R (R Z6927 u47 47) u111 111),(R u52 (R Z2672 u36 36) 52),(R u52 (R Z2672 u36 36) 52)⟩,Z3357⟩,⟨⟨Z898,(R Z5078 u36 36),Z898,Z898⟩,⟨Z1653,Z6090,Z1653,Z1653⟩,⟨(R u52 Z2865 52),Z7337,(R u52 Z2865 52),(R u52 Z2865 52)⟩,Z3642⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4756 u8 8) u72 72),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1147,Z5367,Z1147,Z1147⟩,⟨(R u44 Z2233 44),Z6591,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z3112 57),Z7544,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z596,(R (R Z4856 u8 8) u72 72),Z596,Z596⟩,⟨(R u91 Z1387 91),(R Z5500 u22 22),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2485 u111 111),Z6785,(R Z2485 u111 111),(R Z2485 u111 111)⟩,⟨Z3272,Z7840,Z3272,Z3272⟩⟩,⟨⟨Z724,(R Z4963 u22 22),Z724,Z724⟩,⟨Z1550,Z5857,Z1550,Z1550⟩,⟨(R (R Z2776 u22 22) u38 38),Z6951,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3445⟩,⟨⟨Z925,Z5115,Z925,Z925⟩,⟨Z1782,Z6264,Z1782,Z1782⟩,⟨Z2889,Z7376,Z2889,Z2889⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3817,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z985,Z5172,Z985,Z985⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z6331 u47 47) u111 111),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u121 Z2935 121),Z7426,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z4792 u8 8) u72 72),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R (R Z1225 u8 8) u22 22),Z5399,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨Z2339,(R (R Z6654 u47 47) u111 111),Z2339,Z2339⟩,⟨Z3180,(R (R Z7673 u47 47) u111 111),Z3180,Z3180⟩⟩,⟨⟨Z656,(R (R Z4888 u8 8) u72 72),Z656,Z656⟩,⟨(R u91 Z1430 91),(R Z5712 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u98 Z2584 98),(R (R Z6834 u47 47) u111 111),(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3301⟩,⟨⟨Z800,(R Z5017 u36 36),Z800,Z800⟩,⟨(R u91 Z1597 91),(R (R Z6012 u47 47) u111 111),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2811,Z7007,Z2811,Z2811⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1032,Z5191,Z1032,Z1032⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),Z6398,(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,⟨(R u121 Z2973 121),Z7465,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z455 u74 74),(R (R (R Z4808 u8 8) u22 22) u72 72),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R Z1252 u72 72),(R Z5432 u22 22),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2367,Z6706,Z2367,Z2367⟩,⟨Z3201,(R (R Z7726 u47 47) u111 111),Z3201,Z3201⟩⟩,⟨⟨Z679,Z4910,Z679,Z679⟩,⟨Z1504,(R Z5765 u36 36),Z1504,Z1504⟩,⟨(R u52 Z2649 52),(R (R Z6875 u47 47) u111 111),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3319⟩,⟨⟨Z826,Z5043,Z826,Z826⟩,⟨Z1641,Z6066,Z1641,Z1641⟩,⟨Z2850,Z7301,Z2850,Z2850⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1135,(R Z5325 u22 22),Z1135,Z1135⟩,⟨(R (R Z2166 u74 74) u108 108),(R (R Z6514 u47 47) u111 111),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7509,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4842 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1356 u74 74),(R Z5473 u22 22),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2451,Z6768,Z2451,Z2451⟩,⟨Z3259,Z7805,Z3259,Z3259⟩⟩,⟨⟨Z705,Z4945,Z705,Z705⟩,⟨Z1537,Z5839,Z1537,Z1537⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6932,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3375⟩,⟨⟨(R Z908 u22 22),Z5085,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1657,Z6096,Z1657,Z1657⟩,⟨(R u52 Z2870 52),Z7344,(R u52 Z2870 52),(R u52 Z2870 52)⟩,Z3651⟩⟩,⟨⟨⟨Z181,(R (R Z4761 u8 8) u72 72),Z181,Z181⟩,⟨(R u21 Z1152 21),Z5372,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u44 Z2242 44),Z6595,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z3136 121),Z7555,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R (R Z4863 u8 8) u36 36) u72 72),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1391 91),(R Z5507 u22 22),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u121 Z2519 121),Z6791,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3276⟩,⟨⟨Z751,Z4979,Z751,Z751⟩,⟨(R u27 Z1558 27),Z5869,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2780,Z6957,Z2780,Z2780⟩,Z3463⟩,⟨⟨Z930,Z5124,Z930,Z930⟩,⟨Z1811,(R (R Z6276 u47 47) u111 111),Z1811,Z1811⟩,⟨Z2899,Z7387,Z2899,Z2899⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3823,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u52 Z1002 52),Z5176,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u37 Z1961 37),Z6342,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2939 121),Z7432,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),(R (R Z4796 u8 8) u72 72),(R (R u71 (R Z347 u69 69) 71) u72 72),(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨Z1231,Z5404,Z1231,Z1231⟩,⟨Z2348,Z6664,Z2348,Z2348⟩,⟨Z3186,(R (R Z7680 u47 47) u111 111),Z3186,Z3186⟩⟩,⟨⟨(R Z666 u69 69),(R (R Z4892 u8 8) u72 72),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u21 Z1456 21),Z5734,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R Z2589 u116 116),Z6853,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3306⟩,⟨⟨Z804,Z5023,Z804,Z804⟩,⟨Z1614,Z6021,Z1614,Z1614⟩,⟨Z2827,Z7013,Z2827,Z2827⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3883,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1039 u116 116),Z5282,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u121 Z2100 121),Z6460,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2977 121),Z7476,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u10 Z478 10),(R (R (R Z4812 u8 8) u22 22) u72 72),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5443 u22 22),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2376 u102 102),Z6717,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3205,(R (R Z7771 u47 47) u111 111),Z3205,Z3205⟩⟩,⟨⟨(R u10 Z683 10),Z4915,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1512,(R Z5776 u36 36),Z1512,Z1512⟩,⟨(R u52 Z2656 52),Z6882,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3326⟩,⟨⟨Z830,Z5051,Z830,Z830⟩,⟨Z1645,Z6071,Z1645,Z1645⟩,⟨(R Z2857 u103 103),Z7312,(R Z2857 u103 103),(R Z2857 u103 103)⟩,Z3599⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4746 u8 8) u72 72),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1139,Z5337,Z1139,Z1139⟩,⟨(R (R Z2219 u108 108) u111 111),Z6570,(R (R Z2219 u108 108) u111 111),(R (R Z2219 u108 108) u111 111)⟩,⟨Z3091,(R (R Z7517 u47 47) u111 111),Z3091,Z3091⟩⟩,⟨⟨Z565,(R (R Z4847 u8 8) u72 72),Z565,Z565⟩,⟨(R u91 Z1378 91),(R Z5489 u22 22),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2455,(R (R Z6774 u47 47) u111 111),Z2455,Z2455⟩,⟨Z3264,(R (R Z7810 u47 47) u111 111),Z3264,Z3264⟩⟩,⟨⟨Z712,Z4949,Z712,Z712⟩,⟨Z1541,Z5847,Z1541,Z1541⟩,⟨(R u101 Z2732 101),Z6938,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3412⟩,⟨⟨Z913,(R (R Z5092 u22 22) u36 36),Z913,Z913⟩,⟨(R u98 Z1753 98),Z6238,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2874,Z7362,Z2874,Z2874⟩,Z3666⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4766 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u71 Z1182 71),(R Z5379 u36 36),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨Z2276,Z6608,Z2276,Z2276⟩,⟨(R u121 Z3143 121),Z7565,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z618,(R (R Z4872 u8 8) u72 72),Z618,Z618⟩,⟨(R u27 Z1399 27),Z5591,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u121 Z2532 121),Z6798,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3280⟩,⟨⟨(R u71 Z758 71),Z4985,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨(R u27 Z1565 27),Z5956,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2786,Z6976,Z2786,Z2786⟩,Z3472⟩,⟨⟨Z934,Z5136,Z934,Z934⟩,⟨(R (R Z1817 u97 97) u103 103),Z6304,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R Z2906 u116 116),Z7395,(R Z2906 u116 116),(R Z2906 u116 116)⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3835,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u52 Z1008 52),Z5180,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6358,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2943 121),Z7453,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R (R Z4800 u8 8) u22 22) u72 72),(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨Z1238,Z5409,Z1238,Z1238⟩,⟨(R Z2354 u38 38),(R (R Z6678 u47 47) u111 111),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3193,Z7699,Z3193,Z3193⟩⟩,⟨⟨Z671,(R (R Z4899 u8 8) u72 72),Z671,Z671⟩,⟨(R Z1494 u85 85),Z5744,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2632,(R (R Z6858 u47 47) u111 111),Z2632,Z2632⟩,Z3310⟩,⟨⟨Z810,Z5028,Z810,Z810⟩,⟨Z1623,Z6038,Z1623,Z1623⟩,⟨Z2833,Z7026,Z2833,Z2833⟩,Z3551⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4455,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u21 Z1057 21),(R Z5316 u22 22),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R Z2112 u97 97),(R (R Z6474 u47 47) u111 111),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2981 121),(R (R Z7482 u47 47) u111 111),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u10 Z483 10),(R (R Z4827 u8 8) u72 72),(R u10 Z483 10),(R u10 Z483 10)⟩,⟨Z1307,(R Z5457 u22 22),Z1307,Z1307⟩,⟨(R Z2380 u102 102),Z6723,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3209,(R (R Z7782 u47 47) u111 111),Z3209,Z3209⟩⟩,⟨⟨Z687,Z4919,Z687,Z687⟩,⟨(R Z1526 u22 22),(R Z5783 u36 36),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u52 Z2665 52),Z6921,(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3351⟩,⟨⟨(R u65 Z866 65),(R Z5073 u22 22),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1649,(R (R Z6081 u47 47) u111 111),Z1649,Z1649⟩,⟨Z2861,Z7319,Z2861,Z2861⟩,Z3614⟩⟩,⟨⟨⟨Z149,(R (R Z4750 u8 8) u72 72),Z149,Z149⟩,⟨(R Z1143 u85 85),Z5352,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u44 Z2226 44),(R (R Z6582 u47 47) u111 111),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R (R Z3102 u108 108) u116 116),Z7536,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨(R u10 Z577 10),(R (R Z4852 u8 8) u72 72),(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R u91 Z1382 91),(R Z5494 u22 22),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2481,Z6779,Z2481,Z2481⟩,⟨Z3268,Z7817,Z3268,Z3268⟩⟩,⟨⟨(R Z719 u74 74),(R Z4958 u22 22),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1546,Z5851,Z1546,Z1546⟩,⟨(R Z2748 u85 85),Z6944,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3418⟩,⟨⟨Z920,(R Z5099 u22 22),Z920,Z920⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z6252,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R u52 Z2878 52),Z7371,(R u52 Z2878 52),(R u52 Z2878 52)⟩,Z3690⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z4782 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1196 u85 85),Z5385,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2299 u47 47),(R (R Z6612 u47 47) u111 111),(R Z2299 u47 47),(R Z2299 u47 47)⟩,⟨Z3158,Z7654,Z3158,Z3158⟩⟩,⟨⟨(R Z642 u5 5),(R (R Z4878 u8 8) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1422 91),Z5634,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u52 Z2545 52),Z6804,(R u52 Z2545 52),(R u52 Z2545 52)⟩,Z3284⟩,⟨⟨Z777,Z4991,Z777,Z777⟩,⟨(R u91 Z1580 91),Z5982,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2794,Z6983,Z2794,Z2794⟩,Z3489⟩,⟨⟨(R u91 Z967 91),Z5143,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u98 Z1857 98),Z6314,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R Z2911 u116 116),Z7402,(R Z2911 u116 116),(R Z2911 u116 116)⟩,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3813,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z979 91),(R Z5154 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1882 37),Z6328,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u121 Z2932 121),Z7409,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z4789 u8 8) u36 36) u72 72),(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1219,Z5393,Z1219,Z1219⟩,⟨(R u101 Z2322 101),Z6626,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3175,(R (R Z7662 u47 47) u111 111),Z3175,Z3175⟩⟩,⟨⟨Z648,(R (R Z4885 u8 8) u72 72),Z648,Z648⟩,⟨(R u91 Z1427 91),Z5677,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u98 Z2573 98),Z6827,(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3296⟩,⟨⟨Z796,(R Z5014 u36 36),Z796,Z796⟩,⟨(R u91 Z1591 91),Z6000,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2804 u102 102),Z7003,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3517⟩⟩,⟨⟨⟨Z35,Z3866,Z35,Z35⟩,⟨Z1026,Z5188,Z1026,Z1026⟩,⟨(R (R Z2058 u102 102) u103 103),(R (R Z6382 u47 47) u111 111),(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,⟨(R u57 Z2951 57),Z7460,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z443 65),(R (R (R Z4805 u8 8) u22 22) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1249,Z5416,Z1249,Z1249⟩,⟨Z2361,(R (R Z6688 u47 47) u111 111),Z2361,Z2361⟩,⟨Z3198,Z7721,Z3198,Z3198⟩⟩,⟨⟨(R u10 Z676 10),Z4905,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1500,Z5751,Z1500,Z1500⟩,⟨(R Z2645 u116 116),Z6871,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3315⟩,⟨⟨Z822,Z5037,Z822,Z822⟩,⟨Z1635,Z6056,Z1635,Z1635⟩,⟨Z2841,Z7035,Z2841,Z2841⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4738 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1132,(R Z5322 u22 22),Z1132,Z1132⟩,⟨(R u44 (R u10 Z2130 10) 44),Z6488,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7504,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4835 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1348,(R (R Z5468 u22 22) u36 36),Z1348,Z1348⟩,⟨(R u44 Z2448 44),Z6730,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3239,(R (R Z7790 u47 47) u111 111),Z3239,Z3239⟩⟩,⟨⟨Z699,(R Z4942 u36 36),Z699,Z699⟩,⟨Z1534,Z5799,Z1534,Z1534⟩,⟨(R u52 (R Z2673 u36 36) 52),Z6929,(R u52 (R Z2673 u36 36) 52),(R u52 (R Z2673 u36 36) 52)⟩,Z3359⟩,⟨⟨(R Z904 u22 22),Z5082,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1654,Z6092,Z1654,Z1654⟩,⟨(R u52 Z2866 52),(R (R Z7338 u47 47) u111 111),(R u52 Z2866 52),(R u52 Z2866 52)⟩,Z3644⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4757 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1148,Z5369,Z1148,Z1148⟩,⟨(R u44 Z2235 44),Z6592,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z3117 57),Z7545,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z608,(R (R Z4857 u8 8) u72 72),Z608,Z608⟩,⟨(R u91 Z1388 91),(R Z5502 u22 22),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2486 u108 108) u111 111),Z6787,(R (R Z2486 u108 108) u111 111),(R (R Z2486 u108 108) u111 111)⟩,⟨Z3273,(R (R Z7846 u47 47) u111 111),Z3273,Z3273⟩⟩,⟨⟨Z725,(R Z4964 u22 22),Z725,Z725⟩,⟨Z1551,Z5863,Z1551,Z1551⟩,⟨(R (R Z2777 u22 22) u38 38),Z6953,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3446⟩,⟨⟨Z926,Z5116,Z926,Z926⟩,⟨(R Z1786 u36 36),Z6270,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2893,(R (R Z7383 u47 47) u111 111),Z2893,Z2893⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3818,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z989,Z5173,Z989,Z989⟩,⟨(R u101 Z1901 101),(R (R Z6332 u47 47) u111 111),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2936 121),Z7428,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z4793 u8 8) u72 72),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R (R Z1227 u8 8) u22 22),Z5400,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2341,(R (R Z6655 u47 47) u111 111),Z2341,Z2341⟩,⟨Z3181,Z7675,Z3181,Z3181⟩⟩,⟨⟨Z657,(R (R Z4889 u8 8) u72 72),Z657,Z657⟩,⟨Z1446,Z5721,Z1446,Z1446⟩,⟨Z2585,Z6837,Z2585,Z2585⟩,Z3302⟩,⟨⟨(R Z801 u8 8),(R Z5018 u36 36),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1598 91),Z6017,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2813,Z7008,Z2813,Z2813⟩,Z3524⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3879,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1036,Z5192,Z1036,Z1036⟩,⟨(R (R Z2063 u72 72) u102 102),Z6400,(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,⟨(R u121 Z2974 121),Z7466,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u10 Z465 10),(R (R (R Z4809 u8 8) u22 22) u72 72),(R u10 Z465 10),(R u10 Z465 10)⟩,⟨(R Z1253 u72 72),(R Z5436 u22 22),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2368,Z6710,Z2368,Z2368⟩,⟨Z3202,Z7730,Z3202,Z3202⟩⟩,⟨⟨Z680,Z4912,Z680,Z680⟩,⟨Z1506,(R Z5771 u36 36),Z1506,Z1506⟩,⟨(R u52 Z2651 52),(R (R Z6876 u47 47) u111 111),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3321⟩,⟨⟨(R Z827 u72 72),Z5044,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1642,Z6068,Z1642,Z1642⟩,⟨(R Z2853 u103 103),(R (R Z7302 u47 47) u111 111),(R Z2853 u103 103),(R Z2853 u103 103)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4742 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1136,(R Z5326 u22 22),Z1136,Z1136⟩,⟨Z2170,(R (R Z6516 u47 47) u111 111),Z2170,Z2170⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7510,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4843 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1357 u74 74),(R Z5474 u22 22),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u44 Z2452 44),Z6770,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨(R Z3260 u111 111),Z7806,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z706,Z4946,Z706,Z706⟩,⟨Z1538,Z5841,Z1538,Z1538⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6934,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3376⟩,⟨⟨(R Z909 u22 22),(R Z5089 u22 22),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1658,Z6098,Z1658,Z1658⟩,⟨(R u52 Z2871 52),Z7347,(R u52 Z2871 52),(R u52 Z2871 52)⟩,Z3661⟩⟩,⟨⟨⟨Z182,(R (R Z4762 u8 8) u72 72),Z182,Z182⟩,⟨(R u21 Z1163 21),(R Z5376 u36 36),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6598,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z3137 121),(R (R Z7558 u47 47) u111 111),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R (R Z4864 u8 8) u36 36) u72 72),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1392 91),(R Z5508 u22 22),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u121 Z2523 121),Z6792,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3277⟩,⟨⟨(R u71 Z752 71),Z4980,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨(R u27 Z1559 27),Z5870,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2781,Z6958,Z2781,Z2781⟩,Z3469⟩,⟨⟨Z931,Z5125,Z931,Z931⟩,⟨(R (R Z1812 u97 97) u103 103),Z6282,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2900,(R (R Z7389 u47 47) u111 111),Z2900,Z2900⟩,Z3743⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3824,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1003,Z5177,Z1003,Z1003⟩,⟨(R u37 Z1970 37),Z6344,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2940 121),Z7438,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),(R (R Z4797 u8 8) u72 72),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103)⟩,⟨Z1232,Z5405,Z1232,Z1232⟩,⟨(R Z2350 u38 38),Z6666,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3187,(R (R Z7681 u47 47) u111 111),Z3187,Z3187⟩⟩,⟨⟨(R Z668 u69 69),(R (R Z4894 u8 8) u72 72),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1470,Z5735,Z1470,Z1470⟩,⟨Z2594,Z6854,Z2594,Z2594⟩,Z3307⟩,⟨⟨Z806,Z5024,Z806,Z806⟩,⟨Z1620,Z6022,Z1620,Z1620⟩,⟨Z2828,Z7014,Z2828,Z2828⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3987 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1040 u116 116),Z5292,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u121 Z2102 121),Z6462,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2978 121),Z7478,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u10 Z480 10),(R (R Z4821 u8 8) u72 72),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5447 u22 22),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2377 u102 102),Z6719,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3206,Z7773,Z3206,Z3206⟩⟩,⟨⟨(R u10 Z684 10),Z4916,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1513,(R Z5779 u36 36),Z1513,Z1513⟩,⟨(R u52 Z2658 52),Z6883,(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3327⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5052,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1646,Z6072,Z1646,Z1646⟩,⟨(R Z2858 u103 103),Z7314,(R Z2858 u103 103),(R Z2858 u103 103)⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4747 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1140,Z5340,Z1140,Z1140⟩,⟨(R Z2220 u108 108),Z6572,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R (R Z3099 u108 108) u116 116),Z7531,(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨(R u10 Z566 10),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u10 Z566 10),(R u10 Z566 10)⟩,⟨(R u91 Z1379 91),(R Z5490 u22 22),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2475,Z6776,Z2475,Z2475⟩,⟨Z3265,(R (R Z7811 u47 47) u111 111),Z3265,Z3265⟩⟩,⟨⟨Z713,(R Z4953 u22 22),Z713,Z713⟩,⟨Z1542,Z5848,Z1542,Z1542⟩,⟨(R u101 Z2734 101),Z6940,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3413⟩,⟨⟨Z914,(R Z5093 u22 22),Z914,Z914⟩,⟨(R u98 Z1754 98),Z6246,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2875,(R (R Z7365 u47 47) u111 111),Z2875,Z2875⟩,Z3668⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4773 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u71 Z1184 71),(R Z5380 u36 36),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u37 Z2281 37),(R (R Z6609 u47 47) u111 111),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z3144 121),Z7566,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z621,(R (R Z4873 u8 8) u72 72),Z621,Z621⟩,⟨(R u27 Z1400 27),Z5596,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2537 u97 97),Z6800,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3281⟩,⟨⟨(R u71 Z761 71),Z4986,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u27 Z1566 27),Z5966,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2788,(R (R Z6977 u47 47) u111 111),Z2788,Z2788⟩,Z3473⟩,⟨⟨Z935,Z5139,Z935,Z935⟩,⟨(R u98 Z1845 98),Z6305,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R Z2907 u116 116),Z7396,(R Z2907 u116 116),(R Z2907 u116 116)⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3837,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u52 Z1009 52),Z5181,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z6366,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2944 121),Z7455,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z406,(R (R (R Z4801 u8 8) u22 22) u72 72),Z406,Z406⟩,⟨Z1240,Z5410,Z1240,Z1240⟩,⟨(R Z2355 u38 38),(R (R Z6680 u47 47) u111 111),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3194,(R (R Z7700 u47 47) u111 111),Z3194,Z3194⟩⟩,⟨⟨(R u10 Z672 10),(R (R Z4900 u8 8) u72 72),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R Z1495 u85 85),Z5747,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2639,Z6860,Z2639,Z2639⟩,Z3311⟩,⟨⟨Z813,Z5029,Z813,Z813⟩,⟨Z1626,Z6040,Z1626,Z1626⟩,⟨Z2834,(R (R Z7028 u47 47) u111 111),Z2834,Z2834⟩,Z3563⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z4733 u8 8) u72 72),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R Z5317 u22 22) u36 36),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨Z2117,(R (R Z6476 u47 47) u111 111),Z2117,Z2117⟩,⟨(R u121 Z2982 121),Z7486,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u10 Z484 10),(R (R Z4829 u8 8) u72 72),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u10 Z1319 10),(R Z5460 u22 22),(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R Z2381 u102 102),Z6725,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3210,Z7784,Z3210,Z3210⟩⟩,⟨⟨(R u10 Z688 10),Z4920,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1527,Z5789,Z1527,Z1527⟩,⟨(R u52 (R Z2668 u36 36) 52),Z6923,(R u52 (R Z2668 u36 36) 52),(R u52 (R Z2668 u36 36) 52)⟩,Z3352⟩,⟨⟨(R u65 Z872 65),Z5074,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1650,(R (R Z6082 u47 47) u111 111),Z1650,Z1650⟩,⟨Z2862,Z7332,Z2862,Z2862⟩,Z3615⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4752 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1144 u85 85),Z5354,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u44 Z2227 44),(R (R Z6584 u47 47) u111 111),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R (R Z3103 u108 108) u116 116),Z7540,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R (R Z4853 u8 8) u72 72),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u91 Z1383 91),(R Z5495 u22 22),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R Z2482 u108 108) u111 111),Z6781,(R (R Z2482 u108 108) u111 111),(R (R Z2482 u108 108) u111 111)⟩,⟨Z3269,(R (R Z7834 u47 47) u111 111),Z3269,Z3269⟩⟩,⟨⟨(R Z720 u74 74),(R Z4959 u22 22),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1547,Z5852,Z1547,Z1547⟩,⟨Z2753,Z6945,Z2753,Z2753⟩,Z3420⟩,⟨⟨Z921,(R Z5100 u22 22),Z921,Z921⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6261,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2879,(R (R Z7372 u47 47) u111 111),Z2879,Z2879⟩,Z3691⟩⟩,⟨⟨⟨Z247,(R (R (R Z4784 u8 8) u22 22) u72 72),Z247,Z247⟩,⟨Z1201,Z5386,Z1201,Z1201⟩,⟨(R u101 Z2307 101),Z6618,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3166,(R (R Z7655 u47 47) u111 111),Z3166,Z3166⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z4879 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1423 91),Z5636,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2548,Z6821,Z2548,Z2548⟩,Z3291⟩,⟨⟨Z783,Z4998,Z783,Z783⟩,⟨(R u91 Z1584 91),Z5986,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2797,Z6986,Z2797,Z2797⟩,Z3491⟩,⟨⟨(R u91 Z970 91),Z5144,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R Z1869 u108 108) u116 116),Z6316,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u57 Z2915 57),Z7403,(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3814,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z980 91),Z5159,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1883 37),(R (R Z6329 u47 47) u111 111),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 Z2933 121),Z7410,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4790 u8 8) u72 72),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1223 u22 22),Z5394,(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R Z2325 u111 111),Z6628,(R Z2325 u111 111),(R Z2325 u111 111)⟩,⟨Z3178,Z7664,Z3178,Z3178⟩⟩,⟨⟨Z651,(R (R Z4886 u8 8) u72 72),Z651,Z651⟩,⟨(R u91 Z1428 91),Z5689,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2574,Z6830,Z2574,Z2574⟩,Z3299⟩,⟨⟨(R Z798 u8 8),(R Z5015 u36 36),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1592 91),Z6006,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2805 u102 102),(R (R Z7004 u47 47) u111 111),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1027,Z5189,Z1027,Z1027⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z6390,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨(R u57 Z2952 57),Z7462,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4806 u8 8) u22 22) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1250 u72 72),Z5417,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2362,Z6702,Z2362,Z2362⟩,⟨Z3199,(R (R Z7724 u47 47) u111 111),Z3199,Z3199⟩⟩,⟨⟨(R u10 Z677 10),(R Z4906 u22 22),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1501,(R Z5761 u36 36),Z1501,Z1501⟩,⟨Z2646,Z6872,Z2646,Z2646⟩,Z3316⟩,⟨⟨(R Z824 u72 72),Z5039,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1636,Z6058,Z1636,Z1636⟩,⟨Z2845,Z7036,Z2845,Z2845⟩,Z3575⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4739 u8 8) u72 72),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1133,(R Z5323 u22 22),Z1133,Z1133⟩,⟨(R u98 Z2148 98),Z6498,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7506,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4836 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1351,(R (R Z5469 u22 22) u36 36),Z1351,Z1351⟩,⟨Z2449,Z6765,Z2449,Z2449⟩,⟨Z3246,Z7794,Z3246,Z3246⟩⟩,⟨⟨Z700,Z4943,Z700,Z700⟩,⟨Z1535,Z5805,Z1535,Z1535⟩,⟨Z2700,Z6930,Z2700,Z2700⟩,Z3372⟩,⟨⟨(R Z905 u22 22),Z5083,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1655,Z6093,Z1655,Z1655⟩,⟨Z2868,Z7340,Z2868,Z2868⟩,Z3645⟩⟩,⟨⟨⟨Z176,(R (R Z4759 u8 8) u72 72),Z176,Z176⟩,⟨(R u21 Z1149 21),Z5370,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u44 Z2236 44),Z6593,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z3118 57),(R (R Z7552 u47 47) u111 111),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z612 u74 74),(R (R Z4858 u8 8) u72 72),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u91 Z1389 91),(R Z5504 u22 22),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2487 u108 108),(R (R Z6788 u47 47) u111 111),(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3274,(R (R Z7847 u47 47) u111 111),Z3274,Z3274⟩⟩,⟨⟨Z727,(R Z4965 u22 22),Z727,Z727⟩,⟨Z1552,Z5864,Z1552,Z1552⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6954 u47 47) u111 111),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3447⟩,⟨⟨Z927,Z5121,Z927,Z927⟩,⟨(R Z1787 u36 36),Z6272,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2894,Z7385,Z2894,Z2894⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3820,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z992,Z5174,Z992,Z992⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),Z6338,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,⟨(R u121 Z2937 121),(R (R Z7429 u47 47) u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z4794 u8 8) u72 72),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1228,Z5401,Z1228,Z1228⟩,⟨Z2342,(R (R Z6656 u47 47) u111 111),Z2342,Z2342⟩,⟨Z3182,Z7676,Z3182,Z3182⟩⟩,⟨⟨Z660,(R (R Z4890 u8 8) u72 72),Z660,Z660⟩,⟨Z1447,Z5728,Z1447,Z1447⟩,⟨(R u98 Z2586 98),Z6850,(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3304⟩,⟨⟨(R Z802 u8 8),Z5021,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1606,Z6018,Z1606,Z1606⟩,⟨Z2815,Z7010,Z2815,Z2815⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3880,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1037 u116 116),Z5199,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u121 Z2093 121),Z6450,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2975 121),Z7467,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u10 Z472 10),(R (R (R Z4810 u8 8) u22 22) u72 72),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5439 u22 22),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2371,Z6715,Z2371,Z2371⟩,⟨Z3203,Z7731,Z3203,Z3203⟩⟩,⟨⟨Z681,Z4913,Z681,Z681⟩,⟨Z1507,(R Z5774 u36 36),Z1507,Z1507⟩,⟨(R u52 Z2652 52),(R (R Z6877 u47 47) u111 111),(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3323⟩,⟨⟨(R Z828 u72 72),Z5047,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1643,Z6069,Z1643,Z1643⟩,⟨(R Z2855 u103 103),Z7304,(R Z2855 u103 103),(R Z2855 u103 103)⟩,Z3596⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4743 u8 8) u72 72),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1137,Z5334,Z1137,Z1137⟩,⟨(R u44 Z2172 44),Z6522,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z3052,Z7513,Z3052,Z3052⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4845 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1358 u74 74),(R Z5478 u22 22),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u44 Z2453 44),Z6771,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨(R Z3262 u111 111),Z7807,(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨Z707,Z4947,Z707,Z707⟩,⟨Z1539,Z5844,Z1539,Z1539⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6935,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3378⟩,⟨⟨Z910,(R Z5090 u22 22),Z910,Z910⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6100,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2872 52),(R (R Z7348 u47 47) u111 111),(R u52 Z2872 52),(R u52 Z2872 52)⟩,Z3663⟩⟩,⟨⟨⟨Z187,(R (R Z4764 u8 8) u72 72),Z187,Z187⟩,⟨(R Z1173 u7 7),(R Z5377 u36 36),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6600,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z3138 121),(R (R Z7559 u47 47) u111 111),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4868 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1393 91),Z5572,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u121 Z2525 121),Z6794,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3278⟩,⟨⟨Z753,(R Z4981 u36 36),Z753,Z753⟩,⟨(R u27 Z1560 27),Z5871,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2783,Z6973,Z2783,Z2783⟩,Z3470⟩,⟨⟨Z932,Z5127,Z932,Z932⟩,⟨(R (R Z1813 u97 97) u103 103),Z6284,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2901,(R (R Z7390 u47 47) u111 111),Z2901,Z2901⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3825,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u52 Z1005 52),Z5178,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z2011,Z6354,Z2011,Z2011⟩,⟨(R u121 Z2941 121),(R (R Z7439 u47 47) u111 111),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),(R (R Z4798 u8 8) u72 72),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103)⟩,⟨Z1234,Z5407,Z1234,Z1234⟩,⟨(R Z2351 u38 38),Z6668,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3188,Z7685,Z3188,Z3188⟩⟩,⟨⟨(R Z669 u69 69),(R (R Z4895 u8 8) u72 72),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1476,Z5736,Z1476,Z1476⟩,⟨(R u52 Z2600 52),Z6855,(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3308⟩,⟨⟨Z807,Z5026,Z807,Z807⟩,⟨Z1621,Z6023,Z1621,Z1621⟩,⟨Z2829,Z7015,Z2829,Z2829⟩,Z3547⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z4003 u8 8) u72 72),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1041 u116 116),(R Z5313 u22 22),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u121 Z2106 121),Z6464,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2979 121),(R (R Z7480 u47 47) u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u10 Z481 10),(R (R Z4822 u8 8) u72 72),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5450 u22 22),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2378,Z6720,Z2378,Z2378⟩,⟨Z3207,Z7774,Z3207,Z3207⟩⟩,⟨⟨Z685,Z4917,Z685,Z685⟩,⟨(R Z1521 u22 22),(R Z5780 u36 36),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u52 Z2660 52),Z6917,(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3339⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5054,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1647,Z6078,Z1647,Z1647⟩,⟨Z2859,(R (R Z7315 u47 47) u111 111),Z2859,Z2859⟩,Z3604⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4748 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1141,Z5341,Z1141,Z1141⟩,⟨(R (R Z2221 u108 108) u111 111),Z6578,(R (R Z2221 u108 108) u111 111),(R (R Z2221 u108 108) u111 111)⟩,⟨(R Z3100 u116 116),Z7533,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4850 u8 8) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1380 91),(R Z5491 u22 22),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2476,Z6777,Z2476,Z2476⟩,⟨Z3266,Z7815,Z3266,Z3266⟩⟩,⟨⟨Z717,(R Z4955 u22 22),Z717,Z717⟩,⟨Z1543,Z5849,Z1543,Z1543⟩,⟨(R u101 Z2738 101),(R (R Z6941 u47 47) u111 111),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3415⟩,⟨⟨Z916,(R Z5094 u22 22),Z916,Z916⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z6248,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R u52 Z2876 52),Z7367,(R u52 Z2876 52),(R u52 Z2876 52)⟩,Z3670⟩⟩,⟨⟨⟨Z191,(R (R Z4777 u8 8) u72 72),Z191,Z191⟩,⟨(R u71 Z1193 71),Z5382,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u37 Z2284 37),(R (R Z6610 u47 47) u111 111),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z3149 121),(R (R Z7638 u47 47) u111 111),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z4874 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1401 27),Z5601,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2541,(R (R Z6801 u47 47) u111 111),Z2541,Z2541⟩,Z3282⟩,⟨⟨(R u71 Z764 71),Z4987,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u27 Z1570 27),Z5970,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2790,Z6979,Z2790,Z2790⟩,Z3475⟩,⟨⟨(R u27 Z941 27),Z5140,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u98 Z1848 98),Z6307,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R Z2908 u116 116),Z7399,(R Z2908 u116 116),(R Z2908 u116 116)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3840,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1016,Z5183,Z1016,Z1016⟩,⟨(R (R Z2035 u8 8) u38 38),Z6370,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2945 121),(R (R Z7456 u47 47) u111 111),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R (R (R Z4802 u8 8) u22 22) u72 72),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1242,Z5411,Z1242,Z1242⟩,⟨Z2356,(R (R Z6682 u47 47) u111 111),Z2356,Z2356⟩,⟨Z3195,Z7703,Z3195,Z3195⟩⟩,⟨⟨Z673,(R (R Z4901 u8 8) u72 72),Z673,Z673⟩,⟨Z1496,Z5748,Z1496,Z1496⟩,⟨(R Z2641 u116 116),Z6861,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3312⟩,⟨⟨Z815,Z5033,Z815,Z815⟩,⟨Z1628,Z6044,Z1628,Z1628⟩,⟨Z2836,(R (R Z7029 u47 47) u111 111),Z2836,Z2836⟩,Z3566⟩⟩,⟨⟨⟨Z88,(R (R Z4735 u8 8) u72 72),Z88,Z88⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R Z5318 u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u44 Z2118 44),Z6482,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2998,Z7487,Z2998,Z2998⟩⟩,⟨⟨(R u10 Z485 10),(R (R Z4831 u8 8) u72 72),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u10 Z1324 10),(R Z5461 u22 22),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2435,(R (R Z6726 u47 47) u111 111),Z2435,Z2435⟩,⟨Z3211,Z7785,Z3211,Z3211⟩⟩,⟨⟨(R u10 Z689 10),(R Z4937 u22 22),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1529,Z5790,Z1529,Z1529⟩,⟨(R u52 (R Z2670 u36 36) 52),Z6924,(R u52 (R Z2670 u36 36) 52),(R u52 (R Z2670 u36 36) 52)⟩,Z3353⟩,⟨⟨(R Z878 u85 85),Z5075,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1651,(R (R Z6083 u47 47) u111 111),Z1651,Z1651⟩,⟨Z2863,Z7334,Z2863,Z2863⟩,Z3619⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R (R Z4753 u8 8) u22 22) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1145 u85 85),Z5361,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u44 Z2229 44),Z6589,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z3106 57),(R (R Z7541 u47 47) u111 111),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R (R Z4854 u8 8) u72 72),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u91 Z1384 91),(R Z5496 u22 22),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2483 u108 108) u111 111),Z6782,(R (R Z2483 u108 108) u111 111),(R (R Z2483 u108 108) u111 111)⟩,⟨Z3270,(R (R Z7835 u47 47) u111 111),Z3270,Z3270⟩⟩,⟨⟨(R Z722 u74 74),(R Z4960 u22 22),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1548,Z5853,Z1548,Z1548⟩,⟨Z2764,Z6947,Z2764,Z2764⟩,Z3441⟩,⟨⟨Z922,Z5104,Z922,Z922⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6262,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2887,Z7374,Z2887,Z2887⟩,Z3692⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4786 u8 8) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1206,Z5387,Z1206,Z1206⟩,⟨(R u101 Z2310 101),Z6620,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3172,Z7657,Z3172,Z3172⟩⟩,⟨⟨(R Z644 u5 5),(R (R Z4880 u8 8) u72 72),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1424 91),Z5643,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u52 Z2552 52),Z6823,(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3292⟩,⟨⟨Z784,Z5008,Z784,Z784⟩,⟨(R u91 Z1585 91),Z5994,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2800 u102 102),(R (R Z6987 u47 47) u111 111),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3493⟩,⟨⟨(R u91 Z971 91),Z5145,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1878 37),Z6318,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u57 Z2929 57),Z7405,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3816,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z982 91),Z5168,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1885 37),(R (R Z6330 u47 47) u111 111),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2934 121),Z7425,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z4791 u8 8) u72 72),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R (R Z1224 u8 8) u22 22),Z5398,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨Z2329,(R (R Z6653 u47 47) u111 111),Z2329,Z2329⟩,⟨Z3179,Z7665,Z3179,Z3179⟩⟩,⟨⟨Z654,(R (R Z4887 u8 8) u72 72),Z654,Z654⟩,⟨(R u91 Z1429 91),Z5691,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u98 Z2577 98),Z6833,(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3300⟩,⟨⟨(R Z799 u8 8),(R Z5016 u36 36),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1596 91),(R (R Z6010 u47 47) u111 111),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2806,Z7006,Z2806,Z2806⟩,Z3521⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3873,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1029,Z5190,Z1029,Z1029⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),Z6394,(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,⟨(R u57 Z2953 57),(R (R Z7463 u47 47) u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4807 u8 8) u22 22) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1251 u72 72),(R Z5431 u22 22),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2365,Z6704,Z2365,Z2365⟩,⟨Z3200,(R (R Z7725 u47 47) u111 111),Z3200,Z3200⟩⟩,⟨⟨(R u10 Z678 10),Z4909,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1503,(R Z5763 u36 36),Z1503,Z1503⟩,⟨(R u52 Z2648 52),Z6873,(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3317⟩,⟨⟨(R Z825 u72 72),Z5042,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1640,Z6060,Z1640,Z1640⟩,⟨Z2847,Z7299,Z2847,Z2847⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4740 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1134,(R Z5324 u22 22),Z1134,Z1134⟩,⟨(R u98 Z2160 98),Z6512,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7507 u47 47) u111 111),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4838 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1354 u74 74),(R (R Z5471 u22 22) u36 36),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2450,Z6767,Z2450,Z2450⟩,⟨(R Z3258 u111 111),(R (R Z7803 u47 47) u111 111),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z701,Z4944,Z701,Z701⟩,⟨Z1536,Z5820,Z1536,Z1536⟩,⟨(R u37 Z2703 37),Z6931,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3373⟩,⟨⟨(R Z906 u22 22),Z5084,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1656,Z6094,Z1656,Z1656⟩,⟨Z2869,Z7341,Z2869,Z2869⟩,Z3649⟩⟩,⟨⟨⟨Z177,(R (R Z4760 u8 8) u72 72),Z177,Z177⟩,⟨(R u21 Z1150 21),Z5371,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u44 Z2239 44),Z6594,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z3132 121),Z7554,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R (R Z4862 u8 8) u36 36) u72 72),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u91 Z1390 91),(R Z5506 u22 22),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u121 Z2516 121),Z6790,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3275,(R (R Z7848 u47 47) u111 111),Z3275,Z3275⟩⟩,⟨⟨(R (R Z750 u7 7) u47 47),Z4967,(R (R Z750 u7 7) u47 47),(R (R Z750 u7 7) u47 47)⟩,⟨(R u27 Z1554 27),Z5867,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6956,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3449⟩,⟨⟨Z929,Z5123,Z929,Z929⟩,⟨(R Z1788 u36 36),(R (R Z6274 u47 47) u111 111),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2895,Z7386,Z2895,Z2895⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3821,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1001,Z5175,Z1001,Z1001⟩,⟨(R u37 Z1959 37),Z6340,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2938 121),Z7431,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u71 Z343 71),(R (R Z4795 u8 8) u72 72),(R u71 Z343 71),(R u71 Z343 71)⟩,⟨Z1229,Z5403,Z1229,Z1229⟩,⟨Z2345,Z6662,Z2345,Z2345⟩,⟨Z3184,(R (R Z7679 u47 47) u111 111),Z3184,Z3184⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4891 u8 8) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u21 Z1455 21),Z5733,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u98 Z2587 98),(R (R Z6851 u47 47) u111 111),(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3305⟩,⟨⟨(R Z803 u8 8),Z5022,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1609,Z6019,Z1609,Z1609⟩,⟨Z2824,(R (R Z7011 u47 47) u111 111),Z2824,Z2824⟩,Z3539⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3881,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R Z1038 u116 116),Z5201,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u121 Z2096 121),Z6458,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2976 121),(R (R Z7474 u47 47) u111 111),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u10 Z475 10),(R (R (R Z4811 u8 8) u22 22) u72 72),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5441 u22 22),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2374,Z6716,Z2374,Z2374⟩,⟨Z3204,Z7770,Z3204,Z3204⟩⟩,⟨⟨(R u10 Z682 10),Z4914,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1510,(R Z5775 u36 36),Z1510,Z1510⟩,⟨(R u52 Z2654 52),Z6881,(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3325⟩,⟨⟨(R Z829 u72 72),Z5048,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1644,Z6070,Z1644,Z1644⟩,⟨(R Z2856 u103 103),Z7311,(R Z2856 u103 103),(R Z2856 u103 103)⟩,Z3598⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4744 u8 8) u72 72),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1138,Z5335,Z1138,Z1138⟩,⟨(R (R Z2217 u108 108) u111 111),Z6526,(R (R Z2217 u108 108) u111 111),(R (R Z2217 u108 108) u111 111)⟩,⟨(R u52 (R u44 Z3069 44) 52),Z7516,(R u52 (R u44 Z3069 44) 52),(R u52 (R u44 Z3069 44) 52)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4846 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1377 27),(R Z5485 u22 22),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2454 44),Z6773,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨(R Z3263 u111 111),(R (R Z7809 u47 47) u111 111),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z711,Z4948,Z711,Z711⟩,⟨Z1540,Z5845,Z1540,Z1540⟩,⟨(R u101 Z2729 101),Z6937,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3380⟩,⟨⟨Z911,(R Z5091 u22 22),Z911,Z911⟩,⟨(R u98 Z1752 98),Z6234,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2873,Z7351,Z2873,Z2873⟩,Z3665⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4765 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u71 Z1180 71),(R Z5378 u36 36),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6606,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z3142 121),(R (R Z7560 u47 47) u111 111),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R Z4869 u8 8) u72 72),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u27 Z1395 27),Z5574,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u121 Z2529 121),Z6797,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3279⟩,⟨⟨(R u71 Z755 71),Z4984,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨(R u27 Z1564 27),Z5954,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2784,Z6974,Z2784,Z2784⟩,Z3471⟩,⟨⟨Z933,Z5132,Z933,Z933⟩,⟨(R (R Z1814 u97 97) u103 103),Z6294,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2905,(R (R Z7391 u47 47) u111 111),Z2905,Z2905⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u52 Z1007 52),Z5179,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R (R Z2032 u36 36) u38 38),Z6356,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨(R u121 Z2942 121),Z7442,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),(R (R (R Z4799 u8 8) u22 22) u72 72),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103)⟩,⟨Z1236,Z5408,Z1236,Z1236⟩,⟨(R Z2353 u38 38),Z6670,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3192,Z7686,Z3192,Z3192⟩⟩,⟨⟨(R Z670 u69 69),(R (R Z4898 u8 8) u72 72),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1483,Z5737,Z1483,Z1483⟩,⟨Z2620,Z6857,Z2620,Z2620⟩,Z3309⟩,⟨⟨Z809,Z5027,Z809,Z809⟩,⟨Z1622,Z6026,Z1622,Z1622⟩,⟨Z2830,(R (R Z7022 u47 47) u111 111),Z2830,Z2830⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4035 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1053 21),(R Z5315 u22 22),(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u121 Z2109 121),Z6470,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2980 121),(R (R Z7481 u47 47) u111 111),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u10 Z482 10),(R (R Z4826 u8 8) u72 72),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5452 u22 22),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2379 u102 102),Z6722,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3208,Z7775,Z3208,Z3208⟩⟩,⟨⟨Z686,Z4918,Z686,Z686⟩,⟨(R Z1524 u22 22),(R Z5781 u36 36),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u52 Z2662 52),Z6920,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3341⟩,⟨⟨(R u65 Z859 65),Z5055,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1648,Z6080,Z1648,Z1648⟩,⟨(R u52 Z2860 52),Z7317,(R u52 Z2860 52),(R u52 Z2860 52)⟩,Z3613⟩⟩,⟨⟨⟨Z141,(R (R Z4749 u8 8) u72 72),Z141,Z141⟩,⟨(R Z1142 u85 85),Z5350,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u44 Z2224 44),Z6580,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R Z3101 u108 108),(R (R Z7534 u47 47) u111 111),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u10 Z576 10),(R (R Z4851 u8 8) u72 72),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u91 Z1381 91),(R Z5492 u22 22),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2477,Z6778,Z2477,Z2477⟩,⟨Z3267,Z7816,Z3267,Z3267⟩⟩,⟨⟨(R Z718 u74 74),(R Z4957 u22 22),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1544,Z5850,Z1544,Z1544⟩,⟨(R u101 Z2740 101),Z6943,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3417⟩,⟨⟨Z918,(R Z5098 u22 22),Z918,Z918⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z6250,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R u52 Z2877 52),Z7368,(R u52 Z2877 52),(R u52 Z2877 52)⟩,Z3689⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4781 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u71 Z1194 71),Z5383,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u37 Z2285 37),(R (R Z6611 u47 47) u111 111),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3150 121),Z7652,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z4876 u8 8) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1421 91),(R Z5612 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u52 Z2542 52),Z6803,(R u52 Z2542 52),(R u52 Z2542 52)⟩,Z3283⟩,⟨⟨(R Z773 u111 111),Z4989,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u27 Z1571 27),Z5974,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2792,Z6980,Z2792,Z2792⟩,Z3488⟩,⟨⟨(R u27 Z947 27),Z5141,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1851,Z6308,Z1851,Z1851⟩,⟨(R Z2910 u116 116),Z7400,(R Z2910 u116 116),(R Z2910 u116 116)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1018,Z5184,Z1018,Z1018⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6372,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨Z2946,Z7458,Z2946,Z2946⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R (R (R Z4803 u8 8) u22 22) u36 36) u72 72),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1245,Z5412,Z1245,Z1245⟩,⟨Z2358,(R (R Z6684 u47 47) u111 111),Z2358,Z2358⟩,⟨Z3196,(R (R Z7707 u47 47) u111 111),Z3196,Z3196⟩⟩,⟨⟨Z674,(R (R Z4902 u8 8) u72 72),Z674,Z674⟩,⟨(R Z1498 u85 85),Z5749,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2642 u116 116),Z6862,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3313⟩,⟨⟨Z816,Z5034,Z816,Z816⟩,⟨Z1629,Z6046,Z1629,Z1629⟩,⟨Z2837,(R (R Z7030 u47 47) u111 111),Z2837,Z2837⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4736 u8 8) u22 22) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R Z5320 u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u44 (R u10 Z2121 10) 44),Z6484,(R u44 (R u10 Z2121 10) 44),(R u44 (R u10 Z2121 10) 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7488,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4832 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1329,(R Z5462 u22 22),Z1329,Z1329⟩,⟨(R u44 Z2446 44),Z6728,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3233,(R (R Z7788 u47 47) u111 111),Z3233,Z3233⟩⟩,⟨⟨(R u10 Z690 10),Z4939,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1530,Z5793,Z1530,Z1530⟩,⟨(R u52 (R Z2671 u36 36) 52),Z6926,(R u52 (R Z2671 u36 36) 52),(R u52 (R Z2671 u36 36) 52)⟩,Z3355⟩,⟨⟨Z883,Z5077,Z883,Z883⟩,⟨Z1652,(R (R Z6084 u47 47) u111 111),Z1652,Z1652⟩,⟨(R u52 Z2864 52),Z7335,(R u52 Z2864 52),(R u52 Z2864 52)⟩,Z3620⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4755 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1146 u85 85),Z5366,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u44 Z2230 44),Z6590,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z3111 57),Z7543,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4855 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1385 91),(R Z5498 u22 22),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2484 u108 108) u111 111),Z6784,(R (R Z2484 u108 108) u111 111),(R (R Z2484 u108 108) u111 111)⟩,⟨Z3271,(R (R Z7836 u47 47) u111 111),Z3271,Z3271⟩⟩,⟨⟨(R Z723 u74 74),(R Z4962 u22 22),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1549,Z5854,Z1549,Z1549⟩,⟨(R Z2774 u38 38),Z6950,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3443⟩,⟨⟨Z924,Z5111,Z924,Z924⟩,⟨Z1765,Z6263,Z1765,Z1765⟩,⟨Z2888,Z7375,Z2888,Z2888⟩,Z3694⟩⟩,⟨⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R Z4787 u8 8) u72 72),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1208,Z5390,Z1208,Z1208⟩,⟨(R u101 Z2311 101),Z6622,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3173,Z7658,Z3173,Z3173⟩⟩,⟨⟨Z645,(R (R Z4883 u8 8) u72 72),Z645,Z645⟩,⟨(R u91 Z1425 91),Z5656,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u52 Z2554 52),(R (R Z6824 u47 47) u111 111),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3293⟩,⟨⟨Z789,Z5009,Z789,Z789⟩,⟨(R u91 Z1586 91),Z5996,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2802 u102 102),Z6990,(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3495⟩,⟨⟨(R u91 Z973 91),Z5146,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1879 37),Z6320,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2930 121),(R (R Z7406 u47 47) u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3810⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37359 ok37359)
