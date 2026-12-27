import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s30572 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244331) (lf 57349) (lf 57349)) (node (lf 15235080355) (lf 8486529186987256873000) (lf 15235080355) (lf 15235080355)) (node (lf 4362592287) (lf 11811577904) (lf 4362592287) (lf 4362592287)) (node (lf 132507057823917) (lf 7674638256163890004000) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1425542) (lf 3309935) (lf 1425542) (lf 1425542)) (node (lf 3288703013) (lf 8264979113515059462196) (lf 3288703013) (lf 3288703013)) (node (lf 745549) (lf 8781316786604770230280) (lf 745549) (lf 745549)) (node (lf 958547) (lf 129756331606096) (lf 958547) (lf 958547))) (node (node (lf 7895918115861830975622) (lf 9150666008041444212760) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030849705) (lf 9150666047623862812768) (lf 132503030849705) (lf 132503030849705)) (node (lf 68725718605853) (lf 84671790792716) (lf 68725718605853) (lf 68725718605853)) (lf 2072701)) (node (node (lf 121506840682651) (lf 7084387480700872769566) (lf 121506840682651) (lf 121506840682651)) (node (lf 16711688377) (lf 1071955127001006092) (lf 16711688377) (lf 16711688377)) (node (lf 7852630117) (lf 8117306064141126238228) (lf 7852630117) (lf 7852630117)) (lf 141304359002305))) (node (node (node (lf 1409359877) (lf 3326269) (lf 1409359877) (lf 1409359877)) (node (lf 125906229469349) (lf 9371729710346070769708) (lf 125906229469349) (lf 125906229469349)) (node (lf 1581121) (lf 13960110160) (lf 1581121) (lf 1581121)) (node (lf 132507192090799) (lf 130852622024736) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1204243) (lf 3473791) (lf 1204243) (lf 1204243)) (node (lf 33538124849165) (lf 9298167921729048674362) (lf 33538124849165) (lf 33538124849165)) (node (lf 7584096337) (lf 87970057289736) (lf 7584096337) (lf 7584096337)) (lf 1728691)) (node (node (lf 828750302635278484) (lf 9371702679952213475356) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1482931) (lf 9372063008604333998182) (lf 1482931) (lf 1482931)) (node (lf 139103053766813) (lf 8707601870102859120652) (lf 139103053766813) (lf 139103053766813)) (lf 141304224653501)) (node (node (lf 121508719730829) (lf 7822194198753371848744) (lf 121508719730829) (lf 121508719730829)) (node (lf 1548349) (lf 1112485875318915098) (lf 1548349) (lf 1548349)) (node (lf 7584145509) (lf 129752305074196) (lf 7584145509) (lf 7584145509)) (lf 9482770506747171700928))) (node (node (node (lf 73735) (lf 3342667) (lf 73735) (lf 73735)) (node (lf 11342766215) (lf 9371846803936382615596) (lf 11342766215) (lf 11342766215)) (node (lf 141300197728417) (lf 15972884590) (lf 141300197728417) (lf 141300197728417)) (node (lf 8657969263) (lf 8117504231320823922724) (lf 8657969263) (lf 8657969263))) (node (node (lf 83417800140907063963435012) (lf 9297915701458217795608) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1062946280693858444) (lf 9298239982621621616704) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 64327672045589) (lf 8707655911099364409352) (lf 64327672045589) (lf 64327672045589)) (lf 16443547829)) (node (node (lf 120407194820755) (lf 9298023790048298139676) (lf 120407194820755) (lf 120407194820755)) (node (lf 9002857885867424759972) (lf 1112485874110955528) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8523538463) (lf 8781587004781436207116) (lf 8523538463) (lf 8523538463)) (lf 141304358887615)) (node (node (lf 12819112095) (lf 6862999535715749363752) (lf 12819112095) (lf 12819112095)) (node (lf 68723839311901) (lf 936836688792412192) (lf 68723839311901) (lf 68723839311901)) (node (lf 8121098313) (lf 8707601877799440515098) (lf 8121098313) (lf 8121098313)) (lf 3227913))) (node (node (node (lf 756688309476966532) (lf 3318163) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 101716705222821) (lf 9150620983040286703660) (lf 101716705222821) (lf 101716705222821)) (node (lf 15302459524) (lf 6936606350433440595976) (lf 15302459524) (lf 15302459524)) (node (lf 141303419363565) (lf 8117504237917893689392) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7822230218758660702340) (lf 8412580072309605793816) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3288719405) (lf 9372026963314640552008) (lf 3288719405) (lf 3288719405)) (node (lf 135254360342678) (lf 8781713103371979554824) (lf 135254360342678) (lf 135254360342678)) (lf 1153058410315284664)) (node (node (lf 51129237069837) (lf 9150666010240467468316) (lf 51129237069837) (lf 51129237069837)) (node (lf 1368215) (lf 1112473779751305228) (lf 1368215) (lf 1368215)) (node (lf 141302345474209) (lf 8117261028144852451348) (lf 141302345474209) (lf 141302345474209)) (lf 70927023611969)) (node (node (lf 123705863954585) (lf 9371810772940340330536) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557138589) (lf 846775147242684452) (lf 106115557138589) (lf 106115557138589)) (node (lf 16846266603) (lf 130852219371546) (lf 16846266603) (lf 16846266603)) (lf 3490073)))) (node (node (node (node (lf 286727) (lf 3440943) (lf 286727) (lf 286727)) (node (lf 88253503491431971867082756) (lf 9371972902526925963304) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341883) (lf 1112510066051481648) (lf 8523341883) (lf 8523341883)) (node (lf 1080994218402152620) (lf 8781442900588476366880) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 3288440841) (lf 3391859) (lf 3288440841) (lf 3288440841)) (node (lf 4094009381) (lf 8855301945472603127860) (lf 4094009381) (lf 4094009381)) (node (lf 1925339) (lf 6493947543058389352456) (lf 1925339) (lf 1925339)) (node (lf 2007267) (lf 8781641085360360095824) (lf 2007267) (lf 2007267))) (node (node (lf 10330428900450345598996) (lf 8264852999531353325596) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 132504104607917) (lf 9372063005305799114848) (lf 132504104607917) (lf 132504104607917)) (node (lf 68725718556701) (lf 6051252709085342334988) (lf 68725718556701) (lf 68725718556701)) (lf 68726792364093)) (node (node (lf 103914386186381) (lf 8855337962174994251806) (lf 103914386186381) (lf 103914386186381)) (node (lf 9150449853405299277976) (lf 806229005626982420) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15369789605) (lf 96766955749396) (lf 15369789605) (lf 15369789605)) (lf 141304358772929))) (node (node (node (lf 2483200005) (lf 3522881) (lf 2483200005) (lf 2483200005)) (node (lf 125906229436549) (lf 9297969755648862617644) (lf 125906229436549) (lf 125906229436549)) (node (lf 70922862469153) (lf 1112510068198965328) (lf 70922862469153) (lf 70922862469153)) (node (lf 131407411994799) (lf 9445723845626832846880) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10134659219) (lf 6641530511643681980440) (lf 10134659219) (lf 10134659219)) (node (lf 103915728511141) (lf 9372026955618059157562) (lf 103915728511141) (lf 103915728511141)) (node (lf 16107839688) (lf 9445453616455050592264) (lf 16107839688) (lf 16107839688)) (lf 8121131061)) (node (node (lf 1269787) (lf 8855211860285916020764) (lf 1269787) (lf 1269787)) (node (lf 33538930286613) (lf 9372081028500401651824) (lf 33538930286613) (lf 33538930286613)) (node (lf 139103053717661) (lf 7674638245168773726220) (lf 139103053717661) (lf 139103053717661)) (lf 139104127525053)) (node (node (lf 8117414157133615939724) (lf 8486276985408123666472) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723839311931) (lf 16577151002) (lf 68723839311931) (lf 68723839311931)) (node (lf 8121098343) (lf 8781641052375011262484) (lf 8121098343) (lf 8121098343)) (lf 9482761497348356702400))) (node (node (node (lf 11208302727) (lf 3260753) (lf 11208302727) (lf 11208302727)) (node (lf 11745419399) (lf 9371909854331165917228) (lf 11745419399) (lf 11745419399)) (node (lf 141300197630113) (lf 1112518865097424988) (lf 141300197630113) (lf 141300197630113)) (node (lf 70926084202545) (lf 120957285662756) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 117108257235091) (lf 8412490000317058220056) (lf 117108257235091) (lf 117108257235091)) (node (lf 1433647) (lf 9372081002112122585152) (lf 1433647) (lf 1433647)) (node (lf 14832804051) (lf 8707709954294892953608) (lf 14832804051) (lf 14832804051)) (lf 1040503)) (node (node (lf 981886983952629915) (lf 8265105201110486532124) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 93696104730989123072213014) (lf 1112503466297262088) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6510321745) (lf 130851279847436) (lf 6510321745) (lf 6510321745)) (lf 1153061708850118846)) (node (node (lf 1318945) (lf 9297969753449839362088) (lf 1318945) (lf 1318945)) (node (lf 68723570745373) (lf 12013797408) (lf 68723570745373) (lf 68723570745373)) (node (lf 13282196226605658701896) (lf 96767358402586) (lf 13282196226605658701896) (lf 13282196226605658701896)) (lf 3260685))) (node (node (node (lf 900812294652502148) (lf 3309929) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 6789194545579406164104) (lf 9372026947921477763116) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 6912925703) (lf 8707493781512778776584) (lf 6912925703) (lf 6912925703)) (node (lf 141303419363505) (lf 129754184122416) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1677910035) (lf 9371810764144247308312) (lf 1677910035) (lf 1677910035)) (node (lf 7583703087) (lf 9298185950421209350228) (lf 7583703087) (lf 7583703087)) (node (lf 6241869851) (lf 5903624713299868942348) (lf 6241869851) (lf 6241869851)) (lf 8523849851)) (node (node (lf 51129505521685) (lf 9372062967922403770396) (lf 51129505521685) (lf 51129505521685)) (node (lf 1515577) (lf 806241099718197260) (lf 1515577) (lf 1515577)) (node (lf 140752589652128) (lf 6051252713483388846100) (lf 140752589652128) (lf 140752589652128)) (lf 70926889525345)) (node (node (lf 123708011454621) (lf 9150485872852442087464) (lf 123708011454621) (lf 123708011454621)) (node (lf 139101174472861) (lf 12013830180) (lf 139101174472861) (lf 139101174472861)) (node (lf 1941613) (lf 9445723842328297963546) (lf 1941613) (lf 1941613)) (lf 3277083)))) (node (node (node (node (lf 1204357) (lf 3408183) (lf 1204357) (lf 1204357)) (node (lf 95119098552483) (lf 9371981909726180720680) (lf 95119098552483) (lf 95119098552483)) (node (lf 12953575583) (lf 1112519961656279088) (lf 12953575583) (lf 12953575583)) (node (lf 1957999) (lf 8781496943784004911136) (lf 1957999) (lf 1957999))) (node (node (lf 5436219405) (lf 3408249) (lf 5436219405) (lf 5436219405)) (node (lf 7315365933) (lf 9298167918430513791028) (lf 7315365933) (lf 7315365933)) (node (lf 5436448781) (lf 8117261021547782684680) (lf 5436448781) (lf 5436448781)) (node (lf 2023651) (lf 129757136912476) (lf 2023651) (lf 2023651))) (node (node (lf 84122774184073) (lf 6641584557038233780252) (lf 84122774184073) (lf 84122774184073)) (node (lf 1080961229026328744) (lf 9150666049822886068324) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 105181121531399715726917660) (lf 87970325725196) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 141304224768189)) (node (node (lf 103914654638229) (lf 8855473070163815612446) (lf 103914654638229) (lf 103914654638229)) (node (lf 94905178124558541550665754) (lf 846775146168942612) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1099008066820260004) (lf 8117414150532183326740) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 141304224686305))) (node (node (node (lf 1122437) (lf 3227975) (lf 1122437) (lf 1122437)) (node (lf 8412526037914533249156) (lf 8486367059599694495788) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115691323553) (lf 1112519963803762768) (lf 106115691323553) (lf 106115691323553)) (node (lf 1144046262788374702) (lf 96768029491236) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 14161207443) (lf 9297870665461944008728) (lf 14161207443) (lf 14161207443)) (node (lf 130304812916909) (lf 8855392024062220468288) (lf 130304812916909) (lf 130304812916909)) (node (lf 14698586323) (lf 90169080578056) (lf 14698586323) (lf 14698586323)) (lf 16980582645)) (node (node (lf 10404368998033204142098) (lf 7084360458003596869660) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 93091568025198314593337364) (lf 806225706286743560) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1135028616763703452) (lf 8781442889593360089100) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 9445872513899808129212)) (node (node (lf 18144022454295) (lf 7084333443002902364200) (lf 18144022454295) (lf 18144022454295)) (node (lf 33539064438813) (lf 1153019921233346586) (lf 33539064438813) (lf 33539064438813)) (node (lf 8121016361) (lf 6051252716781923729434) (lf 8121016361) (lf 8121016361)) (lf 3260675))) (node (node (node (lf 2751537159) (lf 3195229) (lf 2751537159) (lf 2751537159)) (node (lf 1384489) (lf 9150593961442522431532) (lf 1384489) (lf 1384489)) (node (lf 9445602264933595480224) (lf 1112519965682810988) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7584194609) (lf 8707854084876131860516) (lf 7584194609) (lf 7584194609))) (node (node (lf 99516339658901) (lf 6862999526919656341528) (lf 99516339658901) (lf 99516339658901)) (node (lf 11142328850567662002214) (lf 8486529204579442917448) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14832803989) (lf 8707800026287440527368) (lf 14832803989) (lf 14832803989)) (lf 2089207)) (node (node (lf 18143888236565) (lf 9298167905236374257692) (lf 18143888236565) (lf 18143888236565)) (node (lf 1515671) (lf 1062947927477813256) (lf 1515671) (lf 1515671)) (node (lf 6510223393) (lf 8781713105571002810380) (lf 6510223393) (lf 6510223393)) (lf 70927023841393)) (node (node (lf 6509830175) (lf 8855274917277769089064) (lf 6509830175) (lf 6509830175)) (node (lf 106115557187765) (lf 1112510064977739808) (lf 106115557187765) (lf 106115557187765)) (node (lf 1925227) (lf 8781496940485470027802) (lf 1925227) (lf 1925227)) (lf 3457297))) (node (node (node (lf 94568470126724) (lf 3260781) (lf 94568470126724) (lf 94568470126724)) (node (lf 828759099802173576) (lf 8855301942174068244526) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 179227241136134) (lf 5903624711100845686792) (lf 179227241136134) (lf 179227241136134)) (node (lf 132507057660081) (lf 8781641067768174051376) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10671562903) (lf 9298167903037351002136) (lf 10671562903) (lf 10671562903)) (node (lf 62126769446953) (lf 8855473100950141190230) (lf 62126769446953) (lf 62126769446953)) (node (lf 14832853203) (lf 7674512144379207122956) (lf 14832853203) (lf 14832853203)) (lf 16980599019)) (node (node (lf 33537050976269) (lf 8855193846986918133790) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362543129) (lf 936847138179645452) (lf 4362543129) (lf 4362543129)) (node (lf 15504023779) (lf 87970862596116) (lf 15504023779) (lf 15504023779)) (lf 70926621089857)) (node (node (lf 1008911880453079196) (lf 9298122875837170237480) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 139100905906333) (lf 1112519960850972708) (lf 139100905906333) (lf 139100905906333)) (node (lf 110016824868412175078228012) (lf 6493992592248802672672) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3178789)))) (node (node (node (node (lf 1335443) (lf 3178813) (lf 1335443) (lf 1335443)) (node (lf 125906229436579) (lf 9298275998224501112872) (lf 125906229436579) (lf 125906229436579)) (node (lf 17114325179) (lf 1112510066856788028) (lf 17114325179) (lf 17114325179)) (node (lf 13503584177088541573222) (lf 8781587015776552484896) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 5436219425) (lf 3219847) (lf 5436219425) (lf 5436219425)) (node (lf 59926672416805) (lf 8265006138411358617658) (lf 59926672416805) (lf 59926672416805)) (node (lf 1712209) (lf 6051252706886319079432) (lf 1712209) (lf 1712209)) (node (lf 2056403) (lf 140753327095916) (lf 2056403) (lf 2056403))) (node (node (lf 101715094446217) (lf 8486258964412544385052) (lf 101715094446217) (lf 101715094446217)) (node (lf 1466419) (lf 9372063007504822370404) (lf 1466419) (lf 1466419)) (node (lf 139103322218715) (lf 6493992581253686394892) (lf 139103322218715) (lf 139103322218715)) (lf 141304224719085)) (node (node (lf 121508719763613) (lf 6641602578033813061672) (lf 121508719763613) (lf 121508719763613)) (node (lf 1126004373065261234) (lf 1062947928283119636) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 135255904018658) (lf 8707800032884510294036) (lf 135255904018658) (lf 135255904018658)) (lf 141303956250817))) (node (node (node (lf 11074183301) (lf 3195211) (lf 11074183301) (lf 11074183301)) (node (lf 6912548903) (lf 9371810775139363586092) (lf 6912548903) (lf 6912548903)) (node (lf 106115557171361) (lf 15839158380) (lf 106115557171361) (lf 106115557171361)) (node (lf 7584211053) (lf 8117414159328276348964) (lf 7584211053) (lf 7584211053))) (node (node (lf 29139004497941) (lf 8412471985918548705304) (lf 29139004497941) (lf 29139004497941)) (node (lf 130303739076749) (lf 9371954901322555981888) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569875) (lf 9445471630853560107016) (lf 14698569875) (lf 14698569875)) (lf 16980549861)) (node (node (lf 102815008792731) (lf 7084387479601361141788) (lf 102815008792731) (lf 102815008792731)) (node (lf 101716973625493) (lf 806232303356608520) (lf 101716973625493) (lf 101716973625493)) (node (lf 8523620439) (lf 8781496932788888633356) (lf 8523620439) (lf 8523620439)) (lf 8658083951)) (node (node (lf 88521357615255) (lf 8855220874082240544808) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738221977629) (lf 806241101060374560) (lf 35738221977629) (lf 35738221977629)) (node (lf 7584129065) (lf 8707583863400931000346) (lf 7584129065) (lf 7584129065)) (lf 3514795))) (node (node (node (lf 92919001325703) (lf 3162463) (lf 92919001325703) (lf 92919001325703)) (node (lf 3288670217) (lf 8855464070661142249516) (lf 3288670217) (lf 3288670217)) (node (lf 14295834757) (lf 5682227753418909384712) (lf 14295834757) (lf 14295834757)) (node (lf 8657969233) (lf 9445804912619148918820) (lf 8657969233) (lf 8657969233))) (node (node (lf 117110136348821) (lf 8264979098121896673304) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452263) (lf 9150620998433449492552) (lf 16040452263) (lf 16040452263)) (node (lf 1761367) (lf 130851011411976) (lf 1761367) (lf 1761367)) (lf 8658034745)) (node (node (lf 15944730714125) (lf 9298185919634883772444) (lf 15944730714125) (lf 15944730714125)) (node (lf 1466519) (lf 1153019920025387016) (lf 1466519) (lf 1466519)) (node (lf 70925010313249) (lf 6493947549655459119124) (lf 70925010313249) (lf 70925010313249)) (lf 70927023808609)) (node (node (lf 88521357631641) (lf 8486367057400671240232) (lf 88521357631641) (lf 88521357631641)) (node (lf 139100906021045) (lf 1153019921635999776) (lf 139100906021045) (lf 139100906021045)) (node (lf 8255299691) (lf 8781587012478017601562) (lf 8255299691) (lf 8255299691)) (lf 3277077))) (node (node (node (lf 94568470126724) (lf 3211631) (lf 94568470126724) (lf 94568470126724)) (node (lf 1342130966965370924) (lf 9298167915131978907694) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 598025) (lf 7674512142180183867400) (lf 598025) (lf 598025)) (node (lf 1085498367919390896) (lf 130854501072956) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14429642899) (lf 9298185917435860516888) (lf 14429642899) (lf 14429642899)) (node (lf 97318524526761) (lf 9298185957018279116896) (lf 97318524526761) (lf 97318524526761)) (node (lf 16846119067) (lf 9445399575458545303564) (lf 16846119067) (lf 16846119067)) (lf 17114816731)) (node (node (lf 85837127663781805736280076) (lf 8486276979910565527582) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12416622745) (lf 990890333708189708) (lf 12416622745) (lf 12416622745)) (node (lf 15504007331) (lf 9445453623052120358932) (lf 15504007331) (lf 15504007331)) (lf 116061638501487749844697152)) (node (node (lf 319523) (lf 8855446054063609479208) (lf 319523) (lf 319523)) (node (lf 9298023808194401632412) (lf 936845484885434416) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 132507057873069) (lf 8117306070738196004896) (lf 132507057873069) (lf 132507057873069)) (lf 3309861))))) (node (node (node (node (node (lf 155653) (lf 3260715) (lf 155653) (lf 155653)) (node (lf 1017911383462019235) (lf 8855464068462118993960) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8523358271) (lf 12013928496) (lf 8523358271) (lf 8523358271)) (node (lf 139104396091565) (lf 96767761055776) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1425566) (lf 3342703) (lf 1425566) (lf 1425566)) (node (lf 4094042157) (lf 8855274923874838855732) (lf 4094042157) (lf 4094042157)) (node (lf 876621) (lf 9445399573259522048008) (lf 876621) (lf 876621)) (node (lf 111830139851395718072385586) (lf 130855843250256) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1253401) (lf 9298239960631389061144) (lf 1253401) (lf 1253401)) (node (lf 132504104607919) (lf 9298240000213807661152) (lf 132504104607919) (lf 132504104607919)) (node (lf 68725987057749) (lf 8117261023746805940236) (lf 68725987057749) (lf 68725987057749)) (lf 70926889492573)) (node (node (lf 86322065875085) (lf 9297996769550045495326) (lf 86322065875085) (lf 86322065875085)) (node (lf 12416524441) (lf 1112519959240359948) (lf 12416524441) (lf 12416524441)) (node (lf 7315693605) (lf 8707601874500905631764) (lf 7315693605) (lf 7315693605)) (lf 141304358969585))) (node (node (node (lf 2483101701) (lf 3350935) (lf 2483101701) (lf 2483101701)) (node (lf 125905424130181) (lf 6862999537914772619308) (lf 125905424130181) (lf 125905424130181)) (node (lf 35738221944865) (lf 13959618640) (lf 35738221944865) (lf 35738221944865)) (node (lf 140203907735783) (lf 140748226822176) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1543675923) (lf 3211649) (lf 1543675923) (lf 1543675923)) (node (lf 59927477723173) (lf 9298185936127558189114) (lf 59927477723173) (lf 59927477723173)) (node (lf 12396716473473078755400) (lf 8117288043145546956808) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 9224480056518695862450)) (node (node (lf 828746454143238280) (lf 6641602571436743295004) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1532083) (lf 9372081023002843512934) (lf 1532083) (lf 1532083)) (node (lf 139103322218709) (lf 8781388846397831544844) (lf 139103322218709) (lf 139103322218709)) (lf 141304224522429)) (node (node (lf 6936696433977169445004) (lf 7895981175048344272936) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35738222026805) (lf 846775146571595802) (lf 35738222026805) (lf 35738222026805)) (node (lf 8121016421) (lf 130851816718356) (lf 8121016421) (lf 8121016421)) (lf 9482770506747171569856))) (node (node (node (lf 319495) (lf 3178833) (lf 319495) (lf 319495)) (node (lf 15503532199) (lf 8855392013067104190508) (lf 15503532199) (lf 15503532199)) (node (lf 106115288670369) (lf 16577839214) (lf 106115288670369) (lf 106115288670369)) (node (lf 7584211025) (lf 8707800041680603316260) (lf 7584211025) (lf 7584211025))) (node (node (lf 83418980732527781374738436) (lf 9371702677753190219800) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1062952877965025420) (lf 9372026958916594040896) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1531274456545771540) (lf 8781442887394336833544) (lf 1531274456545771540) (lf 1531274456545771540)) (lf 16443416757)) (node (node (lf 120409073901723) (lf 9371810766343270563868) (lf 120409073901723) (lf 120409073901723)) (node (lf 9002857885867424759956) (lf 846775145363636232) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1576329145255411798) (lf 9445669791436188024844) (lf 1576329145255411798) (lf 1576329145255411798)) (lf 1153061709118619886)) (node (node (lf 10671579287) (lf 7084360464600666636328) (lf 10671579287) (lf 10671579287)) (node (lf 33538661785629) (lf 936847139521822752) (lf 33538661785629) (lf 33538661785629)) (node (lf 8121098281) (lf 8781388854094412939290) (lf 8121098281) (lf 8121098281)) (lf 3178765))) (node (node (node (lf 900803497552822404) (lf 3514795) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 97318121808009) (lf 9371981911925203976236) (lf 97318121808009) (lf 97318121808009)) (node (lf 125358554284164) (lf 7674476113383164837896) (lf 125358554284164) (lf 125358554284164)) (node (lf 132507192107217) (lf 8707800048277673082928) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7822230220957683957892) (lf 8855301930079440338968) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737416622121) (lf 8855401042256591503444) (lf 35737416622121) (lf 35737416622121)) (node (lf 16510541974) (lf 9445795890026731372552) (lf 16510541974) (lf 16510541974)) (lf 1153058410315284664)) (node (node (lf 51131384569883) (lf 9298239962830412316700) (lf 51131384569883) (lf 51131384569883)) (node (lf 2023591) (lf 806232303625043980) (lf 2023591) (lf 2023591)) (node (lf 141302345375905) (lf 8707556838504631844884) (lf 141302345375905) (lf 141302345375905)) (lf 70926889590897)) (node (node (lf 123708011454623) (lf 8412616109902717845544) (lf 123708011454623) (lf 123708011454623)) (node (lf 139101174472885) (lf 936838887815667748) (lf 139101174472885) (lf 139101174472885)) (node (lf 16040943843) (lf 140747824168986) (lf 16040943843) (lf 16040943843)) (lf 3162395)))) (node (node (node (node (lf 286739) (lf 3178801) (lf 286739) (lf 286739)) (node (lf 88255274378863047984037892) (lf 8855473075661373751336) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228243487) (lf 1062947930162167856) (lf 4228243487) (lf 4228243487)) (node (lf 1135039063399415980) (lf 103364830920736) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 5435924489) (lf 3539315) (lf 5435924489) (lf 5435924489)) (node (lf 3020201997) (lf 9298023803242437673012) (lf 3020201997) (lf 3020201997)) (node (lf 1917146) (lf 6936669400828223897608) (lf 1917146) (lf 1917146)) (node (lf 2007251) (lf 9445723872015111913552) (lf 2007251) (lf 2007251))) (node (node (lf 10330428896601853558792) (lf 8855148809891132719132) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 132504104607913) (lf 9372081019704308629600) (lf 132504104607913) (lf 132504104607913)) (node (lf 105181121531399715726983244) (lf 6493974566855176880140) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 114852675792889672658419772)) (node (node (lf 121506572230797) (lf 8855446048566051340318) (lf 121506572230797) (lf 121506572230797)) (node (lf 1531963) (lf 806232304161914900) (lf 1531963) (lf 1531963)) (node (lf 16443613413) (lf 8117360107336654782484) (lf 16443613413) (lf 16443613413)) (lf 141304224751857))) (node (node (node (lf 9463472261) (lf 3547567) (lf 9463472261) (lf 9463472261)) (node (lf 6641602578041397330052) (lf 7084387488397454164012) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 96718788228421268288241696) (lf 1062963873282097232) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 140203773485231) (lf 8781713116566119088160) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10403094675) (lf 8486204919017992585240) (lf 10403094675) (lf 10403094675)) (node (lf 97318390243469) (lf 9298276008120105762874) (lf 97318390243469) (lf 97318390243469)) (node (lf 16107962577) (lf 6493992579054663139336) (lf 16107962577) (lf 16107962577)) (lf 8389566565)) (node (node (lf 32437673631771) (lf 9297933718055750565916) (lf 32437673631771) (lf 32437673631771)) (node (lf 31339638464533) (lf 9372081032898448162936) (lf 31339638464533) (lf 31339638464533)) (node (lf 1135030266232520916) (lf 96766418878476) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 9445872513900345131228)) (node (node (lf 8117414155484147122316) (lf 8855211866882985787432) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 33539064504365) (lf 990890334647713818) (lf 33539064504365) (lf 33539064504365)) (node (lf 7584145481) (lf 9445723839029763080212) (lf 7584145481) (lf 7584145481)) (lf 3162371))) (node (node (node (lf 1237127) (lf 3293521) (lf 1237127) (lf 1237127)) (node (lf 15503581351) (lf 8412724198492798189612) (lf 15503581351) (lf 15503581351)) (node (lf 7121298999747529801888) (lf 1071977669606621276) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 62129856716849) (lf 129753378816036) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117108525670547) (lf 8855211858086892765208) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449485359) (lf 8486466154184659615816) (lf 7449485359) (lf 7449485359)) (node (lf 121510330785941) (lf 8781496930589865377800) (lf 121510330785941) (lf 121510330785941)) (lf 974951)) (node (node (lf 981886983818403986) (lf 9371909845535072895004) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1515699) (lf 12013600776) (lf 1515699) (lf 1515699)) (node (lf 8657838173) (lf 140746884644876) (lf 8657838173) (lf 8657838173)) (lf 1148555360443678910)) (node (node (lf 2214846489) (lf 7084387486198430908456) (lf 2214846489) (lf 2214846489)) (node (lf 95507501207548606221221916) (lf 16577200160) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 13282160192310947151912) (lf 8117360110635189665818) (lf 13282160192310947151912) (lf 13282160192310947151912)) (lf 3293453))) (node (node (node (lf 1155085) (lf 3178861) (lf 1155085) (lf 1155085)) (node (lf 828759099802173604) (lf 9298276000423524368428) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 179227241136200) (lf 8781280757807751200776) (lf 179227241136200) (lf 179227241136200)) (node (lf 132507191877809) (lf 130853695766576) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2080579607) (lf 8486403077401597247512) (lf 2080579607) (lf 2080579607)) (node (lf 3288703017) (lf 9372026969911710318676) (lf 3288703017) (lf 3288703017)) (node (lf 745499) (lf 6051198665889813790732) (lf 745499) (lf 745499)) (lf 8389615675)) (node (node (lf 33537319477261) (lf 9372080982320913285148) (lf 33537319477261) (lf 33537319477261)) (node (lf 3825639449) (lf 1112485874379390988) (lf 3825639449) (lf 3825639449)) (node (lf 1153045214430625952) (lf 6493974571253223391252) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 70926889525313)) (node (node (lf 123708011454617) (lf 8412679160297501147176) (lf 123708011454617) (lf 123708011454617)) (node (lf 103915996946589) (lf 16577232932) (lf 103915996946589) (lf 103915996946589)) (node (lf 110016824881924623630630956) (lf 8781713113267584204826) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3293467)))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 1335429) (lf 1335429)) (node (lf 125905424130211) (lf 9150666016837537234984) (lf 125905424130211) (lf 125905424130211)) (node (lf 17114341567) (lf 12617932860) (lf 17114341567) (lf 17114341567)) (node (lf 69826572574823) (lf 114359947362336) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 3288604681) (lf 3449251) (lf 3288604681) (lf 3288604681)) (node (lf 7315234829) (lf 8855473082258443518004) (lf 7315234829) (lf 7315234829)) (node (lf 7315628109) (lf 8707556831907562078216) (lf 7315628109) (lf 7315628109)) (node (lf 2023635) (lf 130856648556636) (lf 2023635) (lf 2023635))) (node (node (lf 88520954929289) (lf 6862945485923151052828) (lf 88520954929289) (lf 88520954929289)) (node (lf 1080969475564880044) (lf 9298240002412830916708) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 105181121517887267174711324) (lf 8117288045344570212364) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 139105067180253)) (node (node (lf 121506840682645) (lf 9298239963929923944478) (lf 121506840682645) (lf 121506840682645)) (node (lf 105016045559963) (lf 936847138716516372) (lf 105016045559963) (lf 105016045559963)) (node (lf 1892455) (lf 8781496937186935144468) (lf 1892455) (lf 1892455)) (lf 141304224686273))) (node (node (node (lf 10000375941) (lf 3293511) (lf 10000375941) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 8855301941074556616748) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197744817) (lf 1153035865829670992) (lf 141300197744817) (lf 141300197744817)) (node (lf 1144046262788341934) (lf 8117360116132747804708) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 14161240211) (lf 6420223625954293252120) (lf 14161240211) (lf 14161240211)) (node (lf 130304007577741) (lf 8855446067257749012544) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916691) (lf 8117306057544056471560) (lf 14295916691) (lf 14295916691)) (lf 16712114405)) (node (node (lf 10404369013426501156891) (lf 8264952078723155656732) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 93091568007182266614972436) (lf 1112470480947937288) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1135030266232471708) (lf 103363488743436) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 9335178535360133824700)) (node (node (lf 34636831121435) (lf 8264925063722461151272) (lf 34636831121435) (lf 34636831121435)) (node (lf 68723570860077) (lf 1153057304628690970) (lf 68723570860077) (lf 68723570860077)) (node (lf 6912811049) (lf 7674566195271317061658) (lf 6912811049) (lf 6912811049)) (lf 3293443))) (node (node (node (lf 22541666164743) (lf 3277149) (lf 22541666164743) (lf 22541666164743)) (node (lf 3288670245) (lf 9298167914032467279916) (lf 3288670245) (lf 3288670245)) (node (lf 9445602264933327044768) (lf 1153051258992459884) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 70926084186193) (lf 8781641061171104284708) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 117108525703317) (lf 7084360455804573614104) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702695) (lf 8855464086054305038408) (lf 11879702695) (lf 11879702695)) (node (lf 134705007206549) (lf 8781587002582412951560) (lf 134705007206549) (lf 134705007206549)) (lf 2023655)) (node (node (lf 18143888236557) (lf 9371954881531346681884) (lf 18143888236557) (lf 18143888236557)) (node (lf 2023609) (lf 1112518859460280328) (lf 2023609) (lf 2023609)) (node (lf 8657838113) (lf 9445795892225754628108) (lf 8657838113) (lf 8657838113)) (lf 70927023841377)) (node (node (lf 4362346521) (lf 9297996775047603634216) (lf 4362346521) (lf 4362346521)) (node (lf 106115557187757) (lf 1062947929088426016) (lf 106115557187757) (lf 106115557187757)) (node (lf 7449976939) (lf 114359544709146) (lf 7449976939) (lf 7449976939)) (lf 3178773))) (node (node (node (lf 10470137988) (lf 3309933) (lf 10470137988) (lf 10470137988)) (node (lf 828759099802157192) (lf 8486403089496225153070) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1646665) (lf 6051198663690790535176) (lf 1646665) (lf 1646665)) (node (lf 141303419117745) (lf 114361826410556) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10268893319) (lf 8486529178191163850776) (lf 10268893319) (lf 10268893319)) (node (lf 7583703081) (lf 9298239994716249522262) (lf 7583703081) (lf 7583703081)) (node (lf 16846135515) (lf 81373255860236) (lf 16846135515) (lf 16846135515)) (lf 16980599003)) (node (node (lf 51129237020685) (lf 9297915704756752678942) (lf 51129237020685) (lf 51129237020685)) (node (lf 8120639513) (lf 1112503466565697548) (lf 8120639513) (lf 8120639513)) (node (lf 15772459235) (lf 8117288049742616723476) (lf 15772459235) (lf 15772459235)) (lf 70926620958785)) (node (node (lf 1008911880453079192) (lf 9371909852132142661672) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 7084401006900703232156) (lf 1153019921904435236) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 110016824881924623227781164) (lf 6936714450018637217824) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3195173)))) (node (node (node (node (lf 89070240841860) (lf 3195197) (lf 89070240841860) (lf 89070240841860)) (node (lf 99517413531813) (lf 9372062974519473537064) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819226783) (lf 1062952878165819452) (lf 12819226783) (lf 12819226783)) (node (lf 13503521126143666995246) (lf 9445669802431304302624) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1225005489071423496) (lf 3416479) (lf 1225005489071423496) (lf 1225005489071423496)) (node (lf 33538393350157) (lf 8855301948771138011194) (lf 33538393350157) (lf 33538393350157)) (node (lf 6510223437) (lf 6493974564656153624584) (lf 6510223437) (lf 6510223437)) (node (lf 2056371) (lf 140753461313646) (lf 2056371) (lf 2056371))) (node (node (lf 101715631349897) (lf 8855193845887406506012) (lf 101715631349897) (lf 101715631349897)) (node (lf 434227) (lf 9372081021903331885156) (lf 434227) (lf 434227)) (node (lf 123709890977949) (lf 6936714439023520940044) (lf 123709890977949) (lf 123709890977949)) (lf 141304224719069)) (node (node (lf 103914386137229) (lf 6862963506918730334248) (lf 103914386137229) (lf 103914386137229)) (node (lf 9224227824150620029082) (lf 806232304564568090) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1108016365720846502) (lf 8781587009179482718228) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 141303956119745))) (node (node (node (lf 1220741) (lf 3244363) (lf 1220741) (lf 1220741)) (node (lf 6912598055) (lf 8265042159511796252716) (lf 6912598055) (lf 6912598055)) (node (lf 141300197728441) (lf 16577822828) (lf 141300197728441) (lf 141300197728441)) (node (lf 70926084202605) (lf 8707709969688055742500) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 46731190542357) (lf 8486258962213521129496) (lf 46731190542357) (lf 46731190542357)) (node (lf 130304812884109) (lf 9298185939426093072448) (lf 130304812884109) (lf 130304812884109)) (node (lf 981902380739747986) (lf 7674638242969750470664) (lf 981902380739747986) (lf 981902380739747986)) (lf 16980549845)) (node (node (lf 120407194837147) (lf 8855274910680699322396) (lf 120407194837147) (lf 120407194837147)) (node (lf 134702591025317) (lf 1112477078017802248) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510272543) (lf 114358605185036) (lf 6510272543) (lf 6510272543)) (lf 8658083903)) (node (node (lf 10805829787) (lf 9150368779262130241576) (lf 10805829787) (lf 10805829787)) (node (lf 68723839311925) (lf 1112485875721568288) (lf 68723839311925) (lf 68723839311925)) (node (lf 8121000009) (lf 6936714446720102334490) (lf 8121000009) (lf 8121000009)) (lf 3383707))) (node (node (node (lf 92919001325701) (lf 3211615) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318121824421) (lf 9150611975841031946284) (lf 97318121824421) (lf 97318121824421)) (node (lf 15369576581) (lf 5903588682303826657288) (lf 15369576581) (lf 15369576581)) (node (lf 8657969201) (lf 103365904662576) (lf 8657969201) (lf 8657969201))) (node (node (lf 6641530511650192507012) (lf 8486340027006813945880) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040583343) (lf 9371981927318366765128) (lf 16040583343) (lf 16040583343)) (node (lf 712727) (lf 140746616209416) (lf 712727) (lf 712727)) (lf 13872528070710259515448)) (node (node (lf 33537051025429) (lf 8855473069064303984668) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564839) (lf 1153057303420731400) (lf 1564839) (lf 1564839)) (node (lf 70925010214945) (lf 6936669407425293664276) (lf 70925010214945) (lf 70925010214945)) (lf 70927023808577)) (node (node (lf 106113677910173) (lf 8855301938875533361192) (lf 106113677910173) (lf 106113677910173)) (node (lf 103916399599773) (lf 1153057305031344160) (lf 103916399599773) (lf 103916399599773)) (node (lf 909419) (lf 9445669799132769419290) (lf 909419) (lf 909419)) (lf 3293461))) (node (node (node (lf 11745353863) (lf 3244399) (lf 11745353863) (lf 11745353863)) (node (lf 1342130966965354530) (lf 9371954891426951331886) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 5436416009) (lf 81372987424776) (lf 5436416009) (lf 5436416009)) (node (lf 9445818464107209818288) (lf 140750105870396) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10671546503) (lf 8855473066865280729112) (lf 10671546503) (lf 10671546503)) (node (lf 106114751783085) (lf 8855473106447699329120) (lf 106114751783085) (lf 106114751783085)) (node (lf 1126020867820241050) (lf 6493947545257412608012) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 17114816699)) (node (node (lf 88521223397525) (lf 8855211861385427648542) (lf 88521223397525) (lf 88521223397525)) (node (lf 16711622837) (lf 1112510063635562508) (lf 16711622837) (lf 16711622837)) (node (lf 15772442787) (lf 6936714443421567451156) (lf 15772442787) (lf 15772442787)) (lf 141304359002361)) (node (node (lf 811043) (lf 9150593959243499175976) (lf 811043) (lf 811043)) (node (lf 9298010295745849426076) (lf 936847140595564592) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 139104127639781) (lf 8707601881097975398432) (lf 139104127639781) (lf 139104127639781)) (lf 3326245))))) (node (node (node (node (node (lf 286725) (lf 3309867) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 9150611973642008690728) (lf 1351717) (lf 1351717)) (node (lf 4228341807) (lf 16577331248) (lf 4228341807) (lf 4228341807)) (node (lf 139104127590573) (lf 8117360113933724549152) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11678236806) (lf 3482023) (lf 11678236806) (lf 11678236806)) (node (lf 3288702989) (lf 9297996781644673400884) (lf 3288702989) (lf 3288702989)) (node (lf 876635) (lf 5903651732698609958920) (lf 876635) (lf 876635)) (node (lf 2023669) (lf 140751448047696) (lf 2023669) (lf 2023669))) (node (node (lf 13745439023113) (lf 9372026936926361485336) (lf 13745439023113) (lf 13745439023113)) (node (lf 106114751766697) (lf 9372026976508780085344) (lf 106114751766697) (lf 106114751766697)) (node (lf 53332555767837) (lf 8707556834106585333772) (lf 53332555767837) (lf 53332555767837)) (lf 70926889492541)) (node (node (lf 103914386186389) (lf 8855301933377975222302) (lf 103914386186389) (lf 103914386186389)) (node (lf 16711622825) (lf 1153019920293822476) (lf 16711622825) (lf 16711622825)) (node (lf 15906676963) (lf 9445471637450629873684) (lf 15906676963) (lf 15906676963)) (lf 141304358969569))) (node (node (node (lf 1409392645) (lf 3375425) (lf 1409392645) (lf 1409392645)) (node (lf 99517413499013) (lf 7084360466799689891884) (lf 99517413499013) (lf 99517413499013)) (node (lf 70922862567473) (lf 16577593424) (lf 70922862567473) (lf 70922862567473)) (node (lf 132507192058031) (lf 8707854082677108604960) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1812111379) (lf 3277185) (lf 1812111379) (lf 1812111379)) (node (lf 59926403915789) (lf 9298194943326812946490) (lf 59926403915789) (lf 59926403915789)) (node (lf 132506252353737) (lf 8707583853505326350344) (lf 132506252353737) (lf 132506252353737)) (lf 8121131109)) (node (node (lf 828750302635278472) (lf 6862963500321660567580) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1466531) (lf 9298276037806919712880) (lf 1466531) (lf 1466531)) (node (lf 123709890928797) (lf 9445471633052583362572) (lf 123709890928797) (lf 123709890928797)) (lf 139104664527069)) (node (node (lf 8117288054694580748428) (lf 8264916056523206393896) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35738222026797) (lf 936847139119169562) (lf 35738222026797) (lf 35738222026797)) (node (lf 6913040457) (lf 140747421515796) (lf 6913040457) (lf 6913040457)) (lf 9482770506746634698944))) (node (node (node (lf 1122439) (lf 3211601) (lf 1122439) (lf 1122439)) (node (lf 11745419427) (lf 8265105209906579554348) (lf 11745419427) (lf 11745419427)) (node (lf 141300197695665) (lf 17181335680) (lf 141300197695665) (lf 141300197695665)) (node (lf 7584210993) (lf 8781587017975575740452) (lf 7584210993) (lf 7584210993))) (node (node (lf 83418980840616371454885892) (lf 7895981166252251250712) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1062952877763625100) (lf 9298276011418640646208) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12544308438262509879316) (lf 103363220307976) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 9298276040562678857908)) (node (node (lf 837756402579759250) (lf 8412670146501176623132) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9002839869819446395028) (lf 1112492471180820488) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1576329145255411742) (lf 120955675049996) (lf 1576329145255411742) (lf 1576329145255411742)) (lf 9445881521099734106302)) (node (node (lf 12819095707) (lf 8412526037910170271784) (lf 12819095707) (lf 12819095707)) (node (lf 68723570810925) (lf 936836691409895456) (lf 68723570810925) (lf 68723570810925)) (node (lf 7583899689) (lf 9445471640749164757018) (lf 7583899689) (lf 7583899689)) (lf 3195149))) (node (node (node (lf 900812293645844612) (lf 3178857) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 101716168319113) (lf 9150666019036560490540) (lf 101716168319113) (lf 101716168319113)) (node (lf 15302557828) (lf 76974940848136) (lf 15302557828) (lf 15302557828)) (node (lf 132507192107185) (lf 8781587024572645507120) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7822230220957885309060) (lf 9150449835259330035736) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3288719401) (lf 8412724220483030745172) (lf 3288719401) (lf 3288719401)) (node (lf 1794139) (lf 9445804897225986129928) (lf 1794139) (lf 1794139)) (lf 136905708437688)) (node (node (lf 18143888187405) (lf 9372026939125384740892) (lf 18143888187405) (lf 18143888187405)) (node (lf 2023575) (lf 1112477078286237708) (lf 2023575) (lf 2023575)) (node (lf 140752589652176) (lf 8781343814799604269076) (lf 140752589652176) (lf 140752589652176)) (lf 70926889590881)) (node (node (lf 106113677893785) (lf 8486403086197690269736) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557073053) (lf 936847139790258212) (lf 106115557073053) (lf 106115557073053)) (node (lf 16846282987) (lf 8707854079378573721626) (lf 16846282987) (lf 16846282987)) (lf 3195163)))) (node (node (node (node (lf 1161947396767268868) (lf 3391797) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 88255274414894044026257412) (lf 9150620980841263448104) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575611) (lf 1112518862144634928) (lf 12953575611) (lf 12953575611)) (node (lf 1135037413930598572) (lf 8117414157129253093408) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 3288604685) (lf 3252619) (lf 3288604685) (lf 3288604685)) (node (lf 7315234853) (lf 8855337974269622157364) (lf 7315234853) (lf 7315234853)) (node (lf 6241787981) (lf 7674539163777948139528) (lf 6241787981) (lf 6241787981)) (node (lf 2007219) (lf 8781713142954398154832) (lf 2007219) (lf 2007219))) (node (node (lf 10330428900450345598984) (lf 9371657643955939688476) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 864788446912544936) (lf 8855473108646722584676) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 105180088500219139439820828) (lf 6936696424625011425292) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 141304224768237)) (node (node (lf 121508719730843) (lf 9298167906335885885470) (lf 121508719730843) (lf 121508719730843)) (node (lf 4094124059) (lf 806241100255068180) (lf 4094124059) (lf 4094124059)) (node (lf 15906676901) (lf 8781442893991406600212) (lf 15906676901) (lf 15906676901)) (lf 141304224751841))) (node (node (node (lf 10000343173) (lf 3162439) (lf 10000343173) (lf 10000343173)) (node (lf 8412526040113757855906) (lf 8855274919476792344620) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 96718788228421268019740704) (lf 1112518864292118608) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1144046262788374758) (lf 9445804910420125663264) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 14161191059) (lf 8855139800492854706200) (lf 14161191059) (lf 14161191059)) (node (lf 130304007577765) (lf 8486403099391829803072) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839167571) (lf 6936714436824497684488) (lf 5839167571) (lf 5839167571)) (lf 8389566517)) (node (node (lf 32437539397651) (lf 9371720694350722990108) (lf 32437539397651) (lf 32437539397651)) (node (lf 33538661720085) (lf 806221308240166920) (lf 33538661720085) (lf 33538661720085)) (node (lf 1008927827197329564) (lf 8117360102938608271372) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 9445872513900345131196)) (node (node (lf 8117414157133615890572) (lf 9150359772062875484200) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 33539064504349) (lf 1062947928685772826) (lf 33539064504349) (lf 33539064504349)) (node (lf 7584145449) (lf 8781713109969049321492) (lf 7584145449) (lf 7584145449)) (lf 3195139))) (node (node (node (lf 1368199) (lf 3391829) (lf 1368199) (lf 1368199)) (node (lf 15503515783) (lf 8486511174787770613804) (lf 15503515783) (lf 15503515783)) (node (lf 9445602264933595545776) (lf 1153042462899437660) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8657969261) (lf 130852890460196) (lf 8657969261) (lf 8657969261))) (node (node (lf 117110136283283) (lf 9150359763266782461976) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468967) (lf 8855401035659521736776) (lf 7449468967) (lf 7449468967)) (node (lf 14295916693) (lf 114358336749576) (lf 14295916693) (lf 14295916693)) (lf 974935)) (node (node (lf 981886983952621714) (lf 8412724189696705167388) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1564857) (lf 16577003528) (lf 1564857) (lf 1564857)) (node (lf 6510321697) (lf 8707854071681992327180) (lf 6510321697) (lf 6510321697)) (lf 2105473)) (node (node (lf 35736342749209) (lf 7379535391378320605224) (lf 35736342749209) (lf 35736342749209)) (node (lf 95509714830349899919622172) (lf 990879885126164512) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 13282196226605658472488) (lf 103364428267546) (lf 13282196226605658472488) (lf 13282196226605658472488)) (lf 3326221))) (node (node (node (lf 3020136461) (lf 3195245) (lf 3020136461) (lf 3020136461)) (node (lf 792726454291169416) (lf 9372062976718496792620) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 179226167279622) (lf 9445363544462503018504) (lf 179226167279622) (lf 179226167279622)) (node (lf 141303419347153) (lf 140749300564016) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 5838675991) (lf 8855337958876459368472) (lf 5838675991) (lf 5838675991)) (node (lf 4362477613) (lf 8855446079352376918102) (lf 4362477613) (lf 4362477613)) (node (lf 6107586587) (lf 6493920523659648335884) (lf 6107586587) (lf 6107586587)) (lf 8523833403)) (node (node (lf 51129505521677) (lf 6862945487022662680606) (lf 51129505521677) (lf 51129505521677)) (node (lf 8120639541) (lf 846775145632071692) (lf 8120639541) (lf 8120639541)) (node (lf 140752589553824) (lf 6936696429023057936404) (lf 140752589553824) (lf 140752589553824)) (lf 70926889394241)) (node (node (lf 864779649745649816) (lf 8486466136592473571368) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 139100905971885) (lf 990890335318802468) (lf 139100905971885) (lf 139100905971885)) (node (lf 110016382146554406048989228) (lf 9445795899922336022554) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3326235)))) (node (node (node (node (lf 1204359) (lf 3522871) (lf 1204359) (lf 1204359)) (node (lf 99517413499043) (lf 9298239969427482083368) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819325103) (lf 16577429564) (lf 12819325103) (lf 12819325103)) (node (lf 62129856897071) (lf 8117504229121800667168) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5436088329) (lf 3506553) (lf 5436088329) (lf 5436088329)) (node (lf 33538393350181) (lf 9298239976024551850036) (lf 33538393350181) (lf 33538393350181)) (node (lf 6241755149) (lf 8781343808202534502408) (lf 6241755149) (lf 6241755149)) (node (lf 2023603) (lf 140752253354076) (lf 2023603) (lf 2023603))) (node (node (lf 88520954912905) (lf 7084306414808068325404) (lf 88520954912905) (lf 88520954912905)) (node (lf 1080969475564880040) (lf 9372026978707803340900) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 105181121531399715324264476) (lf 8707583855704349605900) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 139105067180221)) (node (node (lf 103914654638221) (lf 9372026940224896368670) (lf 103914654638221) (lf 103914654638221)) (node (lf 138001394393243) (lf 1112503467102568468) (lf 138001394393243) (lf 138001394393243)) (node (lf 909415) (lf 114359142055956) (lf 909415) (lf 909415)) (lf 141304224555201))) (node (node (node (lf 11074117765) (lf 3342663) (lf 11074117765) (lf 11074117765)) (node (lf 8412526040113757855876) (lf 9150449846254446313516) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 141300197744801) (lf 1153057308252569680) (lf 141300197744801) (lf 141300197744801)) (node (lf 1144045712696983726) (lf 8707655926492527198244) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7748434236364146507923) (lf 7084306412609045069848) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915460010125) (lf 9150593972437638709312) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698602707) (lf 8707601867903835865096) (lf 14698602707) (lf 14698602707)) (lf 16712114389)) (node (node (lf 10404369013426366930962) (lf 8855247889082935050268) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 103916265447589) (lf 806229004821676040) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510305367) (lf 8117414146134136815628) (lf 6510305367) (lf 6510305367)) (lf 9445872510601273245884)) (node (node (lf 2214846491) (lf 8412499016312405999656) (lf 2214846491) (lf 2214846491)) (node (lf 68723570860061) (lf 806234503990509600) (lf 68723570860061) (lf 68723570860061)) (node (lf 8121098341) (lf 87971265249306) (lf 8121098341) (lf 8121098341)) (lf 3318163))) (node (node (node (lf 2751668233) (lf 3293533) (lf 2751668233) (lf 2751668233)) (node (lf 3825541157) (lf 9371954890327439704108) (lf 3825541157) (lf 3825541157)) (node (lf 9445602263833815416992) (lf 1153057310265835630) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 70926084186161) (lf 8781713118765142343716) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 117108257235077) (lf 9297969744653746339864) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819243183) (lf 9150611991234194735176) (lf 12819243183) (lf 12819243183)) (node (lf 16443416725) (lf 120955406614536) (lf 16443416725) (lf 16443416725)) (lf 2023639)) (node (node (lf 33537319477275) (lf 8855464061865049227292) (lf 33537319477275) (lf 33537319477275)) (node (lf 1564851) (lf 1071955126732570632) (lf 1564851) (lf 1564851)) (node (lf 70925010313297) (lf 9445804899425009385484) (lf 70925010313297) (lf 70925010313297)) (lf 70927023841345)) (node (node (lf 6509830169) (lf 8265006128515753967656) (lf 6509830169) (lf 6509830169)) (node (lf 106115557187741) (lf 1112518861070893088) (lf 106115557187741) (lf 106115557187741)) (node (lf 893035) (lf 8117504225823265783834) (lf 893035) (lf 893035)) (lf 3195157))) (node (node (node (lf 11543879812) (lf 3342701) (lf 11543879812) (lf 11543879812)) (node (lf 1342104577880981538) (lf 8855446057362144362542) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 663625) (lf 6493920521460625080328) (lf 663625) (lf 663625)) (node (lf 1153054011731837136) (lf 120958896275516) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 14429659287) (lf 8855464059666025971736) (lf 14429659287) (lf 14429659287)) (node (lf 7583834161) (lf 8855464099248444571744) (lf 7583834161) (lf 7583834161)) (node (lf 14832853147) (lf 8117234002149041668108) (lf 14832853147) (lf 14832853147)) (lf 16980598971)) (node (node (lf 51131384569877) (lf 7895981169550786134046) (lf 51131384569877) (lf 51131384569877)) (node (lf 12953526453) (lf 12013633548) (lf 12953526453) (lf 12953526453)) (node (lf 15369789603) (lf 8707583860102396117012) (lf 15369789603) (lf 15369789603)) (lf 70926084087873)) (node (node (lf 1008911880453062808) (lf 8412724196293774934056) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 9298023808194401697964) (lf 1153057305299779620) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 132507057873125) (lf 7674584212968361459744) (lf 132507057873125) (lf 132507057873125)) (lf 3227941)))) (node (node (node (node (lf 1089541) (lf 3244349) (lf 1089541) (lf 1089541)) (node (lf 95119098552453) (lf 9372080988917983051816) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114325167) (lf 1071960077420576828) (lf 17114325167) (lf 17114325167)) (node (lf 13503584177088541573166) (lf 120957017227296) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 1225023081257467912) (lf 3539325) (lf 1225023081257467912) (lf 1225023081257467912)) (node (lf 59927477755949) (lf 9298023806540972556346) (lf 59927477755949) (lf 59927477755949)) (node (lf 6510223433) (lf 6936696422425988169736) (lf 6510223433) (lf 6510223433)) (node (lf 1859795) (lf 8781713149551467921500) (lf 1859795) (lf 1859795))) (node (node (lf 6789122479188201341064) (lf 9150341751067296202780) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 483379) (lf 9150666050922397696102) (lf 483379) (lf 483379)) (node (lf 139103053766869) (lf 7674584201973245181964) (lf 139103053766869) (lf 139103053766869)) (lf 141304224719037)) (node (node (lf 121506572181645) (lf 7084324435803647606824) (lf 121506572181645) (lf 121506572181645)) (node (lf 1126003273486450842) (lf 806234503587856410) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 135255434215590) (lf 9445669795834234535956) (lf 135255434215590) (lf 135255434215590)) (lf 141303419248833))) (node (node (node (lf 1351813) (lf 3260747) (lf 1351813) (lf 1351813)) (node (lf 11342766243) (lf 8486403088396713525292) (lf 11342766243) (lf 11342766243)) (node (lf 106115557105825) (lf 15972810803) (lf 106115557105825) (lf 106115557105825)) (node (lf 62129856946257) (lf 8781496945983028166692) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 46732801155093) (lf 8855193843688383250456) (lf 46732801155093) (lf 46732801155093)) (node (lf 846773498580074636) (lf 8855473088855513284672) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1744981) (lf 96766150443016) (lf 1744981) (lf 1744981)) (lf 16980549813)) (node (node (lf 120409073885339) (lf 9297996768450533867548) (lf 120409073885339) (lf 120409073885339)) (node (lf 103915996881045) (lf 806234502379896840) (lf 103915996881045) (lf 103915996881045)) (node (lf 8523620383) (lf 8117504218126684389388) (lf 8523620383) (lf 8523620383)) (lf 115457138711704186634747966)) (node (node (lf 105014166282395) (lf 9297942731852075089960) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738221912093) (lf 846775146974248992) (lf 35738221912093) (lf 35738221912093)) (node (lf 8120999977) (lf 7674584209669826576410) (lf 8120999977) (lf 8120999977)) (lf 3178761))) (node (node (node (lf 110511187370117) (lf 3244383) (lf 110511187370117) (lf 110511187370117)) (node (lf 92919941079177) (lf 9371972904725949218860) (lf 92919941079177) (lf 92919941079177)) (node (lf 15302557896) (lf 6051162634893771505672) (lf 15302557896) (lf 15302557896)) (node (lf 7583965233) (lf 8707709976285125509168) (lf 7583965233) (lf 7583965233))) (node (node (lf 7822122132367603810436) (lf 9297996766251510611992) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1071961176731410598) (lf 9150666034429723279432) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16510542034) (lf 8707854069482969071624) (lf 16510542034) (lf 16510542034)) (lf 141303956283577)) (node (node (lf 51129237069845) (lf 9150620974244193681436) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564823) (lf 806225706555179020) (lf 1564823) (lf 1564823)) (node (lf 141302345474257) (lf 7674539170375017906196) (lf 141302345474257) (lf 141302345474257)) (lf 70927023743073)) (node (node (lf 123705863954589) (lf 9150449844055423057960) (lf 123705863954589) (lf 123705863954589)) (node (lf 139100906021037) (lf 806241101328810020) (lf 139100906021037) (lf 139100906021037)) (node (lf 16040960235) (lf 120956614574106) (lf 16040960235) (lf 16040960235)) (lf 3408153))) (node (node (node (lf 11678236806) (lf 3260783) (lf 11678236806) (lf 11678236806)) (node (lf 1342130966965370914) (lf 9372026949020989390894) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 14027399305) (lf 8117233999950018412552) (lf 14027399305) (lf 14027399305)) (node (lf 1153054011731607728) (lf 8781641074365243818044) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 14429708439) (lf 9150620972045170425880) (lf 14429708439) (lf 14429708439)) (node (lf 132503030849709) (lf 9298194964217533874272) (lf 132503030849709) (lf 132503030849709)) (node (lf 1810525) (lf 6936669403027247153164) (lf 1810525) (lf 1810525)) (lf 16846250171)) (node (node (lf 88521223397517) (lf 9371720695450234617886) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953526441) (lf 1062947927746248716) (lf 12953526441) (lf 12953526441)) (node (lf 1053968771944571042) (lf 7674584206371291693076) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 141304359002353)) (node (node (lf 11208532131) (lf 9298167911833444024360) (lf 11208532131) (lf 11208532131)) (node (lf 9298023808193998979228) (lf 936845487502917680) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 130307900350637) (lf 8781388857392947822624) (lf 130307900350637) (lf 130307900350637)) (lf 3162411))))) (node (node (node (node (node (lf 155655) (lf 3326251) (lf 155655) (lf 155655)) (node (lf 55528894308389) (lf 9298185926231953539112) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228341791) (lf 990890336124108848) (lf 4228341791) (lf 4228341791)) (node (lf 1135039063399416036) (lf 8707655924293503942688) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 2214699017) (lf 3359091) (lf 2214699017) (lf 2214699017)) (node (lf 7315267629) (lf 8265006135112823734324) (lf 7315267629) (lf 7315267629)) (node (lf 181426532859980) (lf 6051225685288554807304) (lf 181426532859980) (lf 181426532859980)) (node (lf 2056437) (lf 8707854109065387671632) (lf 2056437) (lf 2056437))) (node (node (lf 18143619751945) (lf 7895918118056491204636) (lf 18143619751945) (lf 18143619751945)) (node (lf 132503030833321) (lf 9298276029010826690656) (lf 132503030833321) (lf 132503030833321)) (node (lf 68725987057693) (lf 9445426597056309575692) (lf 68725987057693) (lf 68725987057693)) (lf 70926889361469)) (node (node (lf 121506572230805) (lf 9298023791147809767454) (lf 121506572230805) (lf 121506572230805)) (node (lf 16711622809) (lf 1153057303689166860) (lf 16711622809) (lf 16711622809)) (node (lf 130307497681061) (lf 7674638249566820237332) (lf 130307497681061) (lf 130307497681061)) (lf 141304358904001))) (node (node (node (lf 2483134469) (lf 3440961) (lf 2483134469) (lf 2483134469)) (node (lf 125906229502117) (lf 8855247897879028072492) (lf 125906229502117) (lf 125906229502117)) (node (lf 70922862567457) (lf 990906279244038224) (lf 70922862567457) (lf 70922862567457)) (node (lf 140203907735727) (lf 8781641058972081029152) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1812127763) (lf 6346382606463792283672) (lf 1812127763) (lf 1812127763)) (node (lf 59927477723149) (lf 9298239979323086733370) (lf 59927477723149) (lf 59927477723149)) (node (lf 15034097864) (lf 8781370829800298774536) (lf 15034097864) (lf 15034097864)) (lf 8121131093)) (node (node (lf 828750302635262088) (lf 7084324429206577840156) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1466515) (lf 9372063014101892137072) (lf 1466515) (lf 1466515)) (node (lf 139103322218653) (lf 6936768482219049484300) (lf 139103322218653) (lf 139103322218653)) (lf 139104664527037)) (node (node (lf 8117414157133615939732) (lf 8412490009113151242280) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35738222026781) (lf 1112503467505221658) (lf 35738222026781) (lf 35738222026781)) (node (lf 6913040425) (lf 8707854076080038838292) (lf 6913040425) (lf 6913040425)) (lf 9482770504547611443392))) (node (node (node (lf 10134560903) (lf 3244369) (lf 10134560903) (lf 10134560903)) (node (lf 15503515811) (lf 8855401020266358947884) (lf 15503515811) (lf 15503515811)) (node (lf 141300197695649) (lf 1062970470351863900) (lf 141300197695649) (lf 141300197695649)) (node (lf 70926084202577) (lf 9445669804630327558180) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 86321931657363) (lf 8264916047727113371672) (lf 86321931657363) (lf 86321931657363)) (node (lf 8707709976289488437388) (lf 9372062987713613070400) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1531287651155091476) (lf 8117414143935113560072) (lf 1531287651155091476) (lf 1531287651155091476)) (lf 991351)) (node (node (lf 981871590655615122) (lf 8855392004271011168284) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 9002857884217955877012) (lf 936847137911209992) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1843297) (lf 129751768203276) (lf 1843297) (lf 1843297)) (lf 1153061709118619838)) (node (node (lf 855771900802187414) (lf 8855247895680004816936) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 68723570810909) (lf 1112503467907874848) (lf 68723570810909) (lf 68723570810909)) (node (lf 8120770601) (lf 7674638252865355120666) (lf 8120770601) (lf 8120770601)) (lf 3244301))) (node (node (node (lf 900812294652502150) (lf 3211625) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 101716705222793) (lf 9298239971626505338924) (lf 101716705222793) (lf 101716705222793)) (node (lf 6912925769) (lf 8117197971152999383048) (lf 6912925769) (lf 6912925769)) (node (lf 141303419363537) (lf 120958090969136) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1237015) (lf 9298023787849274884120) (lf 1237015) (lf 1237015)) (node (lf 4362477615) (lf 8855446078252865290324) (lf 4362477615) (lf 4362477615)) (node (lf 761947) (lf 5682263784414951669772) (lf 761947) (lf 761947)) (lf 140754200477880)) (node (node (lf 33537319477269) (lf 9298275991627431346204) (lf 33537319477269) (lf 33537319477269)) (node (lf 9076653869361316282518) (lf 806234502648332300) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123709823778976) (lf 9445426601454356086804) (lf 123709823778976) (lf 123709823778976)) (lf 70926889590849)) (node (node (lf 123705863938201) (lf 8855337967672552390696) (lf 123705863938201) (lf 123705863938201)) (node (lf 139101174472877) (lf 936838890433151012) (lf 139101174472877) (lf 139101174472877)) (node (lf 1126030764565946594) (lf 8781641055673546145818) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3244315)))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 1106053) (lf 1106053)) (node (lf 88255274414894044227608580) (lf 9298194933431208296488) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12953575599) (lf 1071955129416925232) (lf 12953575599) (lf 12953575599)) (node (lf 1135039063399366828) (lf 8707709967489032486944) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 5436088333) (lf 3375481) (lf 5436088333) (lf 5436088333)) (node (lf 4094009357) (lf 8855446060660679245876) (lf 4094009357) (lf 4094009357)) (node (lf 7315529805) (lf 84671522357256) (lf 7315529805) (lf 7315529805)) (node (lf 2056439) (lf 9445795929609149972560) (lf 2056439) (lf 2056439))) (node (node (lf 88520954929301) (lf 6346436651858344083484) (lf 88520954929301) (lf 88520954929301)) (node (lf 8855301943827497320616) (lf 9150621013826612281444) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 105181121531399715726983196) (lf 7674566187574735667212) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 141304224768221)) (node (node (lf 88521223348365) (lf 9298185920734395400222) (lf 88521223348365) (lf 88521223348365)) (node (lf 67624059232283) (lf 1112485874916261908) (lf 67624059232283) (lf 67624059232283)) (node (lf 16443547813) (lf 103364025614356) (lf 16443547813) (lf 16443547813)) (lf 141304224751809))) (node (node (node (lf 11074084997) (lf 3211591) (lf 11074084997) (lf 11074084997)) (node (lf 8412490009117514285188) (lf 9297996777246626889772) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115691421857) (lf 1071971072536854608) (lf 106115691421857) (lf 106115691421857)) (node (lf 1080995317913796782) (lf 7674638258362913259556) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10403111059) (lf 9371648634557661675544) (lf 10403111059) (lf 10403111059)) (node (lf 103915728511117) (lf 8855337980866691924032) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430150867) (lf 7674584199774221926408) (lf 14430150867) (lf 14430150867)) (lf 7852433461)) (node (node (lf 10404224882845128286226) (lf 6862999529118679597084) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 93091568025198314593337380) (lf 1112466082901360648) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1135030266232520860) (lf 8707655913298387664908) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 9445872513900345000124)) (node (node (lf 1302559) (lf 9371720700947792756776) (lf 1302559) (lf 1302559)) (node (lf 68723570860085) (lf 1071955127940530202) (lf 68723570860085) (lf 68723570860085)) (node (lf 8121016393) (lf 9445795896623801139220) (lf 8121016393) (lf 8121016393)) (lf 3227907))) (node (node (node (lf 1122313) (lf 3178845) (lf 1122313) (lf 1122313)) (node (lf 8486285992611741450374) (lf 8855446056262632734764) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9445602264933595545760) (lf 1153057309057876060) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7584194641) (lf 140748495257636) (lf 7584194641) (lf 7584194641))) (node (node (lf 86321931657349) (lf 9371720692151699734552) (lf 86321931657349) (lf 86321931657349)) (node (lf 7449600047) (lf 8855446071655795523656) (lf 7449600047) (lf 7449600047)) (node (lf 16443482325) (lf 8117504215927661133832) (lf 16443482325) (lf 16443482325)) (lf 2040055)) (node (node (lf 1286173) (lf 8855446047466539712540) (lf 1286173) (lf 1286173)) (node (lf 1515687) (lf 990890333439754248) (lf 1515687) (lf 1515687)) (node (lf 8657838161) (lf 9445723834631716569100) (lf 8657838161) (lf 8657838161)) (lf 70927023841401)) (node (node (lf 4362346527) (lf 8412553059507934543912) (lf 4362346527) (lf 4362346527)) (node (lf 95509714830349899516968988) (lf 990890335050367008) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 13282196226605524254760) (lf 8117414153830718210074) (lf 13282196226605524254760) (lf 13282196226605524254760)) (lf 3440913))) (node (node (node (lf 9887797121271134789636) (lf 3244397) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 828755251310133384) (lf 9372080991117006307372) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 179227241021446) (lf 5682263782215928414216) (lf 179227241021446) (lf 179227241021446)) (node (lf 141303419347121) (lf 8707854091473201627184) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10268893331) (lf 8855446045267516456984) (lf 10268893331) (lf 10268893331)) (node (lf 4362477609) (lf 9298167937122211463254) (lf 4362477609) (lf 4362477609)) (node (lf 8255135771) (lf 6936642381429482881036) (lf 8255135771) (lf 8255135771)) (lf 17114833147)) (node (node (lf 51131384602653) (lf 7084306415907579953182) (lf 51131384602653) (lf 51131384602653)) (node (lf 4362543145) (lf 1112492471449255948) (lf 4362543145) (lf 4362543145)) (node (lf 1153045214430625952) (lf 7674566191972782178324) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 70926621089889)) (node (node (lf 1008894837821505688) (lf 9150548923247225389096) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 139100905971869) (lf 1062947929356861476) (lf 139100905971869) (lf 139100905971869)) (node (lf 110016824881924623630434348) (lf 9445804907121590779930) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3490077)))) (node (node (node (node (lf 1335431) (lf 3506491) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 9372026945722454507560) (lf 125905692565667) (lf 125905692565667)) (node (lf 12819325087) (lf 990895284127760444) (lf 12819325087) (lf 12819325087)) (node (lf 69826438291503) (lf 8707800039481580060704) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5436219401) (lf 3187075) (lf 5436219401) (lf 5436219401)) (node (lf 26941055082509) (lf 9372026952319524274228) (lf 26941055082509) (lf 26941055082509)) (node (lf 7315496973) (lf 9445426594857286320136) (lf 7315496973) (lf 7315496973)) (node (lf 2056419) (lf 130857722298476) (lf 2056419) (lf 2056419))) (node (node (lf 101715631349909) (lf 8412471988117571960860) (lf 101715631349909) (lf 101715631349909)) (node (lf 1080969475564863656) (lf 9298276031209849946212) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 123709890978005) (lf 8781370831999322030092) (lf 123709890978005) (lf 123709890978005)) (lf 139105067049149)) (node (node (lf 121506840682637) (lf 6420241649148895789096) (lf 121506840682637) (lf 121506840682637)) (node (lf 855787295844221082) (lf 990890334245060628) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 843815) (lf 8117504222524730900500) (lf 843815) (lf 843815)) (lf 141303956250849))) (node (node (node (lf 1155205) (lf 3162443) (lf 1155205) (lf 1155205)) (node (lf 3154452519) (lf 9298023798844391161900) (lf 3154452519) (lf 3154452519)) (node (lf 106115557171377) (lf 14765416540) (lf 106115557171377) (lf 106115557171377)) (node (lf 1974385) (lf 103365099356196) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 8264898033328603856920) (lf 1220629) (lf 1220629)) (node (lf 130304812884133) (lf 9298167925027583557696) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430134419) (lf 8781388844198808289288) (lf 14430134419) (lf 14430134419)) (lf 16712114357)) (node (node (lf 87421711769747) (lf 9297969746852769595420) (lf 87421711769747) (lf 87421711769747)) (node (lf 103916265447573) (lf 1112473779482869768) (lf 103916265447573) (lf 103916265447573)) (node (lf 8523620443) (lf 8707709956493916209164) (lf 8523620443) (lf 8523620443)) (lf 2089087)) (node (node (lf 4228112411) (lf 8486285992607378423848) (lf 4228112411) (lf 4228112411)) (node (lf 35738221977645) (lf 1112479278651703328) (lf 35738221977645) (lf 35738221977645)) (node (lf 7584129097) (lf 8117288053041151606810) (lf 7584129097) (lf 7584129097)) (lf 3326211))) (node (node (node (lf 79791760605869319544422404) (lf 3342685) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 2751766537) (lf 8486529189186280128556) (lf 2751766537) (lf 2751766537)) (node (lf 15369674953) (lf 5460866824533992112136) (lf 15369674953) (lf 15369674953)) (node (lf 62129722499121) (lf 9445795905419894161444) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 117110136316053) (lf 7084387477402337886232) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040468655) (lf 8855473093253559795784) (lf 16040468655) (lf 16040468655)) (node (lf 1098999269653364884) (lf 129751499767816) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2039929)) (node (node (lf 51129505521691) (lf 9150611967044938924060) (lf 51129505521691) (lf 51129505521691)) (node (lf 1466535) (lf 1112519958971924488) (lf 1466535) (lf 1466535)) (node (lf 53332555735073) (lf 6051225691885624573972) (lf 53332555735073) (lf 53332555735073)) (lf 70927023808625)) (node (node (lf 6510092321) (lf 8412580081105698816040) (lf 6510092321) (lf 6510092321)) (node (lf 139101174472891) (lf 1112519960582537248) (lf 139101174472891) (lf 139101174472891)) (node (lf 7449960547) (lf 8707800036183045177370) (lf 7449960547) (lf 7449960547)) (lf 3227925))) (node (node (node (lf 11544002701) (lf 3162479) (lf 11544002701) (lf 11544002701)) (node (lf 1342130966160048162) (lf 9150593962542034059310) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 5436416009) (lf 6936642379230459625480) (lf 5436416009) (lf 5436416009)) (node (lf 1153054011731837104) (lf 129754989428796) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10671546515) (lf 9150611964845915668504) (lf 10671546515) (lf 10671546515)) (node (lf 91882494649641645491191848) (lf 9150612004428334268512) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14698569883) (lf 8781316788803793485836) (lf 14698569883) (lf 14698569883)) (lf 17114816747)) (node (node (lf 51131384569869) (lf 8264916051025648255006) (lf 51131384569869) (lf 51131384569869)) (node (lf 12416622761) (lf 16577036300) (lf 12416622761) (lf 12416622761)) (node (lf 15772475619) (lf 8781370836397368541204) (lf 15772475619) (lf 15772475619)) (lf 116061638510497148122693696)) (node (node (lf 303139) (lf 8486511172588747358248) (lf 303139) (lf 303139)) (node (lf 9298023808194401697948) (lf 846775148047990832) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 139104396091627) (lf 90170691190816) (lf 139104396091627) (lf 139104396091627)) (lf 3260709)))) (node (node (node (node (lf 872488965) (lf 3277117) (lf 872488965) (lf 872488965)) (node (lf 125905692598437) (lf 8264925065921484406828) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325151) (lf 13959299123) (lf 17114325151) (lf 17114325151)) (node (lf 13503584176538450182190) (lf 129753110380576) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1225023082331373580) (lf 3383707) (lf 1225023082331373580) (lf 1225023082331373580)) (node (lf 59926672416781) (lf 8855337977568157040698) (lf 59926672416781) (lf 59926672416781)) (node (lf 7583965257) (lf 7674566185375712411656) (lf 7583965257) (lf 7583965257)) (node (lf 1859763) (lf 9445804943405474496604) (lf 1859763) (lf 1859763))) (node (node (lf 720660063086346376) (lf 9297915703657241051164) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 417811) (lf 9372026979807314968678) (lf 417811) (lf 417811)) (node (lf 121510733455517) (lf 90169349013516) (lf 121510733455517) (lf 121510733455517)) (lf 141304224653533)) (node (node (lf 121508719730837) (lf 7379472340983537303592) (lf 121508719730837) (lf 121508719730837)) (node (lf 1126004372998078618) (lf 806241100657721370) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 135255904018598) (lf 120956211920916) (lf 135255904018598) (lf 135255904018598)) (lf 9482770506747171700960))) (node (node (node (lf 1105927) (lf 3293515) (lf 1105927) (lf 1105927)) (node (lf 11745435815) (lf 8855337969871575646252) (lf 11745435815) (lf 11745435815)) (node (lf 141300197728433) (lf 15973376110) (lf 141300197728433) (lf 141300197728433)) (node (lf 62129856946225) (lf 114360215797796) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 46732801187861) (lf 9150341748868272947224) (lf 46732801187861) (lf 46732801187861)) (node (lf 1062952877965025444) (lf 9150666030031676768320) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 51132995624981) (lf 8117360100739585015816) (lf 51132995624981) (lf 51132995624981)) (lf 16443547861)) (node (node (lf 102815008776339) (lf 8855301932278463594524) (lf 102815008776339) (lf 102815008776339)) (node (lf 6936804533563976614036) (lf 806241099449761800) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8523571287) (lf 8707800028486463782924) (lf 8523571287) (lf 8523571287)) (lf 141304358985967)) (node (node (lf 10805829783) (lf 9371729708147047514152) (lf 10805829783) (lf 10805829783)) (node (lf 68723839311917) (lf 1112492472791433248) (lf 68723839311917) (lf 68723839311917)) (node (lf 6778593321) (lf 8117306067439661121562) (lf 6778593321) (lf 6778593321)) (lf 3211529))) (node (node (node (lf 110512261243017) (lf 3277151) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121824393) (lf 8855473077860397006892) (lf 97318121824393) (lf 97318121824393)) (node (lf 14228717700) (lf 6493884492663606050824) (lf 14228717700) (lf 14228717700)) (node (lf 70926083956785) (lf 114361021104176) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 7822230220957885309074) (lf 7896071238244798824472) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1450033) (lf 9298239987019668127816) (lf 1450033) (lf 1450033)) (node (lf 135254360342678) (lf 8781641045777941495816) (lf 135254360342678) (lf 135254360342678)) (lf 140754200477940)) (node (node (lf 33537051025421) (lf 9371981903129110954012) (lf 33537051025421) (lf 33537051025421)) (node (lf 2023615) (lf 806229005090111500) (lf 2023615) (lf 2023615)) (node (lf 123709890896033) (lf 84672327663636) (lf 123709890896033) (lf 123709890896033)) (lf 70927023743041)) (node (node (lf 106113677910169) (lf 9298023796645367906344) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557138605) (lf 1112485875990003748) (lf 106115557138605) (lf 106115557138605)) (node (lf 15906726115) (lf 129752707727386) (lf 15906726115) (lf 15906726115)) (lf 3424537))) (node (node (node (lf 1294470) (lf 3285391) (lf 1294470) (lf 1294470)) (node (lf 1417261) (lf 7084387492795500675124) (lf 1417261) (lf 1417261)) (node (lf 13960290440) (lf 8707529810309797806088) (lf 13960290440) (lf 13960290440)) (node (lf 1153054011597390000) (lf 120960238452816) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 14429642887) (lf 9298194924635115274264) (lf 14429642887) (lf 14429642887)) (node (lf 106114751783081) (lf 9371981940512506298464) (lf 106114751783081) (lf 106114751783081)) (node (lf 53332555816989) (lf 7674539165976971395084) (lf 53332555816989) (lf 53332555816989)) (lf 16846119099)) (node (node (lf 103914654638235) (lf 7084360459103108497438) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953526425) (lf 1112518859728715788) (lf 12953526425) (lf 12953526425)) (node (lf 1876069) (lf 90169885884436) (lf 1876069) (lf 1876069)) (lf 141304359002337)) (node (node (lf 15235063971) (lf 9371954888128416448552) (lf 15235063971) (lf 15235063971)) (node (lf 4362592303) (lf 1112503468981616688) (lf 4362592303) (lf 4362592303)) (node (lf 139104127639725) (lf 9445471644047699640352) (lf 139104127639725) (lf 139104127639725)) (lf 3195179))))))
set_option maxRecDepth 524288 in
private def p30572 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fd6169824e9fe706ec39a81f1002a02bc218844300fa2206169836690c321844404ff188fe3d4a7f7c47f08c13d2e2ea82931e953fb60dd8fab0e693fae39c861c9fd30b5c3174fe79e9e10c417f8367009601f27f0c1151fc13f96023804906cd3f867f080dc9fc716542e44fe1802a01827efc1971fbb00ac0394f978a523e5a6bdc025004e35ea7edc6b90e5922262ae84aa90231c24288423586921a0c4448810845b08d4009822c9fb3013416c80809faf1ae43994fd5896213ea7e9c1c306cd3f4627886a29f9f022464f4fcd84f220ae40287ea902b0d2441588148fcb22643f24fcb9f96058c0b78db29f9738540aa8dd49f930df42254fc7858608d23e2c8990f89019e0228066982f305c60c83669f8b087c1364fc3807a11827b5c1bb1ed53f0637c87469f7f1c242f74a19943227f43ac8a1c9dc3011401680608e831d0416d863087370c8c20b839a91d31b3c77048e583aa23a43ac88e49f7b15642884f7f9efe020a7ddc32307350e6619183988fc711f422f47d38fc6030c44b87d29f7302346354fb7829e01ca270c6d509c13ed6132811900c13ece1c68c8c9f630e346ed4faf802e08ba7d6c01704553eae00a807e9f533ea409a41cb930e072c4734fa9801609ea315c62b09153e9e0aa81671ab93e962bf85ec9f4703c47a84fa18a1a3e7e428884490db21b444c88448f7f1efc3eac8990fa93e761ae844a9f2f3e5c2954f9b847e0b727ccc03b08c93e5e2678f9589923e423ebc88d0fad3e4e022802b00c93e467c7848a9e2f1b5478b4f8f8bca178c351488790061fa4099484d910e21327c6c0a501813e2e2af84a680d300bc08d826500d13e2634486970e653e1e37a83989f0b04c400582769f0705f4039481b9132206a7c0c9d3074627227bfc62109153df61bf844a9ef7152c2884f79808a02027bbc7fd10d53dd62b18f469ee7158c2554f71822a018a40fc87f103d1f3641187cc90a322644284f6f8d761cb27b6c16f0a213dae05587349ed3011403f4f67832e01ca7b2c3570d3e166a7b1c19903e93d8616b80809ebf028406e47e990fe1fa238ec7110e3a1a8a7aec2a906193d6e2f78f5990e6215221ac435088e0d9a7abc327064a006a757ceaf0bdd3d563d486270f453d4e01d84d108bd3d460328063070604827a7c1bf03820d9a7a6c03108c13d2e24b802500de3abc2f6487390c221ca7a4c3830249137e07c84de9e4b1b4420c8f248e8f1b443a340d1864203441bc8342872f0c8c1cb4f478cce12aa7a2c4cd0d4521064208486872f105c1cb47c1911a1f02776c6cf1dd91b9e36786e69e870df403046e3913221b21c8c3870dc50c7618e812b07213d060f484509e7f02940984f3d8e5214ba79dc131113b3ac43e1485990b2225c4214829905220ac44e4f2b8d9e0e1437143319e560cc2370c6cf0dc13ce636786e29e6f1a643974f35883a18ba799c6bd06893cc60ad81711a0705d4681433186360cc244dc6d10dde1d0a3dcc89b1099042e3dc810a9e5f0c8c37d839e9ab7180c39848958d721cba3dcc7b911290d1e19083468fbf356c0b08d90821b1f7c0864f2d8d9e1adc1bd86e09e573ca4084488791361f723ddc7bb110e1a0a794c80d0fb93c9e2b8859c901b226c4064f258df61d1a413c24b0c4a167a3efc7df1126209a3f0c69b06cd1ee63dc87e086830c841a0434586420d12791c28b051a34ba790ce350526346278fc497052617542f74f1d81de048a127c1fd049d1f6643f87d88e6b13d40a3433f86420cfa398c7350d0e1cc278dc91513860eb44e54f198daa03d478bc4af09bd3c5636786b31dc53c4e35c87331e231a5c2c84f0d86460e5a412c6cf1e19203e35d873287ff0ffc216c42d0692203c4124edf8d9e3b7a22ac6d3048e15e42cd41278d0e1a6426b411f824e0d4408f445188aa0d342284f0f93c227543ac89dc9e1b0e1435a86e49e172ae4582877116113c261c1812506c209ba783c34d06b609ba782cabf164a1d545934f03832613442964f018156051a77fc1971dfb00dc0394efb870609c277cc18f10d13bde0698869806601ca219c44508660d9a3dac7b510d13bd615c8ef3806a01d2778c37d04e23bbe1ad844c833b00cc0ce80729ddb0e043734809806e1182168c2d10692202444988129dd31b3c7744eeb806e01d2774c3850dcd3b9e1be838303e53b96155807484e7090c2cf426d84da0d3c1394ee3870a1b92770c3870dcd3b7e1c386e49dbb1acc36f47fd912e1ff276dc5111db31f24429c87f10a53b5e2ee8ed70026080c2ce858d0c5a119430386f90d7612c43514ed7848e09143174ed58d721a8a402c7b510093b4e2ee848a9da319c425547f990c21fe2767c6630bba18223ffc8990ffd3b36279848a9d97176c16582768dc71ac43714ec980ca018c763c38304d5222644d8888905b225c4164ec58fe622643df4ec38c7e17b244fc5d50bd9203e44f880e9d83098c0324ebf8ffa225c3e14ebd8592020275dc66309513ae62ca8a3c9d53107c3778ea89d6f19c42544eb58b1a1822759c11306cd3ac644b87e29d5f21cc43087ca9d5b1f1c3fac88d0fe93aae2c185ec9d531b443bf8746819f031c067801a9d4f1b4c12183668447084c111801a9d4b0dfc0f281209d473a8c58e85b914193a8e2d085a714253a862d085a515b90876108821d0035) (ReplayFast.packedGroup 6 0x128c42c8542a25f1774305512d8dde1d1a7bdc4e71ef5410e01e9042a257199431751298a92128a893c595224b172c3da8832a247107c3a5512184fe01ba88fc5d10e02182a88ec0351ecd446e296853309ca1c0488cc7b110d617ba88bc1f9047609da866d0cd1e013fce0c08ff2a22b12243045113830213d42965111809610ca887c4eb202d443626a8f44a11b065c846510b89ea052a884c4e7198d441e0b084e90a1941fe30786090de241fa882c28b03ee01bc3d587c6a2070b2404151018a5643fe2f085df099e132435150fd803e008467750fb88920c5a87cc7b1108543de05284e9202d43d6146848f0c9e17542c185ed21de43ce3fd8874a1e33cec2e9883684171f2c3e187f9105a11bc2d685a1041543be0fb820a908f20c442350ed9ec201348765045814a4112876c89305ae3d3c2218261061943ae2ee8630a1b71b0486d50e984ca097410e80a906cd42e685c82f901e23b827ffcfff0f6d439e8238134a1cb0b2c7c2c5d510821fb44038f84a1c7175414390e18bda437e43987b6a1bb17543d84837906220da86dc227068143662ea88128307060c77e50d79ed2106c7bc50d58baa0a1c13b50d3834e01ca868c02b219f062c03950cd882e052a865c2b300e940fe2ea84e70926121c429903ea19313e427b90c78b0a162c3514fa39f46018a862c18b1df9430e41887e6a1831fa40064ee5806e3b9285cc0451102097c85c50bf805a134444c80dd01c61b0408c8340a17b1f3403750bb86ce42e608c8ee0a16f03f42714ec38ba63b0a856c045215a42ba85ac0ab003607f41b381c505aa01f2440c07f11020202859c4bb0d4542c61bc834285b30b6416d8366a15f011445250ad80fe020408c81111103106c4404ec1805e011476050ab835e01fa81fc54d207d42a6052909ca14f061c055814aa14b122c0a586fd0731428e14985eca143086400d509f869a071a84ec1b509d604c284dc5db04ed4266025804d06cd425e01e84f909ee40042324fd3838a3f4a411c0ab1e0214c40a581c51045425600b8230a12712f407144d38e4a134c2985073a0e61a8a825c58d209542462c68898a11f20143d7508d856601da845cf4f03e142261be826aa10f3f647a78f68a10b1584297504fa10207fc827508386ee0d02235c59508d542062f0907f8bbe1a8a83ec6c3068141ee36083468a171c04285507980621634156826308ca08b411786c3002e018408a811b068541de7e886a30bc2122a83ac5db102541ce05684baa0e3006411740e58b1a3f0a06fc0e50022037a7ddc4f309ea3eea837c5850b16115c7e885310bf717ec245506d89ee1a8a835c725209d41a60dd900ca0cf105441150658bb61ec279fc1591e7d412e2ee82ad20951f6e40287daa0c7186c43c887b0ffe20c4765800908dd418602281d9038206fc82fc25f00c11c6638c86a2a0bb1c7c303505b86ee1b0c1a1505985663baa82bc2bd20ab00f42c68464a0a7106437d874aa0a315c42cd504f9fa2122a826c07f00960d9a825c6650c1141260158074a08f1fa4243504589d621043f68130a08716347f746f38de6122a820c4e9026940fe273850c9d67046c759503d8f561f9c09744318dea10c42248fbb03021cba81dc4151f7540e62c5860d0d76119281bc0d9068540d635d872ea06720b43de5031896602d2817c8730f5d40b6052815d02610e6e37f839aa0570d9c814c0f701f6006a813c19700ed40960198070a047124c38186550be540860fb8276a03f1be4351501d8d7e164280dc029041e03142bf84bd08c9406624987030caa17ba80bc5d503ee1ecc4205015a02609da7f2cfe500c1404e4038840a02309fc775500f8e961e82806c17b1e01402e37f808305aa0e62804c4e71081401e2748132a00b11243348314a00705cc012806ea00316242c786a29ffb00e47fe4fff90c2186a7c3c4e91ed7029409a4f3b8b2a11ba750c46f11cb186c4308832914b00bc1318060913300ec2688464912f043c08b836691270b5c041488d89e213cc2c486a284bf097c13383669117002413b4885835e21fe275886290ef075c4724863804a3cea36dc2811e451b1e36386da8e7b1b2439e483f8b463a82197c31b065d0cce18d8332907b05ec7b5482386463e1a1a4c89306911ece41187b29043208c41048079046201a3fdc8230ff51fb641187ec9027226440947ad91321eb23f9c8990fe51fbe43187ee8fa322143e8483b90fe22923d5c88d0f5520c644688308f63225c3d84799912e1e6241cc89710ed1a0e4458682890f20f424348379076121a409c839090d1ede41f84868f6320dc243434990260d22006c7b100191eb63d6800c8f671edc00647af8f6600323d5c7af00191e663d5800c87231b3c1c844df8f323bb225bc4b709bd3d961c286e0904f1b4c4134f278da63c9a76ec6cf1db93b8e3678ee284e71b4c13947438da21d0a1cfc323073d0e76191839c8e971b443a547458da21d12372c6cf0dc91b7e36786de8e931b443a440b5864e02d21a1c32106851676369859c8b331b4c2cc459b8da6166a2cfc6d30b3d080e192820289bb1b5426e44e38daa138a34ac6951ec9217e30e854510fa21fc42f4f3b82b2029479d806e9ffb0d9c08b833901b53fee01e84cf1ff3163c2324fd189e63f427fbc1bb1ed13f9e08a8ee104ce097c7a78fe703d9)) (q (ReplayFast.packedGroup 6 0x1bf42f352838e8e18c279acf350c594a0601b8070a4ff11f47a6527d89e6431a93dc6510bd949e623b91b8a4ef13d40c68530a4eb05fc1c981bd028949ce15d80749ee300b47b848a5822a2292938cf691ef2106c16e4fe1805a3f827d1cf791f463da2937c17d1df949b63fa8800a4d71464245526989ce1442933c03f215549960c584f500e6004439a81c5214942a60a890a8a4ab008c92a52638d6a1b7a930c4c90a2e3e4292fc66b0951497625e91aca4b718bc319841f0bca1d1a92cc04124af11e4878525584ae43d21cdc03b1fdd050e0a1839aa4a7049c81a5251895e1372927c0451ed200c423e84a7249b0784031524b8abe14ba924c4e70f61491e23a8f3aa48b11e479d52438ba618e42f6515f8cd6457a8d5c1df2355419e1ee9066a1cf0e342ed90e6a48315248b8884f238144ce05581448e1705cc0b88cc68dd31d24792841307f1100e374870b080542c636180d7216104360758371021a44ca756cead21dd20a63fc87ae8e1720a4385432f8d520cba91fc375247b1af41a0478f8f1e0e0479c4c85871a321291dc28d1a2940be2ea81f7205e17b291cc6b10dbd48de20e8748a46b1494232523387ee48c620a839ea45f05847c250f7805243da916c7fd1d6209e413a8485001604d2915cead041948a6391852ea44f0ddc3608221068948961f582c2a4431adc910444f8822113a911c0d90a52049c407522186f61b9290fcead04114876335842aa437057c0b58db4a43348640a981591ae148666af81651b69485e33787210c15485620a8f0ca4271ca43054f3d83323cf2908c293241f125c037520d82ba34028b5c67319b51dee3bd8f389f47106c031806522d63e8c08c823f06cd482e35a8edea41313a41c691d7105644da903c36105b948161c18366a4070f942284777884a1c1c3bb4079834201e2900c1f71d9547fe2209196a3fb0514041839305b947ee76f81f4a3f301ec00d4079806a01e28fbc035056a01d28fac4e9071a475c00591be80f30ad403c51df884a477a89bc5db226d47ce0d78082a3e31e4c0fa51ef86f20cfa13bc5db03ee0a2c30d888304ed45b6246916c903702943ea87e5103603048f6c12f039a0f2a8f5cf9f0a2147a6150806ea1f343e425151e7801e01c27d7c00f1f5d239647291b8a3cb186c441c8071105478e2b885988f7f015c3df80c0a06740cc02b51e18102003c03a51df8e0e0f327b1c43d1ec547763f591db900a09ea8ecc195055e01c28ebc38d02c604d20dcc0af0372051a8eac19500e1474e0c8844107f94746054811101c146be2ed91ae90bf01fc04081af0592217a8e7c7090ba63aba8e6c37901ae048a7fec039067a08c400c832503fa3ff28e5c3e70e6147262ee8fc10915471e2ea8291071a121c3db87e9100a04d40059142a38b0aec03b51c382de15348e0c4e7092620428dfceb10ffa04cc13a81af220546f643685eca37701147d18f68a373010423751b78b0a162c7e8852aa36b103c16e51b3816612ea8d8c6bb09ad1a06390860e898f10dc13083168987131c34084c293c70dac4f151af8e721862515c38d145546b601b8464898b12b426248a9865a22a28d5c37f089d46a61ae834d024942560079094a34f006411851a5a12a01828d1c5e7091546860188464a33f148c35d872aa33b107c3a4519b834201e206ac0d50192006a8ccd001231f00f423250fd877a0f0c1d88a7e9447288c8bf89230746249a6bdcd7b21fa31828bfca23074e0eb451249e9a2fe27a42d489e4913b02940128135113a01ba517c321145e463c51483b51245288e4928a23077228aa8c7ca2f075e0eb4495518b97ca025c59e4a2f86460c845178a23078e24921ffc3230642463a171c3ff23160b8a1ffc3ff1a4f0a4c1488d2687ff0ffc6974a3ba332293c24f8a3aa33312742508a3ea32f06641fc5195a32a28dc51483a3145d46568ca8a2b075e28928cac3a90776288a69bc25904ae2f7a2f9c0d71a6d03be07980ef003517ae2f584830be5464e0c984d10076038a8c8c1990e4614ca8c7c19908821c8c1fb518d84a6280a8c5c29f07fd083e129832d041d4616330912e9c771fe410440f981f2006a1a1c2310d120d0a71ac6d30da218d269bc6c306890ffe1ff8e5d054238d21ffc29b052e38ea171d1851a6e0a54690423785c608dc1ff5189892e218a8c3c25904a632d28c2c29f05320a7468d51838912198430351818b62256a8bfc5c30b5a2b628bec5ab0b821714506517b891245e636986d10c5945de01c80daa2eb02a406d517388ea11e466651718ba61ec28b7c16109d204c28b6c4e7102545ae07d80f100c545a60318065047e3b1a8b3c02b219545964278510a2c706848b0c2af00ed457e23e84a8a2bb0e0c1374eaf892e3abc037515b887a0c4a8acc1810e69455e149887ea2ab0114031515382362202816c4e92059454623e8ebaa29f21a40cd82bea29b11040fa514b8f8601ba8a4c117088607d28a3c1bb00fd451619b80daa287175413d446d808211b28a0c0451ec144fe00d8f57048a0d9a379c6f10de544f60078017046544ee16d91398382020a89bc2cb04f144d678a882508c51e963d387a50d623b8a215c55f0955100e3aa8403085544ce200842aa26303ac4f1c0bd0211216642c89e913ca168c4f1485990b216f42d88ad090b32b642d38ad48a87) (ReplayFast.packedGroup 6 0x4f5e30c853f08d54f560478bb6a7a705340a3817f07314eb633793aca6e71ca49b943db8e464dca1eac14d028e0f541ed83168fc31a3c3f053d18d12179a9e7c3bb12554f36022807d062a4f2e078837f02414f260c8833d07e5132e26580ad01b94f1e4f48add15ae16c44f353c5825e04cc005848504f53cce21383cc84c30ddc799425b84c2096c1b34f5f8a1a45bc25e8f5ea7770a847394249a27e09241b340538412001c02980c0a0e70a3c9dd439187221e3c0fa44d389a614c43899072a78705dc76c93bea783064421e81f4a77f1c1c7bd468185621a029dec4890a614eee1458cac87b30f6407153b98e460ff29dbc28b1bf54ed6394860ca7671ce450b53b185923de29b1c32726c54ebe0b2806e9e03061478053ad887e0c5a9d5c36506a604829d4c321064a08aa9d3c43706194e9612b90eea6b30c849ac53a3855206348388734a7430e348a1800b025d4e7e3828427079d4e76078811ca73706ec0a6539982fe07b29cbc08b16a94e5627d848aa72741940bb914aa7233cb45198a690eb629929c7c4eb271b057c8e352a785524a9a7aec43d1eb94e2e2a784a2a63f1c0c98f46998d321caa9c4c6d10c654e1e2528674a70b155496a5383866e0d9a9c0c0190026038a9bfc63b0ba64df638281711d5d4c7e31d931ea6f705c403751cf8552473a3d3c6cf0da21e9a9bccf571d654b4e15492d2a6ef174c31e85eca20b05dc8825375871a057c916914a9f7b1c0c7de537389ea063429752e1867a4b827d1c0451f454dc60c384f510454dbe0458cc29ffb06447fe4101820212be26e868b095e4c3c8e8819106814db60ac92b9229549a62a69268a6d70e349165087808a4cfc8435369810e32ea992c0a926494d9e0c98532a597060427a92ca9f9f02347e7536583fe006a9b1c32101c125562de8954a6c3092c2cf535f89ea05329aec15321394d6e19a8388909b022c0478c9a898b0664299410982122134262535986ea0d9a8eac03523a94d5e19b80dea6ab0b0c51f5137871a44da9a9c5d30c353d667ac85eaa6a301fc00a80db06ea07b2436c86d0945475615a91d4a69f3f6489d832106ea3a9a9a6c21b01bd4d2e16585db03ee40529a4c5950b954d1e38481630a214d161c68924a687436442251598376456229bc53709454d064fc82ef15654cfe017811b25594cf611f826aa67721b42f5533989d2471a7c6c155020e0cb47c65337897a030a99ac4251c35030e0b380c2a667041c6ca53318ba6204a997c4130e914cb60b191f4a657155c73353298dfa0e72959c155071a4aca993ce1d0e12382a992c0ab038d4c8e0ff857ca643175414385eea63f174c2f7531d89d6471a98dc4e923ad4ba697484a2a40f0d74903531989d6439a7e6cfcd025d4c5e0c482bea62b0c84192823091c3075c0ea88e087d7086c1bb83eb067d4c4e0d082bea623165420b4071833601c2987c02d022202a406e530d84ca09741b3530b81e20d9a080c1110152040209fc0f7027d4c262ea828d20414c1e2748163238d4c1627492e2a607074c55953018aa2128a97fc41505b93ed601780451f6a3f4a20bc5db082d4bf620e840f0f454bee14e8fbea5f312dc00d489f850e227a97bc5d521de4bd687985f0a5e70b2c30e4821904221d2978c33d07e94bbe01a90ce815f03c40578734a5db0dd47e952eba492213c8e152e9a3ae210a973c18b09ea14c23e9c1072152054405287d2a5cb0a0c0aa838d226e20ac959504789d6411c8544f5ba3861c247ad52e382aa471a970c0ab030a45da20bc2cb0c3504fe20b813f038d20e641c886aa14f13d485352df808a00bc7ab52dd85aa020c2088312a14308a48505071802241c296dc321064a08ca96cc16b02ee385276cced900dd4b5e5a3808717854b5627481610a214b4e19e819125a310f41fe52cf8912182a966c04d11014b2e0dd81489adb4b2c0bb81731ad94b2e70681711ae54b26145828f1c794b1e16a81c100f94b1608a8ee081f70b5c89d85dd0cca18c407d83130d3611243a352c385621ca430752c19ae205c470552138562484a84dc1f721354afe30384890a554af632184a2a5770a2c71f52b989d61ec295bc22d227a0c0404052b599a641962739064a54f098495352b389d606d4099414b864e0c8c0a552b180fe070c44052af89d604d27f6c1811fd94ab61328060a0db13e48364f71808a3dc2955c4890c194aa62ca88e495b71ce456d52a7866a08b294ac6c1068141361fa817f073d3a9e7a7904c81f70b5c2ee92951ec218c41888313010603ec20f837d1d4d4a9636a80fd06cd4a8e1fa813907f94a86390912ca53f0c44189837d04dd2c7e2ca86410e722c7a94ec4e722cb49248b2529b886e0c5a94cc1111dc1488e75f8274a41303c409051cf867a08b2201c7550805441615391ce841f00a4107423786de08da374c0272209073644d86e8821b0734086517f8506482287ed0fd22fd22760ac889ca3af123c8b8513186d644c2218c43d086145f627491d687df0fbc91149e9a2fa27a294bc67311114a5616b912aa52715ec94251ab882246aa8e8c02d23a10cbe1b6832ea32315848c85003892a400a7c3c15d1f0d48fe1f1923ea52300dc22f45f386f217ca25bc6d5096d3d963598f64a51f176c13d528d89ea122a945c4f5030214ba944c72924ed4a1e43585f0a50b))) (q (q (ReplayFast.packedGroup 6 0x26c8578263008a09dc24b849510ca0c6c7408e7f08ab3fec82a82ad0b1a13241169081276a42c213bc04510ca0c6c709859501360114432831b04c600bc857914104ee09fc149828f1d0239cc2c693ad254e473c1178e850ada048422a87390aa60d743a48afe84ef0114432831b013642b413b453f813642bc08c8111008a219401790b484ef176c2ca809b1d8211cc13190af1b2a09dc3e587c31116218441687b1059211ac29f93cd0c6e186213ed3cb00f909de01293ae8137450404d8c4301363f9c5bb827d013601145188c2509222fac23a86430b2a00c4349869106c60d94101801b0bb609dc29b82c900fa06ec5d480b520be097c08a85472782305213ecfe7013609f45bb4fe78062011404d86930d221a141b1836522ce3bf42c88203235a006c06584d721a202d213ec27d01364f5413e86430b2a4ec413b427d84fa28c604d86910d0a11f493f8eb70b2109f6612809b808a219404d4101891e411a04dd14101360c6c13e8a311d0604042468d49033a3a4a080d14101360c6c13e810114623a0c71091410aa2352472691671dd611d474b827f20c128c6518831b04fa4504080809b1b87023c7104a319fce0c6e92793fe84fb00c4022827d013645046d1831b0136370c8a08a31091e35248b38e96a1730cb41c6892ea08f0a348304dc38636026c8a08fe72172348c6fe91671dd6395413f82af0c9e175471e8f5b208e394c8688dc2a1733f9c18d809b228242e413f8eeb1a9142e68a0809b1a9238848b3855108ea418474b4fe7813628c218dc31b01363f9c85c51538afe43ba85cd1411c41099e02293730ada4eb413392b0a0c317542c1864f237a128a7f3c08f14634504741409b808a026c432c0311ead026e04d90b910c92646274849325c500b677e802d00c6034c948486581360404432425f82be47a2080c02d008a4b1c9628fe704be099c830810090cb454c688899127fe454c69d855108ea21946808d450bb6123482f4865813626448a993ff1a7611d4321859509a23d4c44c92990afe0944133805f0b964aec94a886501be053c5188d00a3d3009c8f45153a7fe454c9ae91bb9c26124423a91baa7f7176c24a84e7106d4d768a9899127fe026c01684d11ea6226494c826700be4aec94a80df01c2053c0508e13092236d498c8e0aa2a74ffc022809b22a6134444c929904ce4aec94a91d111014a660229298a5db0b4c16a90baa5770114268819f261e22024c8c0450136264494ccee12532046444051bb8c8638746b09128a2a7023c73f8495257638fc73f802702da4276832914aa0bf2a4c95e4a319d6220b4518909c95274ae4421499184ce0114958497990563daa1b8c5390c310c6e022831a8137011404d831b806209f603f8045258e06fc8a9905e81374ffc04d827d22ce0c6c7218dfb0c8616544bc431b84fa3bac13f86390ba600ac2ca8f7923760b2423993fc81374ffc04d42cf865a0e34541409b84fa026c2ca9167059e25e470f42cf8c863a02166c5730bce1a1c2c8409b8c72165477582af04fe00ac03580452282013c16f897923ca0b3c16682c900fa264497690b700c2099c1828307067e2af447d8af11526026c1b880ed0d9a0c6c1a487ce92f33bac0158045228225e403e899125da01841828307157a074c47d49799dd609fc015804522820b4c17c859f00c225e4976cefd00564824078834f069a071c86881370036080c34e86890aea135c232461f891e4c0213ed3ff26ba347c7bc93fb0c3e4d7468882d3059234ec6a3827f051233cc2ed81f70c86165430d88790ffe09f41c587e51a6645b48548d451a021ca40c684f502920fec97683f8a6bb50049ae8e3f28030a2c30fc0450c3e11d432180810b2a0b242ed93fda802186a9aec08f1bed187e69d861f1c7d222e2ed87cb0f862014416888a8c3f4fec022861f010128c60038f3a932309cc2cf8061069e482230fc0311322120c24a8e130b2a0b2401390211002200c3ff87f510621fa443c861b0c3e18dc32085c50e6e3cec003804526ba3a047428dd31cfe1c7c9588267088a01841c387a09323384c16480270bb6408440287cb27fa01ba4bcc99105fa0c0c4bc81cf1461264652f899105f6073c55e45378f961f0c3e288610f62211429b8618a3cb176c8f2909aa80f16e410445c58b6e171487753fba7fe4fec14682931a3d50164259300a79701849e5830ca7ff00c423e8fa2a7f701149fd93ff01020b2423a86390ba61654a01d353280321e443d87ff1062222e4458f3aa7ff34746fa8d7d092e00940b2806f0f96218431c85d30b2a3af430d534988ea4d229fdc04527f602029fec1651b294fee16486390ba6426c2ca91e4a7f3160c52b53f78052059c19680c081eb03d427153f583ee4a3a9f9c4eb02b64fc61c691dd83ee176c14491dd1ed54fbe196820ca5370ac494d522b82e20cb4915806e80e30abc03853ed851a43ba85ccf791ed2412416a90b8a7430a449d053eb96c22d7c1b353e9805e4ea29f3c7e510b615129f2c28916d91fde2738d128fb31f643fb53d790c220b49eb53e38cb235529f0c4110629295e52b89a70b62296a9ccc1591b9d4de60dd93989e6f1a2c79b4d61a0ca210a02ec05d26f11f7e3ef815f02ee358285dd29921754f7e1458beea7bb2f4c5ea8366a75b0ac49d653db90c218629ecc0f1038d) (ReplayFast.packedGroup 6 0x333c7398cd11322323240dc033219601742ed819d19ba01c4664818319261eb6274838d1082439c403800b251d06c685684ef0146206c047805d0362319c2ab848d0f59206e27780a300ba318c0d88ccf02da206c66891ef195e0a2c02e8c63199e1254013806f0f86184495a481b8526125493e816d00de000427390f08f5b358495e44ef89de028c01990cb00e23b9404a819d0f5a3a042498e7e8f5b39cc775827f030606743d6881b1bae3a1c410c5db1eb9206e739818310364c146e9481b833a39fa3d6ce431d823902277c09509dd18569ed883289df021c69d44ed833e3d4c159d06f113107ee24981b389ce49620d8c05d1fe1030e0198070814701740d880c303f6028c82c8ca4814707ec06181b1014641646ba40a38362028c0d980c303f613b4775802308ee010413f82b3055e383c2ed81f7046a36e477e818b1c4a12342a484e722da4054417884524f2185425144eda0b237ea0fdc0c30366028c0d8805d09da32640fb828d03f232646388029193a0cb42c181fa89db06c4051848f00ba465c4178eeb0dc609fc9bb83cf8afe0ca623f880883f7123c9bb90f30419030e0d980a303620174061809503f611d4194805d1dfa00dc775814f04fe0acc15786430bb60f3c64990cf19ba1156246916d108a44a21e7cfe7199107ee02e81fa818706c405181b3018611d4146848f0aa24182061c095091e18f42e9805d18e6030c2ca84751dfa3bac8b1818b029e09fc6568c87022202941c682c90102020c01f81af1e76430c0974329a0b231fa0fdd059196907e61578eea818701746598eeb04fe0abc7ad8cac814706c402e81b3014631e46be853f20b23662051c0a30362017406181f9199e176c775827f05660abc6688e730c72124c7ad41f98186028c0d981b10042041c77e8eeb029e0acc1578e7308aa07e472140c3814606cc0d8805d03f606c48b18e73014606cc01081071dfa3bac0c5827f08aa041c010804102ce2f9c5f18dbd232e0e3441787e51ed613b427780c2814706cc0d8805d1ade327c5e08bc51bea010401085db03ee3bf401b8eeb029e09fc15982af1c2e39cc19682351b66433c70a84e709261c248b89015202e21ac3f88819014620841048237079d08d60fb903283f732bc7fa8efc83f339042498dc283673b940d8d1bd00ba47b4631847919e2343c0838595208e184408f847f11d6478c8e740c3871a02943ea87e510361eb4061812f0d5e0ca40fc81fb036606c411a51eda37a411c02e91ed193e017463c81652086473c668857f0c723d2a94cc47f08bd49f62e99245a4921f0a8f7c05d208547b68de904700ba021c851d197105e1b8c8218e170ba6125c31c91cf0afe428a8e7c47f1f8546f602e91bd239e025463251cf9a2246f6047805d011632828d7c71f257d42f602a8208a08f017482390bd1bea32bc0438d1ca17b017485e8c99011e317285ec08b012a3422823d047235e42f28ddc4f124f946be04a808b1a21465e0209244a17b42f47095141814a1ba21a1c167065a0a8c3828342a1ef125474350bda08e4ccc857c02308a9411e8579046a16b017465050af80ba319402e808f194142b602e9172a0bf21848d7504780ba3332819c0a5071a1eac40093f497530a245d44ff5829e458c0c58e73191a0a247f3c32d014a0e349fa880110061f5c3f4881f23da4fda7aec4e9071a210440393f49d834c146de4dc38e1202ba5f5c20d075e4fd25d4c38d27e928c643585ec914b42f443a488b862a0134219482189264c7a29fc5950c7211e412b8583224a46e229bc2af031201da22ac4790082095c8198f3a86874e7c41085ea861b229c8f7892284fb0b2480a4277892643da133c5730bcd02be832884f24d1026e35e834680bb45040578c43015e026c8a08ee51a92099c02e80af2282370a133c0af22820114432831b1d0502be05782671876026c1318277008a229405786930d1e1a141af9055055a163483c84d720e210f43949159073e465a13bc09b215e098c057835306ca3b040908a311dca11f41338c2d17aa023c5bf4267815e026c7728b77008a026c7608473015e11f477282770c7a1654133427796e6165431c826785263af4088c5d3280502be057805d813642bc02288a5267e4b1c131802f1d82450402e8ff505a607f48f185991eba0d0a057c09b015e3b94688845501363b940228865015e098c8578267022214fc445807d038e351c20882ad0619099e22a809b1dca01140578263005e2ea413e809b1d8211cc13b86430592165429b84830c3621ec4188f3b000e000443c87e50faa123402284551dca219424c80af215e040c5f58cf31a8e351485482671a012fae6798d471a664cdc82a453784ee026c76084730c8616542ed85370c352ea604d82ad1a8d115613b809b1d8211cc22a453790c2501222ac595091e18f42e9861f108a212c42193d7266109de02280af10ca0c6c04d8ee51a7502be13b809b215e098c0228865015e2ea424c91bb08aa387a057c09b008a219413b8263215e2ea405781110a7e222c03e81c708220c3415484911b6a4e3c70540af975209dc31e85d30bd2124424c809b1d8211cc8579141052616548dd85371ae200949b692111b6a053c96080af05520484263837f06f24ee433a4ba9811e09da518d055055a163406b822c9117026c13192ec84ef)) (q (ReplayFast.packedGroup 6 0x47a28b7c00322dd47b631c859526a5466e4dc82dca31743f47829165a1fa4592895d18b1e0a43f4895518b8eae1d7c3a88ac4a2cb1dac59550fd8ee21d6c87e512b8eae1d3c56050fd8ece2ca2860c74f0eb22ada85fc301267942e621c81f48c5318a412581b089a73f4426950a7806202ac0c384d1217e0f661ec9276a10b1c7c84250618afe46b2285d1ad0c0e12f4285500585ae4012823c5730b2140c615d919a90d3066c4345013809a4bfc0414fa98ba6124c31f92fa9f0f1ad43724ec18cc612aa67ec49525a933460228084988f0e349168819079515e612385790b390f660cf80ab07b2429a511c281269512be25784e286670dac05e83329273288c87e8939125e0e944984939876e0eac49c4c1b9836311c55a875f1611311e3ae8775158d306e3b8876f0eae2ae250fc039067a08ca079c0f101e601fa4d9cd3519de057467e42eb98363a542a48e8485c30bac4d282e113650bae17282eb143d306e2a5854f1cfd2eb62ef857c973303dc09b80cb206126e6040841b00fd063e0c78fdc85d326e417a82e9136126e64dc82e713b50ae613793e106cd08d63f688071f5104a602885e917161a6c3468323064210f489582a903321cac1fa40519716219402882350572025c0948b7d1df22e62094c12916ba41645c6412997161a6c3508321064e464c01d8ef916f203ec246812919a22db49f281f704fa2d7c274838d09f62eb4809827a975b1744245427d86460c9c13e42b9965a3be4598423580a221945c5832306420c9c248809101162d4459f8b31232600ec5a7812916860a3c0bb90ad167a47a43e18235166a09f60dd817b028908d675891f48253064493c405190ca0144048808b16a22cfc094828f05162d0c5e98b3c825312445c581290296411c59a8b43071a13ac44e4129804a12445c58b4f20061f0c3e48eb110a604a459a906103762d0c449882116a904a65a7849117160c8c1908129014a45f45a1843d05620fd4664870124f901464328bad00a22e2c24c80fb1d820ae48de8eff1dfa00fc11a817d03ee00a460d809716862d3c13e8b3498372fdc6038b9f04fb0e347c34235a3162f7207dcb69012e2cb2028d05900a2334401e8b6680a32e2c82c8b2d00420d2c1ab83230642081407d814b208e2d7c5b6832d071a08d4028826f138108d68238b6d065a052c5af80a527ca07dc3d782350ff22e0410686650afe4a0a07dc1f717162de424680fb20c206ec9f2889323da2e042ed827d010503ee5bc848d17160c8c1908b5f09d2057460d843d05620fd466480fb0e022e145c085550bb6459260dcb7916be057405b832306422db40d590b8975b21945c58b5116fa025c0108ec11dfe3bf47758c0b007e311c0ca817d0556306c5d68bef014a07dc3d587e722f93e1e05290c11f0d4a0e34d83550bba0b5c82e9282a4fb2d3c59a938516b149e61918321087a0ac41f950478562411a8f6c35706aa0d2c1ac832309ce13ac5bc92cb27d546f60ca91c4829706040a5516d84d60182895c323064210f415483f2a1470c8c19082af2145430e0be8fdc99a341646688b66a15b0d5c1a58be7215a0ab41384cc986460c841588cc8a15b0c94190858d0461428e21e83f280a70024029506186460c9c0dd817f0289411e19183210e5206641fd5033850a0a2c5ee405b850a2df202cc05b00b2006a7f3c941126106a609d81a897a700f415b8be697172f4c5c5809901222d8a7aec3b913812f4e5c5809917a50ae601b82b917cd2f4e5c58bd3008a3b025e9c09716712ee61d7914297172ee402e8f5d17163f9c04a905917a53fd63fa82089fcf2ee402e8f5d171641645a84f5d9eba2ce40478b2c9ebb02540458b6297172ee402e8b8b1dca2ed404a8b3c97172ee402e8b8b167217542478ec11dd600dc1578b431eba4bac5a74f5d80ba00fc14681f7219e067459a8b31071a00a45e7c0a51737423c8a14b8b97720a340fb85d5091e02540118ec11dd63bf401b803f055e053c5de8f5d1736471c1c684e922862f3c400819d0f5602945c54f5d891e433c5e78f5b8a921c2494e4ec1806e3d5a707c323064e4d7a6e1c1f700524fba6d9c2af034d358601d84d126c533461568be699931c841fa4be7864a0c842c6823284c7098c9f44be38b2211925e2c2d70bba44aa5e0c18b029525064a083af12712ee65dc8095167e21960228864829713d40a5499181ba0de40714821851e4e4a40dd07f0e4a183a231c49310d6213c2f6850d0afe12f423144ef85524bc20d8c5770b35028e2a68e8a80e313bc0518033219601c40ce81b11dca3bac0c1827f1036385c7078e251bf636e42468820903713bc775827f1dfa053c0518183006601c40ce81b100ba174c40d863d091e26445e083cf0bd92f06435931b1b6926460ce8e1c903738547398db30fef124c99c44ef8362017465084ef011606c4051805d17862f1c8cb882f0fee39cc40d8e1709da3854475c49509ce41d240dc49724b2139c7f88e148fef06c48cb882f0fe6007c051805d0fee385c1cd857f0b1a37d412b82a121dd1fde29f90a31be913be0d880a300ba343c2778d15091e3fc43fb925889df465c41987b51a1e190c821839b1a1215fc12b93488363028c02e84ef03620674019807121963bf47758183029e09fc475899119ba123440d499199aa33144c88c8e91d7) (ReplayFast.packedGroup 6 0x392442dc38d256607dc415914284f704d400182390e1206740c18ddc847300cc86581831bbe04d401990cb033a000c77c80c300ea09fc0e58ee5071a06d495984eb0fd61f94402885b1d221c1c2a685450e6e3a643398e4b03ee4fd413a827b1d2e0b242e8863083974c9c70f41358186060c6e681350066030c0ce90cb1cee072c03a827f1cea124c2ea92b910d61fc42f680a70c7233148af8e7883973b9471b41358066432c0618e771dca160c71b40039dca030c00181350066432c73b857f00e6053c0c1819d0b0638e46dd91ad092613a42ea84bd0a264ae44274135847204d400181830066030c8658ee51df2072c9dc8583071a36c20e5c03300ea4ddc001857f1306020c17d89870395260e02e8983000615fc0198073030606747728ef9235a032c4c6804d009601ec0e3835f06aa0d3415c498d8102006c1699394930f3bdc8d64983847204d4001857f26ee00cc039818300ea067406190cb1dca3be4339866b06120c1c404927f235a129477b80d91306207c4c38c8503ae07544734987871a261c6df8db10ab237124c3c58304ae36e46f6842713bd260e73b85831c7236ec71e8cad092615c62749258839f15c455b81cf131915c60eb81d1130d08e60c180c303a70e7437f9329091504d6001857f26ee00cc03a8ef9026a49fc8d680c71dee23740e98aa7060e274c02a8ca083a716d42dc8aab1dc6274a09ac0030afe4ddc0198075235a3bdc46e81d3153a0c241828aa70b72274a063c4d52359000e9bb8033030601d406190cb1dca000c09a82390fc60e740638309060a2a9c4e985710b221acc2e18aaa8ae315c42d68aa4818f060c01980c31dca432c9bb8003026a08e43f1839d018e2a723f1c6871e21031e0198ee50186060c9bb8003026a08e40398ef9039e074c0eb87e3072e23745508ef7018e117c23e84a51e124cdc18a88f923f11f8e01980c303064ddc00181351df2260c0e58f0d1dee1f8c8d4423995463c341cb840d131d04d60ce80c3026a39d40618033030601cc0a78003219639dc2498dcd09d2281c42a88730471281e24985111f7a151c9c28e7a847300cc86580c31cee01d413f8238826b0e3409a48f98aea080a40fca9107462ada200c69d0d2e13ea09ac13500064ddc01980750306067477c84011dee135440f8457256212a240fc8f903a62aec18483051626281c2e18b1707021b92200c07504fe432c22f847d1dca10046e084930baa17c42e2d24910d510066ef8c8f0926095c9c94135830606741c68ddc8007060c0ce803301863be400181351b6e0e3470641359df200cc86580c30306067400193b900ea09fc20084e702691006249885510e608e62ea85f0826b432c9dc849300e6053c03a827f1dca144c25e845f08fa4f046f985d50be221bc3fa80a71939000e86580031c3d029e01193a4800701cc0a7807504fe3b9416f8003014e17542f8886b1d621ff413d800b03ee41046d840a79bf217540fb85f11eee09ea001c4810906124c5e68df91b6e38340fb823504f621d441a8801100617ac3fa87e9103e19340998135079a000c00380a7080217149f6823908dd4f061c68db4a77339dc1c68db8931f2aec0e7898e91631e6c2b441cb9162072a9cac2030d3a1a5c2bd93949163073c0e988b0a76b15a425553b1849a02029d7c5ad14094e7e9cf93af1406168c50553af8b7a16c4586539f8b8616a42da8a00a727008c97b53858ce612aa9bbc19d018600cc86593770d721aec8d653778de61cca512c0ff09c5066e0cd8a24a6c73c341cc80ab09f242929a9c5db26a54d7611a8874a6a71914472534ba7da43cc44f533d846a215a996c4cd09aa41fa91eceb1265917de2fb848aa1fb18c4316824b0b3940968d493d89e4708d442042b383260aca790c4b1234528a62ca88fa85b70b6c0424a2585764092216c2a500de0f2686e87c287833bf47758195057d0ee61dc83c107920f0c54543c1877228dc1e38a2487730ef41e083b914510dbe1bb923c84731b2c1b78239085929fe190837706cd29263af8b0a878b0f1473b87031ce90f1638287071d210ece1d983ab078a0f0c49e43b3876624bc1e48a8487670ecc1d88936948b0f141d98a7e92fb1d6c3af8a1292ef3c8c790497592ea29144bb854114a925d652489750a7225f2524c53b0a7a29221d2c3a5077e0edc5424f05a2563c1487e8ac2a66f0d3c1b08124a63f161483b530584b2094c6564d9182da05946c84e5d851e3972895c737225543063ad90c0a15b00f485652d7891e4dda7e7c0911f9d2136048884ca253123489447d380421f4a263c2a9098d48065c592d6a19b0a0490050a3832a428a5f3c0ab21991abe01e8be686671abc1994cc9887e332218dc86506351a063378680a5e3003c8674bc397162f0a615c0511855490624692408f7f00843df48378bb620dc8cb52eda32e165482fd05f10654b8e37b848aa33b467491b8082a5ab3f6489d8ea69cbb0a4c1428e5ca58f0afc77550858cde1c7c9679084a2233d847ec9110a1bf174c86f8ec2a5831a742c848e58b2a0b2c47252bb8c5a3cd47e052b5885239ea958c4a70ce615a2762c0571d8a4e92953c69d0d12135a94ecedd24c63e62947cefd094e1494948528383de07c41bf8122a49b3da4022924ca4fb1bd41cf5279822a06440f64edb82e63b6c80151f582ee)))) (q (q (q (ReplayFast.packedGroup 6 0x14f6405853d13bd24461918321133626641d183af0a7a26721d3c32306420e9c78d853d12260ebc1da891092270c8c19089c1078e244a33dc6250cf619e21d3c323064225cc1d38f5c92e70c8c19089110746244a3cec74b0f4514f61d0835506960c8c19087870f261e742258a1d13a627244fe83ad123e076c29e8972934f0c8c19089c3075e272a33dc6250cf630ba405c32306423e04191832107520eec4e0467b8c4a1a54346835706aa0d2c16582dd132e26dc30089b50b461b944dd42f78c4a1a6c1ab835506961d1433d85e900a230bc5fd8c3305ba0b2c17b899717ca0adc22689a71ce50bde312863706ae0d5416590cd05ba265c4df87fd0c06202c4de875505ed269e21289b0885310942148bbc8fef00f498a462590ca189433486670cc203ec61587f717f62e2c247926f173e3bf477f814f032a301c99c8bf68fef269c61580fb012e024c5e1926f174a3bf477f814f032a309c3fb8e72934f30ac07d8b471716123c9378b351dfa3bfc0a78195169e4ce45a14625938a18945a5808916e918961a58357138a0b7c13889d7139e2a4c31289a701262cfc02882df06aa0d2c190844d140a198c6198bc317ca39cc77c842517260cb44e14a0586960d54226869b0d1a0c8c190872d140a39da59fc34b06ae0d541ac8b3f19f24f7259fc663237a2f0a4d3c051168e198c5a84625938a0d2c1ab82df04e2275c4e78a93169617a44e782df0d361a341aa834b06460c8404986250e5a11344d38a05857e46524d3c5e917c2160c15f89a68c4b0b7c2f4867f06961a34370862519f22f62312c9cf0c4a160c67c8bb48c4b2f24502869b06aa0654039800f01021d1c3128a090b4a1d6425289f4952709641298b3c93af2d2c049825905be0d2c1aa835704e22a4c346869f0b2247dc226869b0e5a0d644eb93dd17b22ef4382842513bd275e16f8a931df2275c61c4a938c023baa4ebc34b06ae09c434686e10d3e1a6c1aa86a10bd219fc2c880371dfe47dc39584d708be12943a38c13188a1c1450c49cf806a4c524e2ca93167e0d2c34686e10d3e0d5c19183211a06300c33586651dca30ac137859117ca16742c193f904ae0abc18489c5139e39cc1d189d69a07300c54986370cd6199416b8c2b16e2020c24b85d5240206bc0dd8ba510fe4ae45c9886b1f4a0e6a59fcb470cd62cfa549c6370d3e1a6c1ab835509322e2c028848f0bd219fc6d5889305ae1d1c0dd859d0c6a17445498b59166a153c23a8d0295270144247808b170a2d7c23d8a93271536ae02885e90d1a126433f869f1dca16441ab834b04de1b842ce847f0b49340e27590f881f703ec5b48bfb01162cfa07dcd03012203ea681cb7101122d1a67cc1951df92c6e2e285ee8a0b2c6c2828d2c99cf0a2c6554af98092019257bcaf915ed27a64f48e048beb17d48234c5b86b609aa58bc4130e8d2be658b8bbb01222f1a349c69309ad294e0178af88ab31c0c2ac8a5292ef0a1c4bb4c198f3a19fa5b7c411081e334258ec23d04d52c6e03585051c0a021c65f484d80d6213456a8fcf26d12c66369890c8a0b1414049808d18cd141668980891945101e2828406962f02340478bfe962348ec6844b0f89ea13c405a4b0d850a25da57cc25d0fbd2bde5b28b6b01322dca574c2dd01052b961b192cc95b3317c12b8d1892b333d46cb80911b1525364a6816102ba33e24a6cd4f02b236aa4a2ccf3241a3512281d13f0101090611f82410101101e4ac89450a06253218ec40706392b5656a8fcf109a380256acd0b18b6025c6874ad18112352a52ec9af0b7a2972500ce77050634ba4f4c54d0a9238022dbc59d0b4916ae27a852a8a0f16dc2d5450593d214142838ae893d32b942848af893673244633815f198d259e72d817702c633ea4b1c28f26e9257620881c6923324643b1874f12c91f7e0fe822e8b7f16fc4ae87df02e64e624aec5bf1365254e0388d1692971b3c368879e9233258c4b3875712d516ce2d993c713d216bc2e38a0a90b321644a589190b52246a4a5c5c32301216648e89610b5a257241fc7590eca2c6a2d9d3c713d22c742d98a128b6f20fc2db8ad90b6a2b5a2e0c1ad26be068a2dfc5bf0b82339c0b18cf48b83056c68145bf82e21f7a2ddc74f13fd169642c85c10b4a16fc2dd8a0c8b8317042d785b31409170650085c7161d16ae4a585ab161a170458745ab8b5e16ac588494b95aa2b442d48ad28b6f16dc2dd8b1c92932c6458b875315ed24369cf8ea316224ebc587490992122d945bd816f16dd24264848c1902d62f42484c16d02ee2efa483c40d073114ee483853b129215044a9453b8a7a14ec4a549079212241c29c890c9b63013403f4c85809a0b4c03e4c47809a01f25e6c49721e12c4e8509294847b090411e4abb891e4ba2555c03500e52a9e0228060905307dc41490ee954b4c6c43592d6954717fc3984a258c4e0b72503c5e50915263e3818f7a931b42dc09a49878bba3f6416b8bc51e4e020c3188ea90c0d1ac636f8edd0d62181a4c1c0451fb2018c03289b901e6481211ec23d003515d62ba801a8193032478e481d85be0d441b0844b04d20ba21e5c1f7071a311c1e582e51fea207213dc6f70e8508e680091990d461b0c11941cb8afe193c2f64135944a01fa001c27b026a000c11c87091df200cc86580c3033a01d413f81cb1dca) (ReplayFast.packedGroup 6 0x4f7a0cdc23702520d2c33983550ce2065c13f835706b2066c5f78b7d04c62d441478e7703be021c9ee419b825219cc338869b0d1a066c395819b046e065c13f83a706320c2c0948429032e09fc191832107e6148409486710cd61a6c34f91a2833708dc0cb827f06460c840cd831906160fd414983fe86330c94190803d0455066e11b83a7032d04a60cb869b0d1a0d5c1aa834b06b204a418c85e90cca19bc0288695185e1d143708c3317ca0a2c1448b711ce6459c851819b168e09bc5e18b93023a095c08388bb118622fc30b875b11660c0c45a4319832e40440948c2b032e0c641d3c29316cd0c660cb828d185508de808819683bf10f418c412983be30ac29e8237074e19a409481971dca022c1ffc29116d90e9e33a853d046e0ffc77283a68a7b30ac0cb827f04c63b941498b2c87ff30ac11b8b8b0892123c0cb827f06ae0d541a5835906460c84772808b05222db41ff83f316f205fc2b893ea846f30ac0cb8ee505262dc20efc19704fe098c8564197832e017411b8911185642b4488823700a2065c615866f18660d2c34686e106aa1a6c31287450d2a16dc73982b100ba14f40ef835704de2f9412b89a9135e26b430b875b132e0c0c4ce4911832e0d2c34686730dc20d5434d86250e8a16dc11b86711cee314c34a805100ba14f40ef869f08f216544888309060e0aa42c88bef0b4a095c2528f0f14221d6c5064911947a298c53084a50eb229322dbc197046e014402e853d03be18dc2db86710ce64bb462945b78b6e065c11b805d215a30aa2dbc3a1032e08dc028805d0a7a077c312869f06ae0d2c2cd85b70ce210a41378bef04ae165440589a9141e0c244d345b7832e08dc028805d0a7a077c31b8c2b0cde4bb461944298d361a3433886730e590c6634d868d06460c841fa83f303321caa11bc5e9046e0c640cb86250d3e1a6c34686a11dca000c77e85910bce46b4245851f09ad0c660cb81df00ba0c645f4853f16950c660ef8595032e08dc33985d30bd2017431286370d3e1a6c21485e70afe122c2728911133e465c23c882f10661b8c43087b50bd618643a78fe2846f065c02e81df046e2d1c29f89b117ca125c7728b70846f17a431286750e9a065c2db82fd060e0c2434a81df137a11d42ca86a106b213845c581c906322ab44f28acb14e61b3426d82368b6f26dc312869503be16dc23a8eb88b6f16dc4dec19700ba11fa4dbceeb0b6e2dc424b89b1832e01745a381df0ba618dc8cb853f105e2f943718fa5085116de775862503be17a40cb805d0c6e1a7c34d868d0b6e15fc2c8803d275209442f3848b09ca244c4cfc5d3165a125c8b88a309227465c2ca8479224924465ac8b85092e20da2dbc34b0d1a065c33986e10c4a1a5402e835706424adc13789110b6e4fe45f9491194b626b42d38a608b6f065c02e835706960c8495b826f06aa1a6c31286730e8a297439c81de8a7b2d1c3388b50885300f43fb830725b50e9e0458b8083bf189461f41978c4a30fc1aa862506ae14f41aa862506ae24441a58355032e077c33689bd08a61a6c31287450d2a300c1ab8271074e2a4c2db8473136201d493982dd136e180c214891291cb023447245b79806065c0ef834b06ae09c41d38a930cda1a3437086250d2a16dc30089a9135a16bc4cf45b78d3e0d5c2db49bd832e18941ab8355137a2ba42538f8b0d1a1a84190832703ba07844df80db09ae117a4dfc35706aa14f24dec62506ae0d54488847318064d4c5a543a7874e4c524dbd35316b125ce7878a190eaa1d9c3b68b0883bf300c4b981df16fa21940448b5091cb024c59641df86aa18941ab82dd1ef225cc6018083035e077c4db88e5137a26fc0448b4e937f13a40b083550c4a0d5c16e8f79180626fc8728b54937f022460149bd936e0d54312835705ba3de45968b8116f213a441b49b7892e124c5bc48e58c4a300c4b9835506ae0b747bc808311ca26c64d88b2d01262d8a4d8c089011a2ce2472c35706aa0d2c1ac81bb1361077e1aa862506ae0b740cb80831ef21a6c34f85e712e6300c31b8359091613d40e38f8b11ca077a4d8cb3501124faa472c4730baa125c59688e51701077e4b983550c4a0d5c16e80830d361a7c2f3848b136213d41ac81c70102003c7bc8c030c6e0d2c1928321064e26dc0ef80db0cee09c43c983ff058608ac5178a9317c235ec4ddc583269526de4db83ff0ced26de1918321058624e45a1808916d926d695c87c293630d5427a8359038e06bc1918321033214840c981db058646545b68ba31722125c43f49738c4a1a7c34d835706aa0d6416e85e70102020c245800f00e604ec4b98f67038d25ce1aa862506ae0b740418081001e01cc09d869b0d4213ea4a4c9a713bd244e19183211362272c4ec89c313c2277c30b83af183920fe41f894892230b747bc467b905a465a29ec00f05ba02021d3c60127510bde3a7875314ed065e0cb8357069609ac96f8270832f189448982f7032e09644328b4685ef18944898bfa832f189431b832306420bdc33d8c0f17f62e2c028848f0ba6065c72d83ff0882301c1d383f70e022c6a1d3ce5b00a22e2c0ca817f03222da45cf8b8d20064c6c3e141978cf62fec02885e905ee1a6c34683a1074e24440cb8c070e661c2429e419797f601442f48b8b032e0b0a33dc6250cf6244e02885e90cf1)) (q (ReplayFast.packedGroup 6 0x28de1fa91951cb528d652e8a370e9e28d252ec75b0eaa29aa52dca6f14721d9c53643d9807613441ec4a3d86ea0df41184a318cda2222517c5d5051a17b235bc2810d6d283e3798f6e941b0d6c1a68270940b45640dd801500f927961cf83f693c72144409911f0a21275e7b3842b204e273e00782fd0101263e24987031eb2263a280c5011ce627044e145018a02270e02e8cc48a03270c73c804108f2275c73b89cf1c6e3b94699849721e2139431c801f232e20bc37187c524223c7c043814f0e021404705924b1ce9275e4e78e371dca34cc60a8c130ce23b4482a82ad0b1a182430785e121fe40d404385631c15273e4e18e790a7e39dc82c8ed11a66021c7058563025a39ea4e1c66b138615c416b925f1ec212ac6998e77010611cc007803f00063b9403a807303ba363c71b827f1c16008412b8583020e3b124e1c5710cd6457c66289c31c6e305460982d70956020c4e780871c15273e7b0804b05ae44ec0f189c584b60c524e1ce77092e007c12b82a50b06021c2558e0b0ac6157c73d83c525ed27060458d33012e3bac72d9059055639dc92a8e36937f189494849bda1fe4172134c37d047e09a24dbcad5109a34a404a8c5e936324d405e88ac8a7b14f458849a7824e46b24cfc6c3206d26763338888932f26e40e34987a0ba4722488c4c9263d23ae379919e91cb28fc7e289e69167198c31848a7891a3e8425147458b2a1ade16591e48223165416581108d5f220c765469b81de048234ac5d505223efa346c43f0f411896292851f1f2d0ae616b8fd91ec2020c025909f0571185e7758db31df916de26792608aef3d84041804b038e107c31986310aee16722b8c671130e3b4229ec293276d0c46040804b06224b7412d4429921e0154453410981da15b42b281c909fa04221c0c3810dc10ffe2098fc0874f106c985433386663ca44f1437b82720e5a07fc6b706f60d1207cc0ff01f10c6613d889b0c150b3e25e906084c73bac9898efc846f06848e241df8bb62102096c64125d90476601805d023904a60dd8892823b300c02d869f0d360d5c1aa834b02520b5c08e8f61001e167431987471eea1124802831304de087c7f7411d825a0472094cc03023a04a4096c237169504a60968c03023a077c2f4805102522d1c6178c27032f4fec8cb4129825211cc08e81971eae00fc61f8f3b105e23ac61b41df980604a4239812d023a077c0cb8f57007e30dc24a84e7187243c461f41df88e630ac24b8263074e0b3c9cb85d30c9e125c0ef42cf89ca13a41678318874f022c5a7431981162cd2167c323064e4e6a131cc2709ce098a094c695023a016c2548129215a30ac1678b47185e11e42ca863915ad0b3e34a805b0c9e11d456b808b0b2a2d52131cb4724b230ba094c69500b61a341ab834b04de04a2096cc031696047402d812d085608de0438bc8825b2d2c0458c20823b04b408e8b74832f11f41ab834b007a116c1378196823b1a343508037023a41640018ee500e608dc131852509ad098e02d84aa846f1a7c3468be2823b00dc34d868d06460c8408e905921463bfc7728ef900e630ac7398c270e662f945c9817d0e120cb45d2838d1509047601b8bc300ba3bac0388b471dca432c039827f055e30bc5f28c2b029e39cc44981f7004606bc08e8ba5071a450c40088030fae1fa47c6900717260674613411d9ce630ac5a38bc30d361a341a5835906422f040c18c270e662e4c08e8709020e0cb446a412d825a00dc5ba412d80a22e2c11b805d1eae00fc1318b67165a11dc1678b79025a2d7c0dd88930a92139c5c0830b8c7a2aea096c05d165a008c5c58051091e0c8419384e9051a17540fb8277202e21043d88b5d100e213c8a1838d025a2db42a4819121261432167c23704c62d9c7ab803f17160d5c1aa834b06b20c84193919302962d749f580a500ba2cb40118051091e443a131cf57007e2e2c02e8051091e0d5c1aa834b06b23bac9378f671df2428c039827f029e098c16783a704a20c2c60b931d17550c2e0a78b8b214649bc1858023063201442478ba317120cb42ea81f724921fc410442cf8d361a3402885e90e66016c19082cf06160c645d18b89065a1c2454a42cf80b60d5c1aa834b06b20c8c1908bed182e2e5c1678baa874f01445c5863d0ca60e9c18c8c4d200a312a18cc31906150e9e5d7900517610c662748051091e09dc8e38b90861701442478be126722e72131cb31166a2d3c13b8b3c846f3b945ba41df8a9243e20cdd12b23162b220cbc05b0d3e1a341ab834b0dca167448641298dca16ca02dc05b0252066c0cb827f0d5e40ca02dc19b0252065c02d82931815016e0cd806b032e0a7c02d419b8336077c1318129032e09fc1ab834b050e2da411b8bdc84c704a40cb827f06ae0d2c5f78b7d046f0c64824827083bf066c0cb8263050608dc0ef8b6c84c704a45b48ef517b908de0cd81df17a62d9a0efcef517d1066e0948197033617a4028823703be0a045fd42378252065c140828917ed077e0cd8237237a077a11bc129032e0a045b441df83360d543318129032e09fc1ab82dd0102077c007807516c5077e0cd866302520d5c1aa819704fe0b747bc8081001e01d44728b68833704a40cb819b0502302a0cdc28d032d04a60cb81290ce208dc0cd81df051a2df20efc197025219c40cd8205054a) (ReplayFast.packedGroup 6 0x190c22a4237a19a30546f941cb811608dc0e5895324aa34224a9c499009e072c56a808b12a63d840078b65046e11dc5c5864f0df6344c4c3c47f1ff6118422f858914c51bee2ea845488df4bd46e141cb8396495411b41cb88de08dc37d8987112606bc7b0800f091e2e2c557819d22c6433c772807500e635a42808db5176e09fc0a780a5071a175409787eb10e618940e591ac955f11bc11b848f1dca3bac77e8df9055e053c2ea8f5b0a01261e0208ee51bfa008c14681f7006e3bac77e82af029e38444c38e27033a433c56f8d76930f17542478f5a8b2711fc948446f812e380a11bc08b08ee013c24c823715aa34544a98bc51fb20b5c33285dd1e4e020c875841f130e19942374237812e01042c98bbb033a08dc7b08ee5001e432c6ba8dfb00422aba11bc19d1c0e2ee46b582371da6008c12b8e5b24ca1394144832d1b6a07dc104838d02b646fc3f84bbb8b2612645dd8f611126003c8658e2510da3b946fd802303ee095c7758efd04fe0abc73b8d7b030604ec6ba848b09ce0cb42e882090ff71fec4204bbb8b26025c0278b8b09322eec7038bb918563b4c01b8eeb1dfa49cc13f8e5b1af613dc27c90c71fdd35ee0278d6d9b6a069c6afd23d07361fc42bf80a68b27357c04b804108ee013c24c8e091772095c2ca92470c8620cc3da83cf0b9511be5e282d71a26164c875873708dd357e37d90591c551eb62ed87ac979f37f477a8e2a9773381c77a8df0937f11fc4df46d38da64e2256fcdb5071a2f3a557c893033a458c93281af1aea39dc6da93b903ee056c052903c8f03104c3c0912c953f13c426491b293831634307486d891a123c71248118cae192c71547ef82ee20422f7c709091e21b42f7420d8be22ee4106479f8d1613ea37dc49900e1128602e8071194d12760bd9132868b1b0c1bb8344888b090c793431d8a8e19bc38f894b0bd2014416f858d0b0a162c7e8852b09a2132422b90ff218e484c1a384a1093a2a346038adf07760ebc5578a9f088a1bec372879e849b2704662422186ee088494a4179825605e43f7831c848f091c126801a9a433f0497187469a1b0094539806e949b125c9214a4b949a292c2d389a49a0711043d44cf58b2a3a72674cce91cde191474e4ce98ca218e47384c5b86a23e72629ce1f020e3682626c35306be1132625cfcb1ce531161be8b69043e316a61fc38d1b8d30e61f88d5a986f0d8c16e440d8dea10341eb839898674b241448d22985f16547354c2b9c0a025465f4c278d9e1b443d04c1d86a20d84138437386e61b1a60bd19b01012f860148be097bb0a9c5ee4a45948a3e8a512c41d144930561419136967b066459e469589261a52609c2b1242d303e3678b18981711e49a94a45a49a129a1dfc3bf14892f663af8bd8976300945d84c078a02396a510c47d14412fee3c483fe97ef45ec76b4bf3851a40ba029c00100a52fbe08b935097db00949b64be989ce49025f0c2a124552f76012937c904312544104bd98c6e45925e9c4951db52f063219348976b07240384bb1854e4dfa5d7c49325f52eae0118f8c841f0a54107414b82963fca1e8c40d06ea0f442264ba381d60cca20cc4191e5d2e7e1a78eee973b125476c851087971b0c1a342e780160822112c38d03ee0f2c17782e7041248b43f84215851a4bda085c215044a006a076c0ed06e6042c36349418aa2153473f493d99fe33c40ae8d3c877325041d183bb12790c362a28e7b0772249c9e7830c972f12cc26b4b9189ea3b4a459c5dd11652e363368f728d5b1964736440f8d5a103c0b5816f02ce33d25c4c0891cc129561258f270c5929465c48b8d14aa1d5c5284b8d8eba1dbc5364b8994ca29a43ac8a4e970b0d6c2ce8f3494730fc451c4b8189264a4440484bd0afe3d64289423f870608fa51cc52920691ad60698ea48d5b35b42078ce902ea344a207c40f1b2228e469a440f9ada34321e3ce6900ba335a1b5c411081e020a198c36b01721ab41e3833084d30bfc13446b38d6a1acc22e4b7d8c0a3f5a5bcc529101d01661c180ef00b2048a5b8c1e51ef92db6379872c96d30df4182844a902f3d9430747ef8fde205a5b3c5d521f1298635a8380928b25145398a60961b42640424a5b86ea0f7c226424b8c5a092c3184a3982d205bc6774a358af2006a36dc977161a1b6c6904923875e248a510c03108bd217651082e71471151651a8a5a88df152427382d708de47cc2a2446f90ba20c4237803f1ec12d8e2ee91791fa23b4a5afc721067a0adc8e943a7892a1c0c32685d50b8a3c7a11fc23f074d2d7615b860e96b31bcc395488d91323c0c7fd888c96ab13449b34b4f89e61bcc2984a9596022c0c3b38ab294e729cc0ac8a95191d2cfe3d1912303e12cf62b0922896731b8c78f4b1b8d6a47ea54acb1b02b22a546e94b1b80ba2c6a59acedf0f452cc676e926308c92c6e0ac80911b912c4639087a8955b21e47f54a9582e62a540ac81651b6a29cc9278c90952b29cc0b281591b6a323c23e8f8a904f167c41393b094e705940ac8db514e62a545568ddf085618dc0448dc9243a4a5c6f08de30ba62b2e39c8abb8b2a18548cb4aad8abe3b440448dc8952b022c0ac8dd2950b46ec9554a778e521c8c33b4a7382b205cc6ee4a6f96122c2c3b38ab894c73f447ca4a619b3e05846af4a5d869a0d440ee8139038d))) (q (q (ReplayFast.packedGroup 6 0x36de200848a8fab1f543f98db69edb008c6c7479f8de61e7c3974f5da192122a7add3051cb5247648e8e729eb33b4c2ee8f591f82295248ecca5266a38022bcc2310af2243248dc91b122e16d448e4f2f9e5e32ec1298cae9eb346b430386bb1e8b1bcc3974f35a72a006c25c80b49e5f096412b8e2e9e53096456c4d1b8bba09fc79486631d9e44bc52a8f1105020a0c9508d1a9e530a0468e4f1ba54e46b2788c35b1e4e3cd2366c03d20aa177481c86cc930f00f44c34f0f85ae2812784c5dd056e3ad2781cc7702ee31f211cc58d047126ce647816113653bde0b08c8e847f07c40fa823f062509261248b0c9ddf0cf40c8917681af035c1184b5da142038a589c0a916251d0682a84d5008a17742c6802f0de61cbc88686610e8207fc9b28eb521d2033411846cd89ae12c47694395822a4b8211cc72916b9063627a803d055206349d187350292162400c80b3072a08e2364c5dd0cc218b22a1c6c90d9a150a684c6611a113b8e5bb8b75210e319276dcb6b210e317a76ccc6916fe421a76bc4e9268d3af626490549d7300448d34eab8bbe4c8a754c233183a29fa752c5db25e512d625a84dc9d4701746354e9d80ba32da71dc05d19a938de38f8561259e252c880860a9c53017466c4e278ac24dca269c58b0b0a134a712c41f05b53536247848d1a993846158915a9c1b13448c84e09857a1822386c70d0f41381e2a78cda9c0b1b0c26b4dfb838233426fcd309195537ce0bb93be848f091c2ce4df183423f7235bc5950d6d370e2ca86289b8339bc77a8e3299eb3a7467a86289b771ebc24291da9b6713a43f290d91b6536e62ab812e9b6f00a40ba8295065a0b9c14a832d20351b0636091ac9b6745f473b4dab805649cc8694d9180ba31ca6c7c15b014a07dc1c687ab0fce3daa6bdc38d237d35d65b78fc89ae704549a68fe09ad71c2473d47ad82c61eb26b4c10719e5345602e82629a2701746584d098bba4172654d2f11ec132960e58e6d084e396a651c07119b12da65b78b68993b01747ee93172091326e16b86d299331c247b64be781562f9c85240c7a35a031c7a24c71859643525eac0711d392f3e0838d9e82334c3c1b3811926ad072e21192b4825f072c85a812e89ff175427f446f854a11ba4dec457137913fe1498491004e0404237886b10ea1ec43e684ff241d2cee02289b900fe2cec7da860d177f1bcc27d412f825e02447014bb98baa4c247bb846e96cb107c690412f825e34424dfc5491c5121b67cd80608c530a0c16585db20c512860488e5a88df123c3278eaa84f3501c6e142758baa0a24237423789ce229a0fcc657053a1c245c0400b89d2002c80a412f83961264097805d09423d84007803f219632940fc8ca3033a458c8678ee500ea31c464e8db5193209fc1c680a503ee00a45cd41f9839604bc02e849909423d8400790cb194a08dc0fc8c9c846f1754247870909ce1524924884f1f6e1442097cb8b046e3bac77e827f137e3da47bc81af059209d40ce90d1154a098c097848f1b6a0b240d7814f04fe3e142758db4825f3fec6da81a1029e2f549dc8d750c4a02948d6812f0b121fac7e888050916174413c4275937e3de41648f69035e3bf40a78eeb04fe00dc13a886924e647dc0c4886d1b6a2d943148e0496cb13a47c28e1e8c5337e47128d730052094c87a4275846e26fc0228f791ed23bac77e803704ea221c09d8137057e122c00d821d0c52188410b806108ca482c4864275846e26fc86b8eeb1dfa3f645c58db5034e09d443682bf16762f445ea9307177d2cee02290e9217509d611b89bf1dd609fc77e814f1ed206bc7bc82c91b6a3bd476984e516ca2cec1c690070fd6201413a81f71bed2cee77a8efd034e435c7b48fd917162efc59d90ba96cb38346fc838d03ee118a59dc26b06a2071a4dfcefd046e072c5c58499167626fc0e58eeb04fe3bf401b8ca3091a2d9493991f710d206246528c9918e236d42ea81f704ee13a401f8ebd20292d960e58ca3091a08dc64d8c9d16ca2ee465286570baa171434a4bb9830631c42468eeb16763bf40a7827f006e2e2c77a8ed31932139427b84f903ee00a419690c70a9211842328473097a229c28682f31c7621525b2c1cb193a328c24682371dd6326c77e814f04fe36d41c6923d260e20646528ef523be177464c8ca90cc21d04786826d0cba094c4e84aaf9da613c427990c706512a9686890d7008a00ac7b48fd91dea071c1a880f322d9221e7b48ed302763f72231c88704e9105e27385490a2108de11b8efd029e00dc2478463219e06846da864f154a105c7014aa5a63a3842231cefd029e3bac2318e091c0a2a946da818917d2396a552c27f091e4c1c5528e5b056a160c6f844639022195c77e814f1dd609fc01b848f1c4e1754273854908aa492423984629023195c20bc28708ea044211bc0371dfa08dc70388111c56105c86781a116ca36d220bcd091c4908de77e814f1dd609fc01b9273046e38245dc8e5b155e06748678d6b1b6a02941c693f510564aba11bc03724e63bd477e814f1dd609fc689819d219e36d45e7864b082e08da5e7cbcf1c2208946bb4d139c42192c77a8eeb04fe1d146fc8d0988ea2eea112c029065a08925ddc5db08a92ede0ad822496cb39dc60a84178ffe165443c841695bf1f543f9901a955f176c702847512a7) (ReplayFast.packedGroup 6 0x30948434105801a013c77a810501223b8a201c4e702ea229a082c00d0bd201448258c05210d03ee0ad8224801b3ed47ec913b0bba122c30691bd001a0644082826d073603ec2c28f2702b23a9c44b8439066e0e2406f910d24c61be436441599336318c5db8b40820b18340068191007617742458fb51fb23fdc02292c51ee204542698f8104d60ddc1be81f501be1c542b284572305003630691bd02b234ec0ac85dd091618343ec91bd0c223ed4272913b1fb203ec4cd8a851d4e0da40068fd708723cbc13683a1039217a45398fe309e213cc39481991a12431c48f89152392245c3558403124100367978cbb1a5238bc5fc8bfd1b0e371c020802114e60a2c23c81f7014a1ebc3cc87b3001a1ba440287bd106a1fa4241805723723cfc8109117020a102a4cdcb7317fe02245a441599f6a18348de85dd09161f64676899b02b231be04b809118c905668de85dd091613940ac8c5f811634aa0accc8918be32ac0ac80a509220a2c7f0499b9f6a18348de80fb0bba2e440dd817f010601fc1648015028a0e2c542899b18c7025c0488b2e9337266c5dbc08b16d52a160dd807f001e27367ae8fee9337317c65f8cab0516400c0fb92228fb33f6489d8ff7008a3da44328031037e3cd40cc8b0f0036080c47c869123423a9c75985b7217118367da913b0c1a3be415e89cd1e1a2a1473987d904da3cbc5db828313363ecc0448fbe976f39cc15e8d291c5e371c1458bb6950b183477c8fb5150a396c56ac0911a652a1689d860d139a3c347da8ef9057a177424587d904da2a1404b808b1e52346467d8289176d2a1613685e900a20af42728a8515aa024462e8c59052a094c5dbc38d13352b566558c8918be32fc4b381f7071a0a2424891e9237e1f0a4e6c17b26c63e523eccfb50c1a3be415e803b0bba122c7ec913b1fee01147b492c509a63c347c0826b06ee0df43798939230a46540ee82eb077e0e9455b460d9f6a3f6489d860d04da2b549378eeb1e1a09fc6318e731e5e2edc23c87d9139a36f23eccfb51fb2183456a926f1dd609fc6318e73176e010423c8f2f22763c341368c6f24de1f62637d26f139a35725dbcbb718f1318e7da8c63012e38c4631825718c63ed404b8e5b08ee2b5489d926f1e1a3f643068c6f008249bc6dd8dc898df3ed472d926f04da35644e6c38d08fe2732631cad51dfa053c89d926f1e1a3bac77f8fb51fb2183413685dd091613946318e5b1eb6331c23a865d18de39ec7ac85550c0249744534c6f8cc211fc4f34c638bd20144775827f1dfa053c77f803724de09b42ee848b18c632c46378225191d31be63e8c6f04a6197491e838d13a2206433091df1905318e9378fd918ea32ac5a08c891b764b5401f83511e692b567da8fd90c1a03ec7988e7315aa2e446318041041e02247eb8cff1b763472631cc63197632bc63c8297176d2b567978e731f7a2b5471780891a392b567398f2f1f7a2b5402082bd01f609b42ee848b00463eec0448d1b1fae2dcc1968dbb13323d1467f4fbb9ce634a46c3828b1f753ef66318cbb195e31e466782971f7a3eee19681f7243e400a798cfd90c1a177424584e5227633b480a8f3117223eec5428041012e022c0108d191b1e33ea542d015057a09b454280911ede31641c68c5d0512266a542d015057a2d046448c5f150a057c2908ff4a02b396c04b809118c13cc67ec860d19da0af413685dd091613947988041012e022c0108b6b1a322b641968d8f051233ec4cc8f45a1920d1c35e92aa9e633cc462e809119553cc667682bd04da3d1479881ab202a024414a8f6f121d405680a8c5e9e8b177424581bb09f213dc03f800f1e8a431c5978091168118362ee848b1fee01147b48031037e3cd4587801b11f2468428e8fdf0c193ed67ec85dd178a224c7da859d037636da819d04d25a109e645388550ff207dc144832d005209e2817c3470d86162c8d047d99b76374a107ce2f1b0e36ec6e340c580520cb410787d90189406e246870723d62e2280bd25109ba13c42984d099a1246ec59e4b898aaa1964251460d857a183256acb891a7926de01b9272909b213456a89b7012602646314ced99da025c0488c56976f32bc0148bb6a02b022c2488c89195632fc052828b09d23f867f086e89feb396c0459073268a3222676cc75011633b27f9c75b12c9089614082249fc702247de8285195e3234667900303ee029424a84e90f861e647f0d26710c53f5e63c808919e10b9e17380c49f9f02640974fcb9b2e21fc6ea4dbb805207dc1c682891b1e02946dd4fc994e645025dbc32d19762edc6464fbf871a33fa784c03b1e113ef601380251af93ed633282d7178a3f6489d90eb1e4e34248e44fa5868e1b0c39285309f472d245a38aae954b3f7c5524fa194e6057c6ae44d390ca132c962835304d5132e01881150326132c268889909ba134a5c9cb9517261a8a7cecc2518421a8a7cbc2b71dde006450f4f95837612727bbc1951ce5102e20582d09e8b177481c86090c1a19847a24bf78c022fda366c2b70d993c26886846497ef219402280311da616147ca8bf71eed1d062ee91791da603942c690551e1211fc30384b110ca1aec3a084d69f2b1774769886522f2295437c90c909f53e361b0834f009202d489f4f8189f64e547bbc4b900353dbe794825318b902b605680ab09f5)) (q (ReplayFast.packedGroup 6 0x48dc5618b9f14f91876165861c94fb0b7c16591b514f9228e42888a2955b19242ed82cb20ea2ab255ac4e709d63752557d0cd1a3d2a963a4923722712a8618c8a6895371d2491b8dfa9533332c64a80fb19012a5604b8c6a95172dbc22642d39c220b5416984c71d4d014e196828909d6363c1c6815b1ed61fac02987e695073cac53749cd94fa4cbc538461d8bb6187486649bf960a4cbc55948838e9a1ca49098199056210f4968827b1e5a066a30ec8830c390ede5348317076e2b0a4c5c02705424f0a1dbc3b706de2a5a4bec5db17d925664ed897d142d043e08789be8f7b0ac421e860f0632182c2c5819b0bc21b84796834d0f7924ee3a78a668a132c0c547894f15ce142405f89588de3415475a86f1206924d6582898b0a822bb23cfc79f09150ec62919054875b0ec44948a27075a28b21d8c93507860ec4541493592760eac49a490b915a242c4a38ba312690e1e4e68f2b070d273601786051eca3ce479689cc950f2994542c75b14652a062ef859a8d93306c3648a810ee61d845934a818d92306c5618759157d29ee0bf814894f31ca483c904292c325843ac896494eb152c7444a6f85d615943644a1992c23fcc49f49e994ea0b944fc4917922e25824e6cfad267d270615689c0937f190432d8e6493671984245499b8e921d0c1a686870dc1265e931905492ef12345c4496d80d626ca385c70b1e05091e018824692af1914988495580ba49c24a6c493193124be4978d148fdf124c3f7493789264c1a498c3a118651d161828c4482230a1c088428185021d123aec7690eb91d063b58740925f459c5524923892a37ca490c4931dad247e1468bb892330d5c48c491da5be421a48dc4911a99161e2c38eaa8ccf199c3138b6501050c361fe830c903b0d7440e463f8bd225da088c63f02211d163228744907f151c41f491986c22b9248bc6d71231216e146885a922b079c033490f8d121a5c397488786a60d8c1384387805e3cb479c9095070e0182066ceb9019a3812362ceb90d8a1e669b290b28423011403f89b9005e0d441b280f3205208447f24789884a1e22355c381110d028e051854f121d08a658087991605086619a8219045240aa051c6ab0146386a487c5530a963852443cf65062d207e4a6881e828f06ec0a3481f9a0e29cc6b347d9a65627a23aacb0516061d5455947bd887a40ca3d9c9391cb51c66017844b1efa4ab232fc7190cbd1ebe49c8e7285e3243c49482f1124d1e663a78b048f2b00bc132837900c11b363668e728f132a6c54483af15811dd654a8775160e1dc455b47758ed61da43b18ab48ebb1dd43ae8ac88e831d443b48ab887730ee44978937075224c217bca7905ee29ea2ddca190b7627ea38cc2eb07750b6e0e282da8e2b29bc8608b070eaa2ad2354c8cb144e299452386a901d91c3638687190f410eee1dd881f15410eee38a83bb075e2a6238aca8107522a1a32fc65f1ce51ba620f841b0c611ab673d86e90d5a353a374c17702be37a232fc7a91cb639ec32f854f15291b363668d3d02ea33c2366c17702e2365a1d9c3b31256248c49246c998363c2c580875b15651ab60b18d06877f246c1df85c312a90efe4b085b912ad0e961d29195077e2a2c1d58a9c833744ac0cd8f0517b21d8c56343a588420e948ca46ab8aa226fa332c7950f1229548c146618dfe0e622aace6d0aaa399a029c7f90fae014a20bc48d082d183644b80de8a17454c30344d38f120ba2231c6f30c0d102e274816320350b9e047812e857702540974279808a01747ec840b0287265c03f410f8cba1ab207bc32d02e20b9a006c5dd001a043c77a80f7109a0b7c33282ad05ae04748bc831081ef01144dc807f001a043c77a805d15ee4b7c017905502862e447fd8a63038e03dc9b2414384f21774245810f20aa12c42c6804500fe003477a805d15ee4b7c7ec874116761984366840f035a049c26b891d206a114473981430d863f9a13cc10f001a3bd402e822589a604ba107c08f1a55043e087800d0a16213476982791dfa3bac0a782bb1ce6118c5c8819d06523e8c27984f10b161614300804116c62e4c1078be5044a2e92231c279021e0034285884d1dd60aec739827f1dfa053c76984e50bba1aac3648093195e07dc306808100fe0b240d7813b191a3ecc231460d8a1609e42ee800d021e21343558f2f0d92024c77582bb1ce63bf4136804b0c1a32340d38fb3073616143008b85038e3c340da896c8c1b2d245a3860c8d933bac15d8e7304fe3bf46fa8e15193e35b45e18bc70c191aae77582bb1ce609fc77e8e2f1cc232ec35581a71abe371a355cbff1806183601b89cc8a17142c824804500fe3f740878aa5001a221c6d5802b0d55142e08782790a16397c0468d3a8a1700347098279801a04bc04c8095021e1834655800d109a3b4c272812f0132025423a8b410bd201442ee8efd1dd62abc0a782bb197e396c2ab901b1cda198413c81830736322452a8737256606d49f34279997e123472d814f09ca2d042f4805118ea069c86491ad0a1612f413c460d821e0034306888700562a947ee90491b56011403f86ab9fb22fdc7cc8b99272a006a306c00d025e043c269c08f013234aa205c04513720d44079826b1fc9043e7ec805d178a3d84793800f1fdd041601c833d0322043c8ba400d801a410c006810525be) (ReplayFast.packedGroup 6 0x262a075c0b90e9a0034075810f02f20e0439c815911361ca438987251ce60c3c1038305209209ea187c1590e5239cc392800d0e9a226c087860511320c3c1a38a971c7e0cb46ca430f82b21ca4006874d1136043c4cb86c91cbe10844e6430594d2397c14d8d3a84f709b47978a16840f3af475a85df1f390566006874d021e16f40ac874904f61d0c4cd86f906b60d34303852b0b1a414422b826b0b6505e6006874d01d6043c1c0873905d616f2075c0b90e9a003482c80eb07021ce4187889b0e521c940bc855306620ab43028899068e190454b8b151c7e081c50b8f2b060a1b22198c1790e5239cc392800d0e9a226c198878f14a20e1c91f8641152e0f0c1d58961155210c470943878e4a0b7c08e8a79178e0522187c3810e724164075874d001a0e1c355874d02b21da43ae876f061e2caa1c3c00d0c82191a1c0c0b90633003474142d3804e2082075c74d05d603ac39c8179801a19042de40eb81721d340068d411d1229d40bc831901d60cc43c78a5105a62d1c70c42d3801a30c41698e45087a4eea198c74d10561b22169c2df023a1d3416986f082f3125400682b1055a39cc4c58e448293163475e907e81d7183c2c5874d063203ac0a48381045103ae307858b0e9a0c64075874107020eda0acc74d16521db43b28ac3061e2c9a075c74d0632183c3a08b0b0b161d8c1c08b08817746dc95f40b98e9a0cc42b68331001a1d34075889b098602ec05c873902b200c41c38a870a4e148c4b291a10c0a2a840228179158607ac7a18a8a82f30bb41de8e5a82b302ec26180eb066202e439c874d001a226c23f917315c102e60e4874d02b2003444d85e900a21b840188387150e149c2918b3120aa4684302817903c607ac626923f09960ed46a4806d0122232c51380b91b190ed6494890b128e26c41458cf282f326fc0bc8a18870f1ca42b24331801a1d34075889b01760cc401b8eeb1dfa49cc30284650a5240d493186c908a23be44d34331801a153c26185bd0e721d34075889b017617a402886e10f7a0cc41c392390d92313491f8a8f076a132c38983d10822132487f90c71c11104601891a120de117a1e8c1e50a5223bc57380bd1b450ed65cf92391602226c79b890f0b362bec26e8935082211341be85b113f10e1e006874d11360e1c0228a7d0d910cc63a687270dbe1b241f483e7129e293c0bcc06d1a9105660ac86051dd5056601b84650a461592075c4c30176153c2848739001a16f43a6856d001a16f40ac874d0392196427e87550a324cbc0f181e903d62ca44828965132a03ac1988a9707a22aa41da86eb094205e232cc00d150e16f20acc9b70e9a15b42f480510eaa146421c842f03c61ee40ac86588a331d340068aa50335142626180bb0a9e1d3400685090a3211442b681488a33153c05d84c30a121d3400685191dfe15941d645198e9a00343708031075a2a1c28c87dd03d62a2c0228f4290db0af430747dd8e9a003454d819a8a13003428489b70f7b04bc04780991a6114263a6800d237a142454385190dc21ee48ce819a8f7300c4006842f03c607ac668804510d91b86370809115291b869b78d308cb336c47534509a37a1d3400685bd0292191c39b8439085e08a444186e114b629841f2858b1f321422323c74d160616f40a4874f061e2c02261c0bb0e9a003408740bb8176153c3a6800d0cb2130c39c856d0b79130e05d800d20b22a0a206ca670e9e29921dbc7510eae2c1a187ca610702162c95f412b8b16181a05dc12b0c8e1ce40e4830f0a9e1d3400685bd0f7a226c48b84fd14f2149c291896515d60edc0f181eb247e26544828a97226202ec3ee87b909850ede20683b70a01245e09587390c8e00343a6854f0aca16f23dec74d001a1ef4355d32f0632266c15686aa8f7b07245948a870eaa066c22181e303d207ac4ca8917120a03ac1988a970f7a183c3038899055a12247d247bd8b1a4a523aac74d24c63b748d0847f08b916f63a68b05265e226c498440d8bfe49aa029c02300a504ae32c830f0a9e1d34006812b081a226c2ff85bd24d62a1a2dec5ff0c0a1d3457a86b116021b2418285bd13f110362a7830f0cb204ac156874d001a0eb420685190d56078c182805d190a167c23f85b28d571d34006819b0e9248dc1ad834d062a01741374519a4c61ac459893bd001e077403f440d801a153c32c8a87075b1d340a4932f1dda08a20a4c74d0ea904ae82c874d001a1aac49d8a49150e1c9428c85270dbe1ef449489bf03c648fc206897b029228b41d6812a950f1d342b2412b82563742524c74d001a4164355893b0f7a293a49dca790de11aae3a6860f0b1a162c35587bd14ca24ec55047558eaa24c64cd87748f7b24c49648d388e831d045248ab6861f153c3a6800d056219643de8a870e7215b41874a878f7a0ac40068eeb15072a0c047808b00ba329a541caed1a2d220e1c08f390b16183a3dec43d05620c5c00688830e9a0c6454187bc937f1d345438aa090573cac18b47898e9a1924561874920a609ec3c44817a56620ac5d4430f8e9a26fc5828421113648dc3ba8817061d2d26145914a968f021c02e8cd2967715b42288ca515652bb604a8ea295cb057c147838d12c601bc16487cb0f8633444028eb1035e4f123c4c89b069a1e2486d86069573011453ed33f1515273616f82cb139a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33e472d87091dfa053c775827f093e1524247851110a621243279128893f11cc24f8b808dd724dc6e3420f808e34ac10782e708d9083e023820f1a55197e01d8bee841f083c2368047011632f2107c46d008e39b410780d11cce00c432f85490d6b139c35086ab9cd60c2e23a830a8d43301448e465f8a92142423985b28cbb110493c81bb258a01140c88fd9058209ac040833723a60fcc38892308b6704047184535832207d2236c0471cbd083e0238e6d1cbe11b410744d99c0632f40838d88841f083c097446d9cbe11b426c8d2b0302022c6448e5b02be13ac24791c689b311b42b08e5f1a56047426c848f05263014446891d1fee36247358dc90ba62fb226cc293058e136451d82c70526123c72d8e310c9e160c5278a4714b214d422b9113271a37220f7c0311132429c268818701562d720c0c561107a06040dd915903de07c42238f1c898700949bd446d88da130c1738d0b1cb634b48e1884f09ce123c86e44c39cb639842188e0107d3139c1f491c288db397c6958e5b0116106465f80f58c9e11d407a4419891e193c23a80f51fee4e3c6e543e9a1ba213a1cec63922090dce23c846c8487213c49040f58e1205dc07a40bd858210641fc40498ca2130a023c0bd008e012435481f8809302f47e780bd008e012412183c100d302648fb812f1cee01a423a865d06e6312448e8cf486e7139c77e814f23ee3bac0188659043e0114030851903ce4d02121c047017a07e60488d468093011c05e81f90d5201220fcc243008e02f432e81f906e6461c32e8037013204bc67c8e77012e337463f8cb508ea1f5411341f983f20dce77c8fce83f3026409791d524de07e4246809718fe324c23a80a51b66089e422912883f33bac13f837319b901a62a48e9080cf0fa40a240498122025c6344047817a16cc0fc80471fbe3f3a023c0bd1f9e16cc05e81f907823f3c01b848f0cae3bf477c90c323aa053c77586ab0dd615fc2c78227043e1ad442284a308e64a440348065122a019c093869309ae1b94024804713d20794187839d0d42197c97e83668dd73be48d68693123a430c8ea8efd029e1aac32b848f101211cc25188450dc6475432b86eb0d2a204474946eb902239e2349c6850d251ad6371848f0cae227a355c48f0a9239d498e8ddc83f316cc05e81f90d533bfc7e741f98b6602f40fc8099078204ba0fccfcf091e475404b8efd029e05f432384e708fe07e46624659901246b425e8473114d191e648931d198d16ce05e8fcf048602f42d980910c1e0b0436d8657091e352c68f8d450ac2293c26c8583148e14d4871460f90ca00c4273848f0cae2ddc68f85d5144611546a48473130516ce05e8243075702441d54581923a3fdc5b043ab809e3b8c4088d48870f152466a424398de02f207ad1291f3e105a068c561033211042de8b1b232102f6740865101a203d477f80d101ea0eac8ea80bd070e333c12185d50787124c2e2438781a203d405e83c306e7096423c847f070d0cbe05a823c848739cc34a8cce8437271c4e883a313b503d605e83ab01ea39cc14e847f22e64d5207ac03d074211fc8b98ccd04b2279c89a80f515ba279c1028a3f11ca086c5698507151a1604121832f1df62034476889106e50eae32880bd04da3cbc06883ab078626ac67c82be875702f4797826d07560b044d544dd9c820cb46cb40bd8ca202f226cd25109ba15e48d044af89c60d4425740bd81a202f477e90c31fbe0654250ce73084339fc49b8dd281f315e48d640bd81a2108405e8473184a044448e8e8281eb0a7c69d40e789c6039c07a84b724a2136410280f92142085c14384a1144e0ccc46540bd817a16ca2dec5610e46340a2d9c3ab058229642c18e3e817b108422b80bd00be16ca05ec57909ba02f42d9c3ab058226ac2d7c2531c7d02f61d5804f1e2a02f405b82c11486232c5328a4701db1a9c07640bd9e2a0eac0279227017915e634592c088433d342bc85af00ce163c76f8031084216ca2d7c0311e9a44d410f8445050e28fc52f85af14c9166e05a81bb188d15e60188508817b0b0452188cb144e02f43544509808a45a404041bd837a0e4c53d4431892e124c69e40d181a211fc8b986511c2610c47a9811f077a23b2218c56712822b3a211c4e721c5034632884310a12384c0168457008a3bac77e80370b7a133c29281a11ce6108c2cd80610986482c06885791c7d166e02f859b03aa35d447145bd808a159c4a0859b00c227e41778ab30d6a0f9462d459b80be23bc981837d07ca2dbc225402d808a3bac01b8809005a3e4c0318f51043e0d84763450990ca3bac77e8037235a4a4470980450a1206740d08e730846166c030851913b6094c1ad8e3e8b37017c91387451562238c54480bd1b29142602285671282142403089f905de2acc1f2851996de2dc2284c05f11de4c0c1f287448987160c8c644a194862b8c10b92f8843b087477044319a76023470944219e4e111457c441187e61eba1e8c5251df9059e0b388a8878709fc14e8f7725010ef69998ccc876f1f0c80143b58582293a1d5c299053e34721c3c8e510110e06910882504610d6e7b4904921ae434410881c6840f160c1034331807a1bcc187c733101e3fe2182d0490de62df440791ac84f704547774207804e4d2a0a4c2df023a0ab47fd814882f32a1c0754159892a) (ReplayFast.packedGroup 6 0x1d34087803102f23f7c59880e7153634ec084872903361ee407541098e9a003454d810919a24d8458f41099ce60a6c212800d0e9a03ac39c81e30f122a82073c31900d102fe1408d1c80d302fc73480691fbe0422034c0e7017e081c0348108840f0f04084c0e7017e07e2073ce81017f01443a68207017e3f7c77e90c323aa3bac0a7827f01ce396c38281090ca615547338475076904263758e6081cf081c05f8fdf00a21d348ea873121861954250854f078a01443a685bc817f02fc028820701ce153c329848f180a247423a938b185e1aac735884b090a1ce49ed40e79cbe02fe05f83ab040d02fe0288655072200c43a68207166202fc38087051ce606641d68535008a14bc0cd81e300fd02fe24f80510722081c2cd8d3b0e9a14bc022803116620ffc0cc865503920a7c1f184cb0a4611942bf80e70bd621c441d860f07ba0f9c0f589291486289c52388cb0d4e02fc1b6810887bb1d342978199143210bc0cc83dd1ae64b2c5398d948c1f29943bc83e7043e0bbc4ac44cb8996293a2cdc051040e0e44018874d1662127c1ff85470a5e1b241f3828714a10ffe0cc86550e9a2c9480b8af307fe2c0c297819b1652078c2a089928a5f1b4448e8a9a87ff1d342a387730eb214bc56083ff1651127e1038391006201443a68b310caa127c7fd872d0dde1bd47398425053a34ec02292cb267e2a2c3648a330a4e148c6b98fa1127d127e0288e73084a1d3424f45358e9a14bc3ba83ff04510eb6380874d0a8e1d943b687530a5e2afc1ff8b26872301441c8874d040e0eb42aa86b51ccd0eb672f8391840e00c4028874d072214d4380859b00a21d3432a854f0aca0eb411486d1123914d6028839108ea123c32a938b108a1b8c990439180a20e443818e7e872314d402886550e9a183c91c8287008a0bac2b28a4f23960fc453783911c4a2a6a307c6550e9a0bac2dec5651605166e4748f2d1dd23b748d2453580a21954103874d0e6239cc3828425093f2ae456042078782081a1dac48f0bde12148f584a2840f081c71883b500a214d42a7849f08e6040224fc04500623d4c7a691551d9245a403285790226166c11e43b580a214d410383b51a3234b431f849e876b081c71880510a6a194c103874d0aaa0a942b283b4893f11d424f45359cbe081e29a8d1f0b7a14d410380510c1e11cc2a781008c1f19540188f531e9a15fc022806504a2123c6798029269516f629a8d45040e183c29ac091040f34ec02884970caa38fc2d782068a1b094c4dd44cb87ce1b2224fc583093d0e463a68391239644b4364449f8ca61c0c99d897688db4374435932087c71d341f683e3272110be5428a688807190c7354273926e37220c7c439085e0d9a062c17f03e1017e08a85348017176c165800b22fd014602f804700a200ac03a827f1fba06540a78fdf031e430c00685e9018a396c1078dc11ce2362c6e584eb27e1083e72d80ed9cd612343d68dc8818b011c006805f00a23f740ca8fdf031e3bd486180ed03ca083c06282811c71083e1408d8083cb39f47298da901f6379a076c02b1dea03b42a484e70c9612342848473094641d4422410d8a92100a076cfdd032a3bd486180ed1cf2393407d8de081db063c6d140c59bba03ec724405f808e01447ee8195029e3f7c0c78ef521860034739805f1cca38bc6e38d87187e2ad48ee405f808e00340288fdd032a39cc7ef818f1dea430c062805f05023902068c2811af903166cd807d9bb203ec722405f9b2a374c052917e80a3011c03e805f01da014469540bb817626f456740518bd201445bb8d4b0996158438f80d11fee33cc05d8d331a0212f487f815b014a41742bf858d018a347a076c05f1a56017c023800d00fa352423a864b1776351203ecd3b00bf011c2f4805f00a201f40488e6d0ac21c7c0688e371296043203ec05f008e0034048807d08ea1244733820f1b12139c2a48173108a00944f187c5224101f6023805f0122003408a8475093e02dc248804f1cd6190c2ca8e67041e139c2a48ee11fee2114425825104e6372442887b50b9a2bc447d816101da143202fc04700be01f47368c0317fe079203ec04700fa017a176c83310c2255a0f2c5610e3e034471b810d817643fc82e858d057901f603e8c251d0a30846ca85610e3e034405d928b1ce612f487f8a731ba64174052857f0b1a031471f407d9132045484884d11ac2064c2c584cb01be0d4c3678c350b7a0d0202fce5f08da011c018800d1cfe3a147418d95092a139c3228173008a165403e8dd3021a12bc4ad82ed035607940f3805f226a2c42257d1e30b324a9c23242ed92b6282c0f282ef15790436027806104e6256c47d81ab0742110455e82ed021a21fa03ece830b2a01140dd807d0592176c7ff4297804e0a5c037425d84ba255224fd25120aa12ba236c115008e003473f8e830c8a3dc477084731fee09cc2ca8dd302c2256c0c886291ce5083e7338e6b0a924af2023c20f008e39a2107c047041e127c23686f1025e025465e812f033a00dc867802d08e6193c30f88450fca1c42389c35b125d1c466c490a91b911bc6236820f093e011c3ec812f012a32f40978eeb005a11cc37885b39cb60ad42d946f18c9e187c42288512386399a24fc20f008e397c24f848f1dfe33e49378e5b1dfa372c0a7931c893f011c1078e5f09ce)) (q (ReplayFast.packedGroup 6 0x3469580ff1a8a33e423a810d225105d605f804319f234ac0218cf9017e351403e804319f211d448d80510c6e07e427393432251039e23a845480bf014403480431c1a010c05f8cf91a5601f40218cf9017e039c006805100d22d7c23a84410c6e017c2a38d45091a128c086c8450ffe2abc6a440e780a219e4034804301ce014433c8069008633e432e40bf808601440348031021a19e439080bf2322389c2b08b550992045205fc10d01fe05d405f805100d2043433c807d047a11cc0188d890e9a18dc73381731fee06dc2bf81e508c906de6c48a730922152489481b709ce1154735884b097e13042a185d70bb216543da8c011c621eec2e585c9111e0954363417580a204340218069017e01f424884410c6e3dc47fb805f08e6151c251884502ea139c1034175a0ea39aa08ac045010226e44aa83631f19043608680bf0d41039e13d8015072a0cf40c881150882247404080e70d1e48ca084c4410e461584022891d02120202086c00d00fa0144034804319f200c431b809d017e39a428484730df6399a04ec441013902fe048807c813b0664391856125162d5404e407d808633e403e8d29021a350407f80be821b010c67c807d16e634a40288069001a34fc022891d050e020432e8d1d0baa0b2467880d184a6160c014902124da4fb203ece5f00860144034844100fa19e439080d10332464459e85611ed2133c27981f522462cd2068c07d01a203fe02886790086163415b8a5312a9034603e80d11c820a0474440d180fa01440218069088200c424a8ff7050a03fc0868e8312fa0342086c161092a139c08a819100be49e42a381af021a0a5c71f410d82c212543e187c91d62214c7af40ff9bb20a046de407d808a010c0288069088201f40cc87232322158404081f524163d5205ed0dd0f86484204ec0bd05821e8c07f83fc80fb3da40d7804501020b2400682851fee089c55a807d123a30b4614922f174d01f67fb8ab51ed206bc035800d050a089c0288069008618dc32e8fcb1d020f2487190030b0635f2021c07d00a201a42b0809d021a19e438f928b008605d472d8fdf1a5612446c4802515ca37220bac04300fa3f7c56a80510c6e01f47ef810d0cf201a4021817501ca11cc048820e82eb3f7c2b0809d01221c7c945817508e618dc107cdc31a91010e72f8e7300a2043433c863700860c6407240439ce601f402880690ac2043433c871f2516027481781751fbe34ec04e85610e3e4a2c7d084730c6e365414d80311d06308c60f8dd31c7e16bc2ca80a5065a010c56f8483105e219c43c861b0c3211ac2e682c90e6e14e436b8cd10f46076c4994175808a00c48aa806508be3b2408984c9065d0436028807d00d202747ef80450062016c027800d1fee02047b48621035e06fc24584e5161e006c086891d02ea083c72d8edb181a2e3c5d08491054e218a107c07d1fbe00347fb8f69035e014402280810c42122c272891d02ea02440278ee282eb39cc5b98c2d17fe2e545d3829b231104367b481bf1fb244ec2b0820311f21a448d08eb3086a18940fa409d8ac204540c980e716a901f60288637013a19e403e8e5f021a08f423981752186412413f820f1ccd05d67338e5b1b1205d42469129036e211425e87c520aa34ac8f48e30821b399c7b884731fee3be431b8967021a41540f2c4bd036f152411b410d822a3be49628ff71ee211cc4b38e5b006218dc15e830519a20e5c110407d80a2027433c8637021a3bf48618ef91dea41240a7823d0c0211cc03e81e5036e39f435b8e3883cb06dc6e181e4836f1524273865880fb39cc0688dc300f90436028809d0cf20974195823d08e62b5431b80911a923514048836d20aa12f408681b686db02441b6817519e50db6894884b0f6a139c2a48031114e12f4232857f1782094c68f432b84ba0274028867915aa3dc42398ff70c6e02446a2854909ce0db482a84bd0656229a1b6c6371fee3dc423992c5022a00c415e830519a20e5c110832b82c63402110d129108a21442738549114e105c25e870108ca088406f81db0749097604e80510cf218dc739825d047a0c662398318847b0114018915500ca3d3422f80e51d8e162c5cb823c8633370c741425d813a4b1412e8051008a0204182cf9b069a42fa04ec00d013a396c7348e5f08320144034800d060a34ac04ec00d00a201a41828f69035e0114040862722763fdc78686110e9a18dc0e4804f06320274048804501020b240278ee3065502762df809d1ce50c66006805100d20c1431b8f71063211cc7398e7701221bec69a43059ed201140408efd060a4b1c0ed81dd123a04263678f54813b0b0c08481ab124a24b437684090e7a22843e8809d044e3f2c1c684e71bae1c242364319801a011404082c900a2016c0278ef906320244195891d0b023b6449b8b7a8657347c48f8d4686333fdc00684211d0103460688d9a844f125c87b42098f8a089a103c4eb1b9506de6778dc319ed03de2f984f313c9010e275802704be21fc44e8bed0f961f0c3e381b7071e175c3fc87b5105a1f5c021846b095a03da0bcc48112f104261438e5d140103ae21a87a281cf1e448f840b98e721872034c67f001a19f2021c5950b9a172c2358f3b0d4a136c00480430d060824195881480a3039c03480b900a1039e72f806900a202e4034800d00a2) (ReplayFast.packedGroup 6 0xabc77e814f065e49546df432f891e4c74280432b9df20aea185c1071afd0b4e045800709320b4c14d830a863b2eac3ed8ba88617416477582af1cee3b94728804117aa49bc77c8de51b76369a169c29b05a50c161a384cf0d810b4e15d8ee51c923b9477c80bb24de123c77582af0932367c1698e7d1b9e11fc020863d014a20242bf8bf285a749bc77c8eeb04fe3bf40a78ee50176367c6ee80c1865a07dc052838d228620043eb87f5217a030214dceff057509ee01180211b05042612b81088177008c0108d808117022c05d4277881a1d443ab8a6a84bb29cc7a540bb8176001c08e8d4505763d840078fd9093211fc22f8461099e1324793825516ee3e3a12ad13b05ae3fa431a86691a41082e26884f5030e0f6441141cd9d621ff49d040bf9d7e2ea205dc0070116082c05f82bb1a9204740208477017628140c085db059207342ca8ea08177176c3218abb0e7211dc8cb882f1a0213ac409849b16ee02ec6a5420f8d661b7a05fc2bb1a9202fc105414ba57221aa05fcd4708f6123c5bb820f0296151c05f420f891e340427588368417022c6a242098376079205dc71f0cde158405d4207833639ea0e6c64327c5056e82981cd0e420fe2086c5470e3e19bc18e905d129643fc8d74109814a056c19687be81ff105411340ed800a483a003c007197a001c0768c5f012a04bc07f8efd032a396c0be827281ff12640068e6881db001c62f8095025e3bf40ca8e5b24de3bac13f80ec81f3055c27482910219039e01b80731fb247dc073801b016a2e6407c40f5a29e3baa073c20311f23c6a063ca0d1f35001e2468499023a04240038eeb055e270c0738071025e03d407f8f6100963bac157803700e6224c1bd8db9029e3b9427e849909ce031c0e3895d0c6e19a46ad834d0cb215ac94a83ba81ff123424c807101ea224c01b80730276122c2e88eeb055e270c82c92eb078d03d677582af138641641f48ce081cf49bc77582af20b20952003c11d000e039c0978499001a023c63485d5091a4924421808f04ba11d498040e785ae020c0dd80f5040e10f416b80830376139c0d78f61007e12640068209055203fc18985d10c6e039a104c48d04f6058410490dd0baa1f0c24392110fd245ba104c48d196a11d401381f7051601bc1058208840f31642a4830481eb0b5c04181bb1fb21264006820f01ea152427e82d7010606ec4b684e7091a0a6c273913b1ec2012c24c800d16a609dc12d900481eb1264006820f01ea13f44b684e7091a0b1494f85490cd209dc49b85d5040e32b213bce770656338a07acc8b01ea324a107cc6118b224dc63440078932001c0acc0711505001e003815918ca083c64a827719c232540b084e9087a12341698e9d21ba175414987c3109e210411a8d0d082e0e2c640870109dd0b4e0b084e9091a009c2164277893209dc8218e9c84ef0584013848d051601bc3e187c5249221142e88c1319ca11d44bb420f841e139c13b427b990e324c23a84fe84ef15241858cd6849b009c152920e841f123424c8c8f20860584689802720ca2d220acccd9037610f40bf81f10a8e1234832884304f5001e107824d04aa001c27e896d091a0cbc8398277196e325401391e90a9205644b187cb0f861f2467282c90ff2492442984490cde174467e83150e0209442854277891a0b4c13b432f8932410a13bc277190d0cae23a901a800f12346358c6118b2058c27490e720ea001c4179246841f13f4632820f05260c64385832b1996442463b91d7076d0c660dd906920163e52107c24d078e1264821854902ee06ec246811d06322d5c65b81f723d2056427387c30f92339492488530cde174428887010c0e15fc2c5858517c2083c640431982ee06ec24683191a250cae3848be91902139c2a48bd284ef0584274827686330a3c8f48ebf03c90a6e327829a860b13a424c800d18d2123412e829b88ea2d9a13dc475257909de2ed828f071a3c8a13ac7090b0609d212ec64f18d1095666b824d126e323a103c027054a22942374109840e042202fc6fd00bd08f61f9837903e908de49c85ff077105d62c58174844f0e6437e89b28443049c2f3420fa0da4032103c5db08ee254a0f2c5db220640820bad0811eb9031e16b86d311263d8430b804b038e257420f86e9062a18cc2f285e3088a031a084c2bb03ca022c1038d4919f23b9477c926f1dfa053c020810902ea24dc13b8d928213139c2468dd121ba1c240844207811612641038ee520863542103c2070116010410790591a91083e6f58e551aa233e477c8e771b7636b2103c08b24de35220f2c11d01160794327847b0df5079644981bb1ec2012c89d8499001a07947728d0516fe11dc876825b0a920aa48028e770816354a0f2c499001a351c4498499001a13f47758cf91df23bf473b837b03f2224c0ed81dd029e11ec0dd8f61007e1264006854909ce406c1dd81e507d640120fcc6f316f23c4c8d641e59cae36bc7b68dec836f4e0450f410d821a25320bac9371c79045682a858d265904361c6933c8213213c20b40ffa1da0b5c71a40bfa32e211c95e409d8b2a2b6a03ec393112d017e37f848a80a301145b4851900c1010e021803100a201a402f807d0e4646442b0928b099202740068114813b01f40288069008633e433c8109013901f605f807d0086014467c863702ea))) (q (q (ReplayFast.packedGroup 6 0x128442d83868c1f160c14680a68bdf175411945d98046008467545d7859a46b2110d2a70441173627e8495000e12721a3d07b068e1b0c8d645c9855a04520cac19522c106de37a872b0d761ae40db45bd99f2128210ac5830046095c10a45b3a62a1b12028c3e500a108f621c823c861f00f41874105820a3ff22d7cc5319ad166e02784d88b27122495d4581a2a200322b8c34f1231156e27b91b28aaf22cc00645558ae200322a8cecf0019153e760800c8a933aec00645438cc600322a0cf570f31086619082188a6b133c531423389264baa066c4b3019908461ac8210837b498c76e918e837308bc82d8232831b06f40dc825b0319023e2b18673011d14be832884e8a33162c26a8f988a2b12548fa450f8a2a1204287410d892e04321d7c2a7241d059e0c584a102ce0d1c35e86c325cd04964c083af12fd03be07781248a173f6c218c19b074a39ea1edc55d07b50f461e89290800f001c2184411800e104226ec00709b90ef600383bc8a13001c36644ff800e2e4a277c0071f4d132e0038c4a8987001c49e44c1800e4b6225fc0071f6112de0038e8c895b001c5d344a3800e30b2250c0071ce5127e0038d40893b001c69f449b800e34ea24cc0071ba512460038e18891f001c610448d800e343a243c00719fd11ee0038d4288ef001c61a4475800e30c2237c007184911b60038bc6813f001c04f446b800e390a234c0071d1d11560038e168893001c6cc442f800e398a216c0071d0110860038e5e8833001c7304417800e34f2206c0071d0d102e0038e7e8813001c7454403800e365a1ffc00718f10fae0038cf087c7001c6ce43dd800e2e521ecc0071add0f1e0038d94876f001c74143b5800e3a221d6c0071c350eae0038e14872b001c7094393800e3a121c8c0071ab90e3e0038dd6870f001c6ec437b800e36f21bcc0071ba90db60038dda8693001c646432f800e38fa195c00719990ca60038e2e85cf001c72342bb800e37d2159c0071c8108fe0038d7c8477001c68e4225800e3912097c0071a51039e0038b72818319cc7b9409980420302047c44921f61e9c11f402d84760d22003c08f0932001c1598043005a0034027812f01320f1a04bc0e7034d023e159808f0932001c1598043025e026404b8499000e0acc021812f1dd609fc11285570baa193c23a85ef0b650896003802d09320acc0218b8b0e26399a04bc499000e0acc021812f01320acc6954091a1e628ba016c2b3005a12640038043044a04ba047c499000e010c173402d800e00b4018849901220acc021812f0132023c04b90311a55025e24c80070566010c097808f0132024404b8ef51a55025e24c80070566010c0978099011e00b404b819d1a55025e24c80070566010c09780991cb600b404b90d11c6236249f98dc88123001c01684990566010c09780911dfa068433c86430932001c02182ba81231264048800685a741ec1a384cf23410aee023874d0ab62cea159c05d000d00b60168499000e0174021812f0132399a016c499000e0174021812f005a089604c8e6a805b1264003805d008604bc04c8097005a11cc2ed840308a9025e003849900ba0246021822480171d340234007800e024404b8c65000e025c35483870016001c04c812f19f23bf40be814f0d52025c2478647000e3bf40058657029e123c27386590afe438a0acc38d046903ee0938f2109ad002e04b8cd7012e001c24c800d013204bc0ac8ef51df246f41598efd02fa03ec0058a99196d002e2468eeb04fe3bf40be8007050232b40058c868567001c35481598932410c00380910932025c00681590502317212ed207028509566d181071c41056637082df000d03ee6488cc7196603ec63e4097812e001a03ec07d0939040627a818717cd03e62ea90dd250d027616a91388117175407c4007811632f404e803702b2040424c800d013a022c0038e6f091e09546158efd23ee49bc0a78e5b263a372a12ac08b093204040068007013a0f046154101813a00dc08081599ece0aea080c09d0116001c7388c2b1dfa3be467c926f029e362c72d8dcb014a04041028dc1091e4c62080ce3324de372c67c8e5b1df24fcc6c5409d8116317a04ac2b31ea5022e04580070932047466a8095013a00341948ee51dfa0db42c9409d9dfe12646514095800e022c66a8499023a0254006809d025e023c5978c6908ea1544080898718b9027624c800d11263d8478781af001e01347f8847f08c2117c79384cf099209547c78b2f16a62ccc59b849122ad025624c8159011638a4003808b04ba335408e8c6519ae02549658a050302414c9b0809c812b176c3218094813b126423f8475013a336a04ac49108ea025487c825f89d6323a12ece29093233542f4863d1fe2319412f825d259645640dd818108fe11d482984b70cea2b844c485411599097624c8ff105a6473c2bf863d04ba31ea12fc63d091e17a424c802704be4564502818108fe11d400880a1096e4d8433a8461159a2b5c2bf846917e5097e12f8c8e85a7174c2478293190e2fb46c8425f854a174c2478bed18f502fe05f825e85370a44280410d854e130a04ac10d1c0d022e003808b05a61264006832f06560a6c6d38041012a3b94775812f1ca20abc9378e771b763792197c29b065d0db6312869120390cbe197809524de04ba197cee51dd6) (ReplayFast.packedGroup 6 0x119443290550b1e01e402e80430ace0d443728085091202c407e8f551ef103f64328365212e1224018846520aa0d7402286f30662187c1cf84b90036428410b91d107e641240d240b180ba01a433f408586ca0d741a8805d008601142458f8f016212ec07e80850c4218ac023874d08a61b2203cc1ef05a601740188b3100d20e4c02e807887270d4402e804306ba114c00680470ada15d2169c393001a1d340f7836500624684432805d00860114169872324ee011c13c836506c20d741a88ffb0b123f4424586210bca3e3c04280b1254a1502169c1ef06a2468402282d316264742169c1ef06ba0e4c113800d0e9a01747bc82d30c42011a169c05d03de0d44021835d089600341b2886509164a3427984f1233224bc16382d3034610421c9c74d03de0d8401891a100ba124482a85850726080c8148cd08727017490341efa1ae00c402e848703de1d340348b3100ba010c3a68451072615d669086c887270174021874d0ad907be243805d00860e4c7b484e3038e156c2ba81ef0a63003436241ef808a07bc27a90d100ba12848d0804718321e4411382c30a620e9409b90a105a515d602281ef09ea434401891a10afe219402e85ab0a5a1c3c38d871f029e04dc02385750c6e1a8c27f84a31e96039a243cdf100ba126c210805d00861ada087c10f001a054e32d864d085d05460a8848d14e60f620a8c153090e05441f5415394e6054c1c8450d8ca2143235cc61100d908362ea81f704191ad620a80828d5f005400780da8cf7003403640ed8fd61fa440287c901da450a20cc9030e9e240218dc67b0d5e1ad420c8c0906351ad602e86af8cf638ec65f467b99aa1844036804513723de4308831b05be30da288c2850d5e255a247c2871a4d026e04d893888e3174c31c8aba84e7000c30b403588e2301c71880351f0609ca238c19523ee38c21b8c59509ce124c2e986390e1245c4998884f105e21e4288837108e103762e9848e8153037406f80a92705172e32085ca8cc715a470e86631c4518ee2448be6896f13ac5e644918cf2011a247c63b1fd50ede73585431cd10e2e2e9863915950c7612c82571c610c6687f9212854b125c14986a683db0ba418a8e5a80fb06ec642831902f610f403e81ec852f01c425b41e583720794043820980e2127a0f2c05d194506e6038849082c305cc0b0839083670a3c144823a831b0eac20c808d082d059e046823a821b33e424e40bf892a441a04ac2970f962014866406d876e01e40d9806d085a01c42e9805d091e11bc04a84a122c6066424d8497017e0cbc1498ff1078e2fb424c84f50376063205fc0950942458c24d849700ba0cac00f85d3054a01040fb80bf078e2fb424c9159259602841c58b9a817f20f444c84d1093215fc8c884eb0d4e18ec1c9409580ba0cac04a832f1dca126c7f883c7021a19ec3e14095812a3bfc24d409580ba125c05f8499107a06041e38bb1072501b60d98079076e01b404a805d1dca056e24d86b50729025604a86c122c6126a04ac32f072a017419584a10d72126c0b3819d09320c741e3406d836601e402e832b076e01b41568095033242140968392812b0ab4247846f007a02542c690551d7a3fec82781b880db06cc03c908d09360edc19781e5087a0ac4394819907fa42140ad92210726151439c806d12d6250c3b3896883cb01e402e832b0366423424d801f091e11bc1db84a10542010404a83c703ee36ec24c91590376028484781e483670824197807903661b1e772849a8d830e5435cc05d0d6b021c19541b380f2102c02e832b076e125435a81b308591ad603c820923de0cba104c079076e082482c842d00e2102c2de926f126e1262104c07900ba0cac011840b076e126c24a8209085a174c5da82a5072a1ad424c81bb03ca201c80446b5892a0584274921122e21f0a104c07900ba0cac104839b810e0e52104c40b092a01e402e832b00460edc2ed828b041212841cd83c7248a400a1cdc05d091e11bc35a849903763c04864839a8d6b176c24a81610533491403742098516125428a80bf0f961264402820880f30edc21086b509360a6477f83950d8201e425086b921a24b9424c42998d6a126c362842d08420edc205829923ee12844ab88391f510a66362842d092610841db832f053243343fe886b0b063b0a362c6b509363bd4360c3b708420a0419746b9872a1084049832a8d6b108435a86b7811a0e5235ac4210086022419546b399ae416463246ab9c62095c65e43bd8bd20f146b58e9484eb33546588c7b092609d20b3c32f072a06741e3811f077a059a354c5831971198e2a587148693198c1a446a78baa43821ffc5d52231085611f821507fd04e609c91ab07751a96006842c84a709641298cb08d433dbc56c4699992e1c14645468b892e3432341c5430bba19fe52a8f111a41155e8338f250aad035e77d80d68cfb0adc9e44675865a2a42337d2631dba46b2331c66306f51976249865c8cc70de432ec7090429196638287090811195e3458698890b1c2415383af1d5e1f2424288530fdd194e42a88732641193e2c18257051a3b12325c1912289191e31391ac8c871cbc0cd463f8962407a31ec64d17b918a633892c28c4f12c409543b9877239ea30fcbbf091504ae8d8812b09ad187695380fa87a70f4c48340d1850e034230dc4b7044a)) (q (ReplayFast.packedGroup 6 0x416403d83a10ad2085c0a18015009a020c0c69025069a073a0e8c07b074200dc056818303a63bac30085fd091612ac03986050afe09fc0a7905901e63bd41368fd914aa3c447938bfb1f8218bc3c282c903a232f47188dc9014e4dac3f841d184a607440f683a905ea28520f6c2f513a107464ec89db0b522772056ceeb0bfa122c01b80730c0212ac28d860520b203cc77a826d00f60e84056917914aa3c445fd8fc11ee6069c7ae811d1526202c4a440ad9dea01ec1d083471dd617f42458601095600dc039851b0c0a162c82c80f304da12bc05681d3034e2e340f486df233a066c736812f04b2086c17a89d90b2a3a6a097c1d119c902b677585fd091600dc03986010956146c03d83a124de04ec2b48143010501ee01b9273006e41642508e5b1dea01cc079826d1eb607b473d866d1ee628c425582190bba3b4c7ec8229047e097439f877f230623e409781a7015a006c03d820d1c1606d46e6412f84323b4c25080f303da39ec33684ab20b228c42ee825d0efe460c8bc8f731cb604bc7ae425da1fa295434e8689080246b4123c18309ad08fe2ee86648453134c3184219894203cc0f68e7b0cda12ac5188f731dea00dc82c8f5b04da3bac0398e5b0286020440e808305d20134458895d0b3e04ec24585fd1219050e3368a311ee603cc01b8eeb00e63bd482c81431b6201fc97f82dd236a00541af8355069a46a420e8219034e14641a086e501c21e8426685ff0c3d08660c1814d091243243234143a40e01ec0a18c17026e091400d40f3806e3da47bc858108fa03ca0f6c21903da150c73c41ed89423bd401b90591eb609b43a680731cb612ac7a081ed0cde087432d8958843b10746904219a0b2396c32486111dea3d6c136874d1dd61ce48ce8a170c02209c8d68a091422498c2d18a1a842f09740404211a2461d2c20e8082841b08344b782f31309083617a82ef12e1080e6bc8b1f1aed07f60fe8055083224120feca1714261d3c50a41d1850232e20e7c34101c1063660b804b038e2ba20b3d26f09f5054618d8cde825f2d0c0498bbc81fb16742c940f593c21d4c4ef40f18de61e8c37c92e281a3024c02840cf83fa305a028c32b01e201b4067832b00a212840e480f501fa0fac11d800d093a0174097804501020b242ea80d081fb00c4432800b1fba24bc0c4869304f103d602884a123ee126a067c0cf00a21284434849a81a70a14149842e819f03c419540cb8d7e2442028c32b019e0144065815103924b7c1ad40cb808a01741d083290506032c0ce90d1047e0dec2779049071a029415f800d044a0b2c2ed90ab1f99032e02e80fc80a3033c02880cb00ba0ca40b3805d0cf603d2065c051008a002c0a88fdd1dd6032c069821c82a3126c078c08d00ba1082028c0cf01e205441d081c900a204640d6805d074219ec161804500ba0e844dc87190662089c493892b07522492028c02f25be011402e800b074207247ee8ef5034e3bac028806d024e1a4c2b38f7905b6203c1cc821105b21e544a083ba82a3017413f8eeb051e0a0c09740f180ba0ca41d0806d001a0234963823a819f0e840e48205019e0cac036800b00ba011400680f1024e0f2c40782bf13723bac1cc8119035a0eca078c20500da00340e4886500ba0e8407882c7006201147ec807f13724c9400d82030d221a5c7c490bb07322c748448377074903c602e80f4819f0724195800b00ba033c0ce90d11fba00ac292852900ea01441d0820500160f2c0e481510776075c0ea8125078e0cb4469920901e2427a092c3bb03a2075c09281ce82a30e5c90a8cd0819f0174067849b02a214c4216415182d6009c1d787cb10e61fe44028583092e009c106411982d605bc20b40cf85160a5409740b9810e02e4006849c8173013c04382091099025e04383ea810b19a416b8f610106444402581c5138901e62ea869509d24d72030c6490171002e02e8043008a00c403c809700163f748d68eeb1ed247dc10b821f0036018409b80cf034d002e018800b0afe1192005c07900ba010c0c6805d0842126c04b905500ba010c005808d08a9002e24d800b0c6e025c82a85cd00ba010c1438085011a36d427486a6810b025c82a806d0016046402e8069010a01e443280310086011416d9097261a159c271855b043205443c186230efa1cfc52b8407244a16ca0a8d0970ab60864986905502a23ae4838922105860fb41ef87a28433163c7c841518ab64c3484b803100364d9412381fd06ce054436e8f9082a3281c9b290552002150452b833b05861c742d9400b82a2025c82a805d00150696097828709390546036809720aa01e402e80430ade011c051815315ea163c76e8b590cfe1dd411485e5162d03ce022805d08363e6c032409780ba01e402180851ed201b4006809701e5046602e804315ed025e022805d1fba03d464e809681fb059c19440f380da0034210840b0d4a0cbc24d85cd0163009c2864085808a021402e835106c209ac01880f300c10216036905506ca0d841ae835100f22194018805d00861194793858f0ace1b940428489212e12d4058874d008e03f462d87930f0e18d40f781a507ca085c15a8119205205420d2c05d0086316c018846500f2159c4329049043206941f091d084330d941b0835d00ba010c1fd8119043205460a8853a83df1bfc91840fd8062) (ReplayFast.packedGroup 6 0x471482d7010617540dd82331941000613a8c6502ee0e74000837081f309d463282b502ee1c24249848b09ca03e425e851310aa21cc16940f984ea319415a848b09ca0a7463d803b054e1c2424984650afe03e214ec5d504ea31940bb82a70e1200943288eae84eb1c24249829d10aa21cc13a8cbd05a71944990427589fa09d4195429d865613f414e8cbd04eb000c7728274853b0cac1698547095618dc3848493053a4c84435923d191e49bc8e18ca085a724848e08c8f02de49bc65042b58926174432885c5175d0a5638183fe805b1b2c016428388e643c466c427993a627241d189de84d70df453f83a4834b09a484183a482c3130c53981610805034e06981a4845f3aa4117425d80d61254003840c84a71d3412e88b7094a22f412988c10ec61dac13c425384ba22dc25288bd04a6230c3a6826b117e1dc43c088b484d71dec1a6912c84a71d5c3a8875f04a50976135825d118509ae3a6826b11821d943b68279917e3bb445a426b8e9a48e445f8773116a104c690425d8ea61d643b08253918222fc3c788b48487388c0838da4839f15c489d866b05ae17942f187470b3a18ca0bcc489228e06ec00a8083029a10549e940f581ea1db43b08a1c82e33b4c2ee85550a8601ec34185510c0e1ca428e9056828f049c7ea412b802603fe2aa80e580f63194650808d197902fe1c68171004a0b2c60a817912c5004e00991470376005404180bf028e05340bf80fe817f2e340098fed228e003c05f825d01ca2d3427b80fd08ca2d2c0ba40e59fda05440dd8083228e013400a8b8d0ce20394662927505b903f624481bb01063fb4254862708ae3e5430490670c0d02fe2a185dd1da61a0c88a84f708ca181c09585571f29004e00980fd00262e3405f825d02a2331424a8cdb19b214bc49140e58c6e19c466d8cd91246152c45187390eee32f2009cb4d171a10ac2a1825d104e19c402d86370abe032c0e7848909e613c48638465001e004c03f8081175a0b247e8906b01ca4d9c63d41cf8bee14aa072c1af0e4a14ac95584e504fe323c79f88630fd6120c4308cdb1fd63362065c4cf0992032c83b81cf175902fe07280bf04860c6c21586711979090e1218cbf1986150c21540bf81ca13f405f8243198603f607e8ed28487155471440bf8c2203945c6825d233a090c12990550bb602fa129cce70516344a121ccdb197a1ce432082b10ce229a2072c24301ca094c0a884e7171a097424584951dee174466c809504d6415405fc4bd092a49244278cdb191e152c05f426b955a32e2129c55f1e7903961218b8d233a039421584010b3204be66d8b1f19b103961218b8d233a090c4138b8d01ca151c66d8cd90e72152c2ca831b0e5204bc59187651641039616f8cdb19b21ce42ca8aff094a039413682531421097603d8c6484873b4c2a1842b01fb10042a18b8d1fb203f211fcb8d041908f62ae813b095508a61b0804b182d08662ca8afe841b0234650420180521432019c8690066000c15f807483db48f412140098a22002475041d1892a49a20e0c2c31f5d010e02e804282cf19ac18a40f784b239b203cc38d00f103ce00b8a3d089a09c47d783df212902b607b83a101e63bfc05640f39fda047481380f281ef3fb4215855f023a09fc81386db02ce34bc5b580f7091d059e13f90270db63fb4215855f023a0a4c72e8c0d01ef066409d92d5227610e411e8335073e1c5c1fe40f38abe03dc7a3913b1a4239b4215814316d603cc6064143a276066496a8439047a04bc93e854481e710ac31b81990abe493c079413b8332157c33b8a77167a1104279812f167d03de0cc855f085604ec0e080f709e60e7c33b8a7723fd03de2158b3d0ced02b67f680ad01ee396a09dcdb1010646d40f840f784fe03da097c19909be07d4474920b232103de2af924f033210ac31b8d2b1cd203ce24b85d52236134407b801f1b92362427580f281ef125c6448c7509d60094079ca73017902b62af84a708e610ac31b8fed00ba4a5c90e857105fa0c240408083002a00fc0e080ad0a020aa47b1810301ee03cc66b8e99024b04b474b40f78332157c92580f7098903ce13f870107da3c7c8c988750f9a1a2c6d18d7f215e31ea056c05d1a8e02b41548e7b18c20e2c69c40ad9a8e0b147b181030382017408e80ad17063a8c69188970bb2193a056c0ad18da42bc69240ad8b2a417c79d407b8cf600dc82c807b07423bd403980f31dd609b405691ad101204bc0c1926f24ca0d1c0e88127024a12ac30385690bba050c257813b1162243209dc26d027632f471884d9215e39aa09dc2e905ca0bbc1798a70824b0e842a185f90cda1294108848b24c6114409d813d024a198a097c0ad235a3bac01b807300f60e8409781ed0bf2122c28f84b1024e059c0d341ed806e01cc77580ad235a04bc0e88ef500f60e8482c80f304da12ac30385250bba069c2578b8d24c624320e8c5ff0c0614a4313848a825f02b48d6819d099a04bc2ee85430c3e181a097c0ad235a13340ce85191df220240798ef520b2085c00b804d0b3e06345d6835f06aa0d341b586a321021b94379848b0c0e1be433684a503a207b409780930cc507b60e8826d04a625ca0e8c26d1cda1aac4b941cf802e080460b40ad83a202b40c18ef91dd617f42458601095212ac22b803700e6146c2c580f31dea)))) (q (q (q (ReplayFast.packedGroup 6 0x260978cd902a211cc10b815d0c8a00220a8c15102ce3e2c6504167842e02340ae4151842e04bc0a8816702da3bdc6508169004e05920b4c15102da328477b814f004e1c2c8a381bb002a01348fe41678026335c0ae829f02ce174c0978151092a0a640b3812f02a2125400285d302ba139c3db880518e1059e0978cd882cb3e548a381bb202505760138cbc825f009c65e821906563dd410b801319ae336c09783a719a904be5a58b4d25aa0d4410b801319ae125c0958fed0abe13443128c8f18f62214941412b804e004c1498285198103fe34393d081bb19ac07f408b8fda077a013c01319ae037471d812b19b2085c095808b025e037419582df0cd60b5c369811d095602bc2b4911102ce09440138d12825f0cac2b880f9029e04bc5978b2d18d60b5c7b0808300960574650816f02d2055c6308c5718b23f4c21b833702ce3d24357415d86563d84007801505ae020c2b8866b253e03e45968b2f002606ec7a782c518b2110c0ae816718ae4574325412f86560b7c08e816d1dee05cc65080af16ae01f4640408b8656022c65080af025d022e06e832b039204bc335808b276904be0958e2881170cac33982df023a153416b86d3010a0c441548c8f01163312013c293004e160c756824c8257037418d84e709264cc443c882f0656174c31c859523da18641648739010200fc79d847322d612a206ec0f918ca059416b812f025605ac2ea830305fa48dc1648637052606840e780dd19b5073e24b86371e5a48e49318b31253a14cc29585ab001e00740a784e503de01fc75783f5074a06bc34c886318ed06860b282d7025e004c095816b06020bf49c3820f052648dc66d8739135e29b42e38a4081bb03742a288790e022ce20b5c16505ae38a20b2c12b02d63284028866b1c5204bc66d816b1942154c39c812f00a204ac335919d104e085c040800f002616540e593871ea6117c63d852502ca257a0b5c12f025618dc07c8a05065602047c5803f08e605ac2e981a118da1ce42ca86151e750686195812b0cd63e2c24b825f050505ae095866b1c5104be94b832a82570cac2b8929701fe46742cf812e81ff12ac16f811d0ae24a5c16b8f610da6020c00781a081cb017c1cf40af85ae020c3358f7516ca073c3184013802603940b58d128027085c11980ff025605440098ca100a219c407c89c10e0231940578cd881ff004c07f40af82da125405741498c8228a2095c01319420144072929701ca05ac09582ad1a2504ae072812b02d6344c1d081488257004c650805101ca19c40b5823f01ca004c65080510ce205ac07c812b233a09d462e90731d3a1ce43208a6884eb004c650805101ca3b443388239876227020a4c01319420144338814904722d1211fccb916b60522119c2a11979039600980e4840b176c004c2cb0b2a00220b5c2a7065609d40b5823f197905ae1538027065609d4119816b040a19b40958b8d02a2328424a816d056a332c839909c856b15c439082b1182610fc15a93ac854f0cac13a866d02d6081407c8c6102561c8415382b1182610fc9d68571056b4b742f0826f070a403a153c0f9025631ac1408cbc84eb03e413a8c6d065604ac63586410466319c0b58c61040a139c39c854b054e19c415884a90ae211cc94f85db05923fac42f887b007e20c479d42a781f209d4636832b025631ac0308cbc84eb0cac13a81c906560a8465e82330ad23b42119c32b01f2004c650812b046632f47dc832b146208cc65e8013194202341198cbd01f2018463642a180260832119c16b0a0203e4632832b0ce215c410282b1253e0b243948629242608cc254801319420a2c84d88030fd2115c94493bd191e067c8548c7a84670cac0958e288027004c195416b865608cc338812b1da2004c6508217131a05ac8ce8569054e020471482a119b61ce4320842715860bec53442a7801e0b7c08e8ca1169a38a40e88817191d07469468a9f21fe05d4232416b842e04ac119929702a214543e488530ce2004c650816b0542009c0e882a70e02181c2bf8e290f9620143fc81f717d50a9e2e88515053b1f0c24a924884eb004c6504233997a004c10ccca1011a085e07c8c6484031bcc76a41ed8bba2a020e5c739043105de11381c50d6903e607c8177039601ec66041cb82ee01ac3594177839605dc77585e9055e00020bbc0f9023a00dc77f8ca100a2072c94b857102ee19ac16b889309561b4c0d0d25b0b6e3c9c23241779dfe328402881cb1dca00dc03985e902ee12ac0c5c5250a36175c24541779dfe3284028817703964a5c337803700e606840ce8ee5060a433c0e980f90316047c7758637094a0c248ce81ed08ca15fc6588cdb068631ea0f6c52908ae0eec47088770d51072e07c8cbc8317270c72d40f980f603e416f83c101f2475488e800081f303e40c591f71961062e0c5800199aa335c0008cc48317328402882df03da26741008aab1de6480c028899d040247dc555818b03a6072c6478cd719b633147fd8705071a2db454e420185be098a0f6c2df006e05dc86781ed007e085a0f6ccd908e60bb479d40f985be081403d826301f105de77f83d11942129c02840f999aa03e403d8cd681f303e44348493040231ea07cc07b040a0b7c9634001865603e465e827518ca0a9c0008e290cd612ac2a3817703da323a0bbc0f9197a) (ReplayFast.packedGroup 6 0x36a055c07b035a4294244862680334a5c03381c30ce215540b28571003202ac0598bad0d26135c093843306ce1b74108870c8023019c85b85550ae2167c03d82df023a4a5c0dd867100ba41542ad80ef00220054055813702821194040840f0bf605d461386cf04d22162077c06702ca42dc2aa85710b3e01ec16f811d252e06ec75b8ed10ce201740778f9908ca06b400790a502ce0202077c55b20aa01ec22d88f902ea162c1a986cf121209bc1a080ef01c206b442c406782ca3adc76886710aaa15c402e800105be01fc041859f002a003c00b90cb00ce05dc0a2814d023a03f45c685c102de163422b815c82df05340b3c4890c12181c17c878d1219057628c846521920d4c1a080ef01c103f627c84f509121ac42b481e901fa11948648895007204d60b68b8680cf0ac403f804b02ca3b44338857102d604d40ae8067098e1f840b7856882bb19c470783192511019e0b2867100fe012c0b582b11da2019c30585e102f215a2033c1650ce201fc025816b1da2017415880150ae2019c18b915d02cd04d60b2867100fe012c0b58135056200542aa85710b3e0174000835302ba1ca40b6819704de0c5c033c3d700cd065e347919d02de021c0bdcb1f17ad05be0bc8eb482db31540cb8c4e82bb1b3c34781650ce201fc025816b026a0ac400a808300ba000430592cf02f20f5417f803902b905ae2aa805d056a33249d68721087e309c12d413580fe003c86585550ae2167c33881350d9e1b445c18b1f170e1c84346413580fe012c00781651da219c42aa857100ba0b7c08e8367026a10dc94d84c703a2457415a8167a6f215a20b2c2d5038a020a0aec08717b5056600f8b9c82a304b4727414b8ce20a3c2ed9197106e20d424a808702b2052c0a88e1d171a04b474a41519fda4a5c0968e22829736d42158ddc82631a9403640bd892e02f2097c4ab06020c1c8f0412b9aca355c29f8d6280ef01cc4e780768243388c0438d4a820b021c6a2409b85be0c5c04d826107e5026e04d8c0681f30004071c0e30126022468840e39c06021c69540bf8ae21f842f386910d3e2202058c0b111c60bbc45e40b185ea0bcc45a40ad81ca0fd2054c05d0011028672e848f14010256449806c812334948578d54811f0abc869408d8abe047c51093ab0b6e0d641a581208117160c048860e80df23cc2d488f6807334840cd4027832210f4154833d27924b4c04781b68027024c0004009810e0002002c0890003085c01380ad000200140128ca1001206140468027015a00040028025194202c40098cc10bde396a00ec9b90a05002605680010156002400e899101c60c84045401d8162085c01380ad000200140128ca102da12540958013001e007401c808100de0b243e58805011a37e4660408b800200240568005011607140e180b1042e009c0128ca102da02ac24a812b1fa63f640268081227e007403787c3011a4194661408b815601fc0419133001e012c191841513220922012c16504fa06ec0bd865f25a90016000821701621254056812b0656009c00986d50d1e1b445a98b410baa49244359019011a2d6c650856303763e540bd81f107a625d2000c21701621254095832b004e004c77b84e700022d4c5a085d5249202f4420886b000a201c80c80bf1d962d6c7ba8b568003022c01280130001022e05884e7042e3bdc24a80ad0012009c05f8191012a00e419e80e301be00540508327022e26e403f808125aa3e6c08281af0afe022c66c82c90162139c10b8ef7092a04ac0138f8521be3222045c013192633840458130812b02b40c88217016212540048027002603e46608b51196a0254670913b25aa3f6401d8117015103e610b80f9049a32c207cc5d5042e0a7405840bf82ce3282058c013004a33742ea8217092e009c65f80ad0256002407c8f990afe49ec43592b90f62324427290690a0902b60128cd5042e04bc24b8027015a31d427380bf016231ca05fc02718ea00248c7857f0ca20a92056c12f0baa085c09590030f86125c9244025804a31ec0ae8217041a02fc1958027002602b4004832b0abe4d9c3808217025e125c2158637264221ac2ea80bf033e14b427287b0817f0cac004937103a6009c07c8013058602fc10b812b133a052c6508451011a32946478a2b1cb5052e7ec899d0abe10ac89d819326ce016c5a7872d0d0a1af4306412f8026335a05fc013025e009c660832b042e02346508f8b085611cc31b80be825f04bc2ea8217092e00940958009004e054463a8f99041615fc644814b14990546097811108e6009401381511ea631d20a8c32b08e63e2c10c412f804e330c32880251902175410b8497025600247cc857f0bda21ac10592b9192902fe10b8027002633041028ce0804b05ac1958217004e004c0a8816f194210ac09780251926338409d80bf1ced009610b8a73004a04ac24b920f04be0f22097c2170256009c0098cc10baa04bc644416f842e04ac0138013191e06d4046887f092e33020a8c027197a054410b416b8026059c650816b042e3fb4095816f19ae125c34585d5136905be195842b0c6e157c7f68217025600240098c93192e175424b8bdd22360664645416b933a0caa062c1bb018905467f6820c825f125c5f64009865604bc009800902a2176c67041698b3e4d84026808082a3002409785d319b1)) (q (ReplayFast.packedGroup 6 0x21c008800d02420b7c08e805d000211b422a8497130e04120a0c13700220034090805d0002021c1d683ab074e1152082c3ad0c9a041209ec01103c904de008806c82430484008813500ba056a090c2df0022047409b806d0cd20b5c3698125001a04d42b3805d1ec2224c7ec91110626222c0e28121055e1e941c2847f0e7e1ea45be8f890b3a141a09bd0c5002204dc09a820900ba00240088137026a06e209bc13500220e5402e8001010e0044654849a826b004404ac1bb012902e600681b90bd2017405c8000824b0d441ae81c31619048e05c845482433f4c586410581160aea05dd26f002201ec02e80011dca14dc14b84a100e20ed432e8224810b01c464d8474804f01fc041800f05fa01d2008c059002215c402e82df004e4a5c339811d010a30ec2198f730176351c00185371dca047c6d085af180e05dc725832d068e3bf446988d103f20ea446a40bb810a004401386731ee602a470f4085804e4a5c02e8001008211e40908085020a017400080031dca2f3c05d864f1c910216090802705be124c09180850a6e0fa4603412381520482042c49305be047402e800116ee139c2ea88370f6235243f880850c1e347a090c0270ce63dcc94b8e1d09ce124c5e582df023a0174000810124b2021471041019c3a37dc24984e70baa1fec30740bf8dee0842048c0bf012222ec2dc88f2817f23ec45e85a711e902462d085ad1171009e01382d7010606ec02fc66b01ba4ed2013c01100ba0004013863700be02440dd8083059202fc74c8e9b0ba611e495440bf802249bc02e8001015704941c58e93074e3522048c05f0022017400080911d323a6c0fd8e94812315c42cf805f0ad205943a480110122387c74b85530395024602c8571004e016c0b2805d0002004403e836706d226342cf805f0ad21d241c58e931c42152c38180910e6214dc0438d488123310461e805d00020b7c5858aef15fa1cec26d80870b2e35241688eeb0cde0bf417b407d98760e2c62140678e0e1c0c73b405f8022009c31b8fed218a4a342e8805f00ba00040338acb1d2d019e7f690c500be0174000838b00ba00046a480871c41017e02e81210001016602581c300fd009e16f811d00ce01fc00a800f0956009c02c92350e6901660138067010601fc2558017001e00542b8859f02ca1d24008856908ca498c02c848909f215f48cf805f028a3e540bf81e903ce03ec34986c31d4e0e2417c843080bf019c03f84ab004e003c0b285710b3e15a42328011002a020c02c84f9233e498c025805d027a198421e9379239a0ff417c890c80b3053402f93d2804f0044033807f002a02ac76e84ab02ca1d2402e80010952122c94684f908ae15a49378027028a3e540bf81e90e6200e409a909720f60b14285402780ce01fc2558011002a02ac946856924de01742458edd0ae2167c0b28001027a198421e93790206009c34886890b1201f45ac915d0121009e008806700fe0054055848b02ca1984255928d0ad2016403e80270d0a164202cc06700fe12ac008801501564a342b4848b02ca198421e9379020604f493784f71dba012c00b800f0ae2167c02e8001024601641a984c70402024601c809110b236940b98e94815712242b992850299019e0088165038606ec03380bf02024a3425581370a4e463c0c3805d023e15cc76e857103623b943a480010bce1a3c12d80ab048604fe09f8901117a16c447d413f827e22ec2d488be827f16b42e188fc826f4a340088b4f04ce463a080c1bb276902fe05f81bb04164ed205fc0670376070c008805d023e04049da928d017e003c1668464815707f405586410c9a38aa055c11f0156000205fd28d002202fc07f86de817f4314946801102ca020405f82f905f60b141c483ed24ed04060dd93b500ba15c408f801100024a3486281b101fe0b3436f81010156387c6fb853f1c4102ae0438d690155040602e811f0002090c0488101010e14f2080c8c9119616d44664067837612ac2b4852500ce0054885817700ba15c40dd81c3095615a42928067002a442c02f928d0952116403984571132148c93181650e92004400085e70d220d9c21b84c70336090c04880fd810e388a033c1bb095615a494684a908b20044033813f2526006a033c1c302ca004402e8571037612ac2b4928d017e0d4c04084cf0a4a12a422b88990a46167c931874900ce243412d837d05f2069410340b384ee26bc02a88ce80cf498c21b84c707ee0d14486401182ca19c47688eb700ce070c0dd801102d615a43148457251100462aa867100ce06ec008919d0ae23b442b4928d036202cc07782df023a0174080811f1d6e000485b8a9f047205d40e8881b001e020417c80fd048638b48578dfe81fb467458f8dfd04aa095c12940ef82f62f6a059c05d0002021c0338ed1037600442b4867104720174080811f0ae2155494681b1218a00046b48091015705246a440198b4216d447e4011a52e019c0dd81651da2151c75b86710aaa15c416f811d00f6167c00884bd08ae00640558519099a02cc0a781a90916420436783530aaa167c03d805d0002243413789c10e0203bc5bd808717a103be287884f105a465c5eb8087170502ce0b2867100ce06ec94b801105be04742aa85710b3e3adc22b801901561164768805d17ce18ec88a8607055a1e34486915d06de) (ReplayFast.packedGroup 6 0xb6013802d1c4101c602e8001026200b474b80271c3e03040968e98805b02bc0164067807a4a6202fc1932291014e0af838d01da04ca01fc00300223f22016c66b00e1009e0548003804e00b40018f61001e02bc06e8084804f000c2aa80271a8d000e029807b00a600b47728003004e004474b805f00fe003c01f8075055e39dc7258ddf1b76368202fc1af00a600b4001802700ba0004772827b0022392c6ef8da1008207dc05293f30f5639dc3f39163032a42a48168e1c80a7352402e8001232e20bc3f28027005a004416f8053252e19cc0608d451a8e04746808b771a22055c27481b5215204cc679838d0b920ad460340539a9601740968000804f00b402e8001004e02bc02980c100be0e2c6a4405f805a009c6a580538bd2027416f811d0ae2000c77289d7032a030401b8efd1dd619bc1a3805300be0bf417c82fb0956079c1c48ea70d0a1a443498be280bf053c06081951dca000c04e80af05be04742b8801100ba00040408083007e076c0ee81d9095604bc31b83891d4e2fd40338bb280a703040ca89d70e62027405782df023a15c402e800100a6020c0ed81dd03b204bc1c4807d1d4d014e17e82fb0071012e008805e804f00440138d01004e00b4025807100a6352c94b805d000213ac6a480411a8a124c92b40718ae2004416b85768097012c016866b00a7009c02e8d4907160002025c02d0ce6352c013c02d002201c4013928f04e5009e7728053004e01dc3358673000617a4008805d00020b7c252812f1dd60abc18482fd180e074c0d380810116012c413808f07764674043939d012a13c4270809701ea1c1402a88d511ba0e8c47340979bfe39640eb81d508e214e446f40958cd619cc8ce84a50bd2004402e8001091614ac16684bd24c602546ff8dc50fa6361204ac0f50e0a20fc2d3805511fd023e043833e81171bcc290872d01fe122a038c02d00e2014a042c0030022023c03a405f81020c54041804b12b9014e2558ee50bd2014c94b805f03163bf2038c02d0cd6017400080231dca000c2f480110baa0a3402980711b6a183c3f887fd20420b24040803f0256041c3278473251d01c6029916300ee053c3358637000601740008eeb05fa020401f8067851a07dc011858304ae022c307882909021fc40528d7b0a7e364a029c01104e500b6008805d0cf6021431b86c7093600b40338071013e014c06184a109960a8c036866911263d8432c81af007e025408280e9071a025c1d5409f8c6e00441bd82b301d21284061861680e3019c0089163033a128403882bb09de0a6c051801106f60e34334889305ce06bc3828097884e025a038d163094206740338637002201740848db5072201c404f83cf0685042603691630942019c15186370022017433488931ec206bc007803f1f6e025438283cf0bd60734435406780220174000838f08aa11ac0339163033a12842248297020e3d8401f84790211019e23581f708aa00441c7840d02ae13a402980c309420a5c144838d0cd246fc234881900ce3cca029c0110c2d00b624d86c70cf600b4029810d094100b6363849b1dfe021431b8011005a0dec15985bd01d3058c05d402d8d7200b204cc493052900b6042849b051a017400086c70c6e00b404f8efd19f23bfc77c814f094202ec04c409f80220e1c334836c805b02140e48637051a07dc2ea805d0002010401182df0b06095c23c860f1052193c3f887f3013e0c7c07487fd105a219c3e79021228646e42e784050db200b205dc29100f1021624d8ee50cf6126c042801100ba00dc7b391d90942014c05d810586f2124c1a440bb8cf6126c04280371ece4764250805300ba000477e8eeb1df2053c13f80990173139c38484930baa0e3411a887510ae17c4167851281330acc04c840280a7004402e8001071e11ac0298ef9089102167728011010a06e477582af00e2186a051c0710449021604282df023a004402e82b8812f0f3440c8eb10ffa450c9d081f706f502561d68469097e0b9c1b6815503ee36ec8a183e3100606743f490070811021e1a8909e80b31d2c37b8ecc8023004404a80bb02420b7c008811d00ba01640438ff1012e028c4c380e708ee0164043805d002204947f8928d0ba2128405484550c7a0f62051c0bb0279025e05d8121002201740008097091a115424b8104812f02ec008805d0002025c05d801100ba000401081070152127411d804108f2193a043c0bb002202e202cc0110cf6004405d805d0002021c02c8122810f048400880a280b30044090812501761cc42508659025200ec2b7805d000200440908125094202ec08c86590e62021c23d80e7082e0824213864d05ae3d847ec8ab7160601640418017089e0df41b59359061208ac0d98558823304641d6848d0756193400f84848233130408c848c825314240d6856b0146254205dc011024a1284090805d000201ec9378eeb055643140c18efd068e1cc42b580a30252196454884dd0926041410a8107017623c409c8892825311a4235840d08921c1c33a4125826e04947b08189055e479a092c0110252048423d8137001a1274326805d000211e40208135091a049411d80230116193c003810704160faa092c1290022039c154813705be047416b81250282013404181c51fa6096c9d341419ec204da094c137025204dc02e80010282))) (q (q (ReplayFast.packedGroup 6 0x18842458517024e15a48a38fd4804b000c93f8001004a463c7cc8465001e09b47ec89b91a4201c404681710abe0b0436d842900ea1a242f186df24d64a3405992191a9501d687e859d277a48e44864071800626e4690807f0ad2451c0f0807121fa177416086db128a10a2038c5e31b6d017634b85e521f9009601286970bca122c2c986f904961672012c06324fe00942b4800324c601c42db832106460d2c1aa84531a420d5c13887f700b901c600188871631017e001805e804b000c012806311d649fc2af84a922763f64953869308b2498c69090fd02f201c402f8003227603947ec92d506a201d41618335031e0fda03ac00306a20394117801700fe078c01c83f91cda207c73d80a104d60bc2038c003000209b416086db00e210a4059881e80e3040c0f585f306190096001806324fe226401d84cd09aa15a436f913b1fb2348401284fb01ca122c0388f8f064e0c8419280db01ae07ac02e40718006221c6074025800600948bd906880c7000c76985dd0962145c8bd86070c4e15a4012861e80bf0d2c138931480bb000c8cf82c107ee10c202cc00315a239b2029c71500a61d943ac87731591014e02987610eda2caa029cac50ea62b1a025c8c7119e14e4462403f800621940188045148a49fc510835306c6018c764821301aa1a6a013c0031dea009c01f8e691c06396c2f78e66807f3bd401380131c3e387470586510baa0f0c34a402d8ca2191474b402780064bbc0e9819d023e009c6e48e0309b2396c1c6802d11ae11444ce88891cd6209c2ca88da805b000c0eb8ca50aba2362013c00325de074c5558ef51de6000412c801317962f2470f8db51c160e3423c81111c4226743128e2308a246b4212821f1395001624b829f10fe06bc7b48004803f000c23c80410112372425b8e68802303e4001c01100a6017400080410006012c24a801f051600fc80180710f85004601680270006012c24a84fd003e1554008805d0002378402f80591c99014e02980270182012c27e805d0002017c0a840718006012c24a802d0aaa00448328de0804f012c0088003004e36d4274802d092a155402e8001106e3882025c01f016e00b40298ed10aaa017400080710abe01d4025812d04a9012e0298571005a15540388ed10abe167c02e801f016e047c94b919d0006004453986710096009c45588ad115e184c710404b80ea014c0168ed100e219c402e855f047215c42aa859f003e02dc08f9297000601ac00885250a4e068c02582b125864a7c76e803905fe04fa03ac02d00a601c4768855f252e000c02e80fd000101c603880271c3901c601680530aaa017400080c11d2a04b4749405f80a600b406082df023a007c05b867120aa270402f925280b3010401f401f803e00440138db5005a014c2aa800300ba000416f8059180e388490d84eb0295016600f8071005a014c3388ed10aaa017402c82b50ad10166016801f00a615c4338921303da155415892dd00b24a5c16f8027023a03bc2768202803f0b7c08e807100a600b40608671085602742b88ed10aaa01742cf801f088610f40f581e903c63bb41378ea700fe1a1400a800f0682036c03b401f85be0474038802d00a61554060919d0ce210ac04e857100060174000801f04de1b9c75383170d0a1a3c0b682b10c85007e03880530ae200b402e8011013a03940608353003e4574774837700ea0ac41f983f5029e0644380807d0006014c0168ed10a8e017400084e702b2000c1458d7e80fb014c01686710856367a03ac2df023a00b403a85df0bc20214886807c810b014c008802d013a03940608671085601c4001806b03560214551809a80eb014c01680c10ce210ac008848b080201d403e879f010b014c016867108560044001806b0b7e06ac04e80e5018200e41dc407d80a600b4768803b01be03840ee8faa80eb014c016848b0ce23adc03e8626803f0d4c16f811d005a014c75b85710aaa167c06086710856004494d807509161ac4272840100ee007c03ec45708c6443203bc02d00a619c4001806b002206ac2df8858803f00b40298671062a0b2494d8317018210ac04e800300d600447cc860500721ab473d807700a600b406086710856155402e80010006007c0088e9f1bde12544b14077805a014c001805d0296000203ac053005a19c418b82df023a177c2f085fd1e1200b40298011013a039406086710856000c03581ab0b7e01d479682370a0101d6029802d0ce20c5c2fe83be80e300b402982ad05be009c08e86711da241544e082390de6017c81a80c1179604546b8405f80a600b476886710472163482a8011055a4b7407285710d02131c2b48ea7087a19f43494053805a1554036402d805a000c02e8001073600b4036805f09d60b7c016811d000601c424b8f611126005400781af0526014c43f84a108de0f1c96a81170c95017e0088499005b017c01680c100e20174000807500ee0e2c74a407789ce000c24b805d24b2000203ac05f005a0304057800300d6017400080ab1d35017e01680af013a0b7c08e857100e201740008003003e00442af80751bc2310c2758ea700be368c53980bc80eb00b4060807100ba0004001849724b20044275838b1bc500b60018071092e004402e8001004e36d401684eb24b1012e4dc800f05aa017422f8465094a012c96e821f1e0d) (ReplayFast.packedGroup 6 0x387a026c0030112038c6a485630c8a352c8ce93b2809749fc00080250112202468f82811a91012693f8012803b000c03d83c08023000c012927f000212ac4138011110e0134025805b04b21b4436a804917e231442c1801c80b7000c6088bdf0a7e3032025c003009a49fc00888870da200942558827000201ec0258c111a6e0122026c00300223014001918f24fe004444380250956209c0008259012602240248b8317ae3bfc77c869280931b4436a859513ee27b429c8a1080230094255801124fe01ec336919d0092012c026800100a702246058d54809719b400080590006000412c826d104e02240258d488093000c01284ab002219b48ce8e6d009201360018011004a12ac413805b231e032c3368997007a49fc031808d019a01cc0858603009a014c1b580f280e7000c0454063800600942558011010a19b44cb803d24fe2834120806314fe03cc89e860300a50126008800324fe0094255866d009209b473685e9104e46741db804b8b2a1ce4508404980061aaa00ec9eb141214e44fa401780060b8a008c00324fe005c1368025095619dc41380010022003c01b803b137201fc60b86db05820d3c00e84df0f16012491080948093000c3c584df05821b6c0008227067e28dc1d2807c803b000c18e8a57135a168c4d4401180060094042927f002e12ac33b805b0002119478b801d057e3bac025804d00220d3411382dd0106038c00180a1057e09b402d8001086a012491087830f1628dc12c82e110ba14e44d1404980060afc136804900e607641c480d9079501ce0fa91cd12710126001800100fa396a008cf8706ce0dac02480110de62de4845404b80060afc77580a1004a02142328f1724fe09b42558677104e000403f8081182e09141a7801b20fa03245cc801103ea1e1c02580551496268c29c89ae803b000c012846524fe12ac33b801d00fe020460b8245069e006c0648b9900e64534008401d8006009400b84ab0cee49fc000804d00ee0d3421d82dd0106023c00e809705820254361861d027601d204bc0031dfa0f040c4818c811f000c026802524fe005c03b834d05ba020c2558677087621a419b82c1011e1e2c04ad2a30159023e0018337087609b40008389022e038a03bc003010a12ac33b805b1f0e0d9c1b58049003a21a40088f4f032207c2024c36b012900760018a770d76187200bc003004a12ac33b805b007a463c0248017010a01dc7c3808d067a023c00e804d1f5e0d9c1ef83ed012b4bf43d1841f0105023e06684b307b602d2046c00304624254067407780060d3c19a9095182d005e0018049231e00f401284ab104e016c00b808500ee01cc161808b8fbe3ebc60b407780ee26e44cf9094810b000c114407786ce01346d8824f173244fa00bc0030092463c01e8025095619dc413805b069e305c00b90951f5e0e0403b86c305863bf41f787a3017e01e624593230c7d0126001918f007a0094255867724fe30745068825048229fc138837d0092018c89e82c301e2000c77e918f004a12ac33b8b7904221e8a031c0030482009460b40498006209450684ab0cee0d3c1be83770706305c00a913d0092000c0c683db25c24a9c09380fb0e961aec3d14049800608f40fa864b07e2049c3ce4025800649fc00080250092018c89d8f7509563f642a78d2100b601e41368ee9183a221c77d8a7f04e200f48c78ee706fa06ec0fa8b990c4a0394042864b024e3f542458621010244f451c805300b10216001837d141e0b0c029826b1cf501e6001802500c612ac02d854f009201e401e918f010a4b540458fc721620b0c0e0833906ea41c48a3936503ea14d40d54085800649fc0008353010a0224602408b80f200f40318f75004a06f48c784ab00b6153c89d92d5066a10e41189095018a4d6c0ff807f010203940ec85350c420fdc32b861e810b009403184ab00b64b540248b7680f3000c012854f00921b6c0018063004a3dd489d854f009249fc0008079244223a4776923903e606ec07282c1074a28dc1fa807d811234ca03cc00324fe009402480631eea26342a78001063a016403e89ef00f227ea03ec0031eea44ec690854f00fa16ec4ff89a50eb60b1c1f389d480fb26347ba913b1a4201e43ac89f280f3000c7ba913b1a4214e416089ae80bf0d5c02f404b800608b40254077807a28f2037cb65043a020a025c6db0095018e001927f01f201260128037095646b477e805b0092018c28f90cf0c4a3dfc1b2835f038d018e0018efd004a3d1c77580492406053c8d684bd0956498c333807b1872014c74c8e95207e388a024c0031dfa053c8d680251e8e12ac93186670c6e3bac13f807b078205f477f8cf91df20cc44d38fd51efe076c0298e7b1d32378c03c8e94804b000c012807b10123bac8d68efd094a09fc292814f00920f040be8cf903d244ec7ba81bd066234840cd8e6d1cf63a646f18e950ca201e2024c00324fe009403d88091dd646b477e8fd90092009c15f404980061494252800110d247dc1f2811f254e09b42ce80630162314c024830b0201018e0018070804b009493f800100de07a489d8f7503ba348403f800f08c21194252926300c623ac0cd805880eb000c07140718b360242012c0250ac601be93f80108033006447d89010b4623d200cc01900dd009601284a508c21174007803b0102)) (q (ReplayFast.packedGroup 6 0x13c004800f008a00f4016802500923f6405a82230071016e2338a5e80af002402ac0510729014e00c847b093e018411d403d801219ea015c02b1ecd00be32a809880530dac2238ea6804f022402c401d805e014a009c00900ae004c00e8027057600a402a8019007a0eac249850c8027015c00480131dfe0e52009c00900ae0e54004805524de33e42508aab029e102c009849880ab0024098405380aa014a02bc00901a20062029c05300ad0136808800900990166004849a800345540004037806e000202bcaa70001015608d800080a70994000404f82260002018c031000100ae0158000805f00bc0004045808a0002005c00b00cd01267fb81808087003c27f403d80f600f2020c00f02c100fe0448018806f01140324035801e1122019c00f0805009e00783d88047003c1c8401f801e0f7200cc009004d005e027815a800718dc0018046802b1d3401682eb007e293a007c00f004d004e14880b8801f003c068839480230034026400f808600040138ef90112126a004c00900f6004c00781c9002a0004008801f006a005c0198041004601243274011801211cc00f80188013004c0048010803300dc00c845e803f003c0e4801e8027003c00a80128013003c00a80088007000c0a9404d8006034a025c00309210126001859a808f000c023403f8006043a01ec00304c500ee0018a248073000c7634035800639a2016c00300d1009e0018420804b000c33c402180060b0200bc0031c6100460018d2a801f000c0108473002e004403d80150002003c2bf80251ee63dd431b802d1cd23a5c12c8026805b003c2bf80150002005c0108473004a3dd40088f730c6e3bfc0168efd029e49bc67c80271d2639e405d8de0805b000c12b8259006a399a012c003002e00844c6800f002a00447758fc51dfa053c13f8eff19f201ec000857f0cde01bc3988025095618dc01c802d04b203dc733898f1cd100e61de83c51d3100b64f889fd0a722872012c0030e6212940f4819b1d3239b432883bd04b22852010c003002e004477f926f1df23bf403d84a709524a442b181dd028e3dfc33b40118006005c00a80010022003c2bf802109523e2c31b80251a8e34ac6a2849308450096010800f095218dc00a8001002215fc2f48549004a244c6a440218006005400080111a56003c00a800100220084012801708e615fc0168b8d0d06352c32d80271a9100b600a8001002200846a3402580060004350858d04b234ba010c003002a0004008802104b234aa010c003001e115c2398017002a0004008857f16ea34ac5bb80410ca2009c6a48f751fb24b546a58edd06a20a1c016886f0f821fd40538d1f0b1e00e40c78335004a3f141c48103022e015c0108cf28073000c00780150002004400b857f08e634ac32880271a923dd414384571a9600b443787f5014e347c2c7886b105a0dcc26d8edd16ee2dd496a85e905860094778934f06fe094c4d08333133100b60018d2b204617ac6a287010e0a157c2628d32804f449c8cb402580062ddc6958b750bd23dd46a5806f050e15143798b590e5a157c2158fed0285005e00b80150002004468891f7004d005e001801700f600540008e1f04c6040200fd1f7002a009a00cc4a7001e1afc25485f50916145c258807b0fc613ec00786bf0bea122c2588246802f005400080111a210056022924f08fa00c401f8064802302240018e03000601ac007857f002239ac7ba80590d0639a424b864d05261a9c27284eb091637242f281788023000c23c806b001e15fc2ca919710661ed4008858d171a0c742e580588023000c8cb883310c2007c73481bb220647b2007c0030022009493f800102d2003c01e8fc3231e129400b890d183a2834443824114fe09c41be8efb00320054016859b0abe158c0938e6d0072467c81a82b7227a305a016c003002a49fc008800f1f8612940128169007a463c00b890d04823bec138837d141a226401d85631cda00e4379919f1f2e40d200ac02d24fe000400a80748077000c93f8011001e3f0c252802502d200f48c78017121a30747a4824104e20df44438a0d00be226426a856900761e84379910d0b0e0634970830e80771d2c37b8078802f4884412808c802b00b4007918f00223f0c252927f007a00940b4855f0ac6005c0de890d0482000c60e8887141a29fc77d919d0002031c60b8083002a44f40dd81dd22ee051c24582210bfe066c029402d801e463c93f91f7004e004477e852500f6009477c926f0442051c24540178006158c0f1836b00fe36c4079400f80060044007855d0ac60124016927f04da00940b48001121a48843cd878d00963e649058f8701220d441a7834d002e21a40c1807b1cb6071c04192ff00aa086c13c8ce90e1239a200bc0030022003c2b1804924fe09b40128169121a4884016804b00763e649058f87069a01341a7878d0f362ba40018a5d010e061443682bd002e28da026c6af01b64c9403f404b8006000408f8070801f000c024802d24fe09b4012816900220004486866f2442498c474929d1dda1b7c91c846501221a1c007859b00fe02048a381dd246640ec15e87b28093000c93f826d004a05a400884a508ba012493185a48093000c252826d02d21e5c2d2402d8006012493f800104b209b4012801100961294026807b005a00745018df70b06) (q (ReplayFast.packedGroup 4 0x1ac0084003801219ec000800300321d340098005081a105c14f800b0029001609887030032195400985cd0baa1714990400380260014001827f0032003c24e84e7005d0016001800f0032003424f86490e9a152c39c8017001a0adc02940038002000c0028efd0035000e00080050026000c00dc03f082d000e00980190e9a000c006800f093e014c2a586490e720adc00bcea5094221f441d87768007000c009814f001e173400c849d0caa194c7bd40038026000c002400f807e0012001c03f00050016009804500320154036800d1fb244ec03f8021037600c400e8f57000a3a9a005c0010ac9000e00084170e061272000c0090006000400980168007000400c8eff004d000601880451eae015c015803d001200640008465099e000c01680250ac201247ec807f010200ec0df86210916147c28e800501d600a48fd400581ce128c00f80050959000e02b800108ca133c264803d0012003c0228f570056011c3a6806d1fda01fc040821d035e06fc02e80b5146a006c316857b0ba23e3c02180e7094612b45398497208900060008009001e115c005806d007a15e402b80451fb23fb403f88f9037e02d400d400180ae00f400480030056117c23080370002132478c84450072016c026804e80b7087c010404f947e016c523403980ae) (ReplayFast.packedGroup 2 0x2433d800100320224007400180060004003804b00261734022808100fe0b240d780550376139c020800b000a003a005c04d006a3e14011400780da0034000840d0032004c0268417000e022402280510756002c03f400f80260162005c001006606bc0dd887f06f100160008005001a097443f8498800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30572 : (runProg 6 (evenMask 217) (s30572,get4 s30572 0) p30572).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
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
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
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
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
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
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h35 h44 h47 h52 h71 h85 h98 h99 h102 h103 h108 h111 h116
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u47 (R u37 (R u35 Z1969 35) 37) 47)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s30572 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3521,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z872 65),Z5403,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u27 Z1559 27),(R (R Z6465 u44 44) u108 108),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2792,Z7426,Z2792,Z2792⟩⟩,⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),Z3824,(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103)⟩,⟨(R u21 Z1096 21),Z5591,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u37 Z1875 37),Z6762,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u57 Z2917 57),(R (R Z7800 u44 44) u108 108),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z560,Z5051,Z560,Z560⟩,⟨Z1234,Z5847,Z1234,Z1234⟩,⟨Z2339,(R (R Z6925 u44 44) u108 108),Z2339,Z2339⟩,Z3158⟩,⟨⟨Z701,Z5247,Z701,Z701⟩,⟨(R u91 Z1427 91),Z6094,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u52 Z2552 52),Z7209,(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3294⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3604,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z924,Z5430,Z924,Z924⟩,⟨Z1606,(R (R Z6602 u44 44) u108 108),Z1606,Z1606⟩,⟨Z2836,(R (R Z7472 u44 44) u108 108),Z2836,Z2836⟩⟩,⟨⟨Z406,Z3884,Z406,Z406⟩,⟨Z1112,Z5691,Z1112,Z1112⟩,⟨(R u8 Z2031 8),(R (R Z6786 u44 44) u108 108),(R u8 Z2031 8),(R u8 Z2031 8)⟩,(R u121 Z2944 121)⟩,⟨⟨(R Z614 u108 108),Z5087,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5867,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2365,Z6956,Z2365,Z2365⟩,Z3199⟩,⟨⟨Z717,Z5318,Z717,Z717⟩,⟨Z1500,Z6248,Z1500,Z1500⟩,⟨(R u52 Z2648 52),(R (R Z7275 u44 44) u108 108),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3312⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3670,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨(R u91 Z970 91),Z5472,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1648,(R (R Z6647 u44 44) u108 108),Z1648,Z1648⟩,⟨(R u52 Z2864 52),Z7540,(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨Z480,Z4950,Z480,Z480⟩,⟨(R Z1144 u85 85),Z5748,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2136,Z6826,Z2136,Z2136⟩,(R u121 Z2981 121)⟩,⟨⟨Z657,Z5146,Z657,Z657⟩,⟨Z1355,Z5984,Z1355,Z1355⟩,⟨(R u47 Z2401 47),Z7014,(R u47 Z2401 47),(R u47 Z2401 47)⟩,Z3246⟩,⟨⟨(R u71 Z758 71),Z5340,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1516,Z6317,Z1516,Z1516⟩,⟨(R u52 Z2664 52),Z7317,(R u52 Z2664 52),(R u52 Z2664 52)⟩,Z3353⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3756,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1026,Z5500,Z1026,Z1026⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z6720,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2887,Z7661,Z2887,Z2887⟩⟩,⟨⟨Z509,Z5006,Z509,Z509⟩,⟨(R u8 Z1204 8),Z5785,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R (R Z2220 u99 99) u108 108),Z6881,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,(R Z3100 u116 116)⟩,⟨⟨Z680,Z5187,Z680,Z680⟩,⟨(R u91 Z1390 91),Z6040,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2477,Z7182,Z2477,Z2477⟩,Z3274⟩,⟨⟨Z810,Z5372,Z810,Z810⟩,⟨Z1538,Z6358,Z1538,Z1538⟩,⟨(R u101 Z2734 101),(R (R Z7381 u44 44) u108 108),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3539,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z904,Z5407,Z904,Z904⟩,⟨(R u27 Z1566 27),Z6472,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2802 u102 102),Z7432,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u8 Z365 8),Z3835,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u21 Z1100 21),Z5604,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z1901 101),Z6767,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2932 121),Z7806,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z588 u44 44),Z5066,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1242,Z5851,Z1242,Z1242⟩,⟨Z2348,Z6932,Z2348,Z2348⟩,Z3178⟩,⟨⟨Z705,Z5273,Z705,Z705⟩,⟨Z1446,Z6170,Z1446,Z1446⟩,⟨(R u98 Z2577 98),(R (R Z7231 u44 44) u108 108),(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3300⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z929,Z5441,Z929,Z929⟩,⟨Z1626,Z6608,Z1626,Z1626⟩,⟨Z2845,Z7478,Z2845,Z2845⟩⟩,⟨⟨(R u65 Z434 65),Z4908,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1132,Z5704,Z1132,Z1132⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),Z6792,(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,(R u57 Z2950 57)⟩,⟨⟨Z618,Z5098,Z618,Z618⟩,⟨Z1319,Z5871,Z1319,Z1319⟩,⟨Z2374,Z6974,Z2374,Z2374⟩,Z3204⟩,⟨⟨Z721,Z5322,Z721,Z721⟩,⟨Z1504,(R (R Z6268 u44 44) u108 108),Z1504,Z1504⟩,⟨(R u52 Z2652 52),Z7281,(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3316⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3692,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z979 91),Z5487,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1652,Z6664,Z1652,Z1652⟩,⟨Z2868,(R (R Z7546 u44 44) u108 108),Z2868,Z2868⟩⟩,⟨⟨Z489,Z4960,Z489,Z489⟩,⟨Z1148,Z5752,Z1148,Z1148⟩,⟨(R u98 Z2148 98),Z6836,(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R Z668 u69 69),Z5165,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1377 27),Z6000,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u47 Z2437 47),(R (R Z7020 u44 44) u108 108),(R u47 Z2437 47),(R u47 Z2437 47)⟩,(R Z3262 u111 111)⟩,⟨⟨Z777,Z5350,Z777,Z777⟩,⟨Z1520,(R (R Z6322 u44 44) u108 108),Z1520,Z1520⟩,⟨(R u52 Z2668 52),(R (R Z7336 u44 44) u108 108),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3376⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3799,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1036,Z5505,Z1036,Z1036⟩,⟨(R u35 Z1785 35),Z6728,(R u35 Z1785 35),(R u35 Z1785 35)⟩,⟨Z2894,(R (R Z7670 u44 44) u108 108),Z2894,Z2894⟩⟩,⟨⟨(R u27 Z515 27),Z5011,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u8 Z1211 8),Z5805,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u37 Z2285 37),Z6902,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u57 Z3106 57)⟩,⟨⟨Z684,Z5191,Z684,Z684⟩,⟨Z1394,Z6054,Z1394,Z1394⟩,⟨(R (R Z2484 u108 108) u111 111),Z7188,(R (R Z2484 u108 108) u111 111),(R (R Z2484 u108 108) u111 111)⟩,Z3278⟩,⟨⟨Z819,Z5379,Z819,Z819⟩,⟨Z1542,(R (R Z6374 u44 44) u108 108),Z1542,Z1542⟩,⟨Z2753,Z7387,Z2753,Z2753⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3574,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z910,Z5411,Z910,Z910⟩,⟨(R u91 Z1585 91),Z6488,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2806,Z7442,Z2806,Z2806⟩⟩,⟨⟨(R u8 Z369 8),Z3859,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u21 Z1104 21),Z5636,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 Z1909 37),Z6773,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨(R u121 Z2936 121),(R (R Z7820 u44 44) u108 108),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z593,Z5075,Z593,Z593⟩,⟨(R Z1250 u72 72),Z5857,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2353,(R (R Z6939 u44 44) u108 108),Z2353,Z2353⟩,Z3188⟩,⟨⟨Z709,Z5303,Z709,Z709⟩,⟨Z1470,Z6190,Z1470,Z1470⟩,⟨(R Z2589 u116 116),Z7242,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3304⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3645,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z933,Z5459,Z933,Z933⟩,⟨Z1640,Z6624,Z1640,Z1640⟩,⟨(R Z2856 u103 103),(R (R Z7505 u44 44) u108 108),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R u65 Z447 65),Z4935,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1136,Z5721,Z1136,Z1136⟩,⟨(R u121 Z2096 121),(R (R Z6799 u44 44) u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2973 121)⟩,⟨⟨(R Z640 u5 5),Z5116,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1330,Z5962,Z1330,Z1330⟩,⟨(R Z2380 u102 102),Z6980,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3208⟩,⟨⟨Z725,Z5329,Z725,Z725⟩,⟨Z1508,Z6290,Z1508,Z1508⟩,⟨(R u52 Z2656 52),Z7293,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3323⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3743,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z989,Z5491,Z989,Z989⟩,⟨Z1656,Z6704,Z1656,Z1656⟩,⟨(R u52 Z2872 52),Z7554,(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨Z497,Z4979,Z497,Z497⟩,⟨(R Z1173 u7 7),Z5774,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u98 Z2161 98),Z6860,(R u98 Z2161 98),(R u98 Z2161 98)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z672,Z5176,Z672,Z672⟩,⟨(R u91 Z1381 91),Z6018,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u47 Z2444 47),Z7034,(R u47 Z2444 47),(R u47 Z2444 47)⟩,Z3266⟩,⟨⟨(R u8 Z786 8),Z5359,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1527,Z6328,Z1527,Z1527⟩,⟨Z2700,Z7351,Z2700,Z2700⟩,Z3395⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z3814,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1040 u116 116),Z5538,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R u35 (R Z1791 u33 33) 35) u39 39),Z6749,(R (R u35 (R Z1791 u33 33) 35) u39 39),(R (R u35 (R Z1791 u33 33) 35) u39 39)⟩,⟨Z2901,Z7676,Z2901,Z2901⟩⟩,⟨⟨(R u91 Z544 91),Z5040,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1219,Z5828,Z1219,Z1219⟩,⟨(R u101 Z2307 101),Z6909,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3136 121)⟩,⟨⟨Z688,Z5204,Z688,Z688⟩,⟨(R u27 Z1400 27),Z6070,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u121 Z2516 121),(R (R Z7195 u44 44) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3282⟩,⟨⟨(R Z827 u72 72),Z5395,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1546,Z6396,Z1546,Z1546⟩,⟨Z2778,Z7399,Z2778,Z2778⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3598,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z918,Z5415,Z918,Z918⟩,⟨(R u91 Z1592 91),Z6512,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2827 u39 39),Z7466,(R Z2827 u39 39),(R Z2827 u39 39)⟩⟩,⟨⟨(R u8 Z373 8),Z3868,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨Z1108,Z5656,Z1108,Z1108⟩,⟨Z2011,Z6779,Z2011,Z2011⟩,⟨(R u121 Z2940 121),(R (R Z7831 u44 44) u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z605,Z5083,Z605,Z605⟩,⟨Z1254,Z5861,Z1254,Z1254⟩,⟨Z2358,Z6947,Z2358,Z2358⟩,Z3195⟩,⟨⟨Z713,Z5314,Z713,Z713⟩,⟨(R Z1495 u85 85),Z6222,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R (R Z2641 u99 99) u116 116),Z7269,(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,Z3308⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3663,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u27 Z945 27),Z5463,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1644,(R (R Z6642 u44 44) u108 108),Z1644,Z1644⟩,⟨(R u52 Z2860 52),Z7516,(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨Z471,Z4946,Z471,Z471⟩,⟨Z1140,Z5737,Z1140,Z1140⟩,⟨(R u121 Z2109 121),Z6805,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2977 121)⟩,⟨⟨Z647,Z5127,Z647,Z647⟩,⟨Z1347,Z5970,Z1347,Z1347⟩,⟨(R u47 Z2388 47),Z6990,(R u47 Z2388 47),(R u47 Z2388 47)⟩,(R u47 Z3219 47)⟩,⟨⟨Z751,Z5336,Z751,Z751⟩,⟨Z1512,Z6302,Z1512,Z1512⟩,⟨(R u52 Z2660 52),Z7304,(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3337⟩⟩,⟨⟨⟨Z175,Z3750,Z175,Z175⟩,⟨(R u52 Z1008 52),Z5495,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u98 Z1753 98),Z6715,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u52 Z2876 52),Z7566,(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨Z504,Z4995,Z504,Z504⟩,⟨(R u71 Z1193 71),Z5780,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z2170,(R (R Z6867 u44 44) u108 108),Z2170,Z2170⟩,(R u52 Z3070 52)⟩,⟨⟨Z676,Z5181,Z676,Z676⟩,⟨(R u91 Z1385 91),Z6026,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2451,Z7176,Z2451,Z2451⟩,Z3270⟩,⟨⟨Z804,Z5368,Z804,Z804⟩,⟨Z1533,Z6346,Z1533,Z1533⟩,⟨(R u37 Z2714 37),Z7375,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3417⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z3820,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5570,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u52 (R u35 Z1828 35) 52),Z6756,(R u52 (R u35 Z1828 35) 52),(R u52 (R u35 Z1828 35) 52)⟩,⟨(R Z2908 u116 116),(R (R Z7716 u44 44) u108 108),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u91 Z554 91),Z5045,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1228,Z5841,Z1228,Z1228⟩,⟨(R u101 Z2322 101),Z6916,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3143 121)⟩,⟨⟨Z695,Z5217,Z695,Z695⟩,⟨(R u91 Z1423 91),Z6078,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u121 Z2529 121),Z7201,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3290⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5399,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1550,Z6461,Z1550,Z1550⟩,⟨Z2783,Z7405,Z2783,Z2783⟩,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3522,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z878 u85 85),Z5404,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1560 27),(R (R Z6466 u44 44) u108 108),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2794,(R (R Z7427 u44 44) u108 108),Z2794,Z2794⟩⟩,⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),Z3825,(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103)⟩,⟨(R u21 Z1097 21),Z5594,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u37 Z1876 37),Z6763,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u57 Z2929 57),(R (R Z7801 u44 44) u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z565,Z5052,Z565,Z565⟩,⟨Z1236,Z5848,Z1236,Z1236⟩,⟨Z2341,Z6926,Z2341,Z2341⟩,Z3172⟩,⟨⟨Z702,Z5256,Z702,Z702⟩,⟨(R u91 Z1428 91),Z6096,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u52 Z2554 52),Z7212,(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3295⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z925,Z5431,Z925,Z925⟩,⟨Z1620,(R (R Z6603 u44 44) u108 108),Z1620,Z1620⟩,⟨Z2837,(R (R Z7473 u44 44) u108 108),Z2837,Z2837⟩⟩,⟨⟨(R u1 Z408 1),Z3888,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1113,Z5696,Z1113,Z1113⟩,⟨(R Z2032 u39 39),Z6787,(R Z2032 u39 39),(R Z2032 u39 39)⟩,(R u121 Z2945 121)⟩,⟨⟨(R Z615 u108 108),Z5089,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5868,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2367,Z6957,Z2367,Z2367⟩,Z3200⟩,⟨⟨Z718,Z5319,Z718,Z718⟩,⟨Z1501,Z6250,Z1501,Z1501⟩,⟨(R u52 Z2649 52),(R (R Z7276 u44 44) u108 108),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3313⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3689,(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,⟨(R u91 Z971 91),Z5477,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1649,(R (R Z6648 u44 44) u108 108),Z1649,Z1649⟩,⟨(R u52 Z2865 52),Z7543,(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨Z481,Z4951,Z481,Z481⟩,⟨(R Z1145 u85 85),Z5749,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R Z2139 u34 34) u44 44),Z6827,(R (R Z2139 u34 34) u44 44),(R (R Z2139 u34 34) u44 44)⟩,(R u121 Z2982 121)⟩,⟨⟨Z660,Z5147,Z660,Z660⟩,⟨Z1356,Z5986,Z1356,Z1356⟩,⟨(R u47 (R Z2403 u39 39) 47),Z7015,(R u47 (R Z2403 u39 39) 47),(R u47 (R Z2403 u39 39) 47)⟩,(R Z3258 u111 111)⟩,⟨⟨(R u71 Z761 71),Z5341,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1517,Z6318,Z1517,Z1517⟩,⟨(R u52 Z2665 52),Z7318,(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3372⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3763,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1027,Z5502,Z1027,Z1027⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6723,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2888,Z7664,Z2888,Z2888⟩⟩,⟨⟨Z510,Z5008,Z510,Z510⟩,⟨Z1206,Z5792,Z1206,Z1206⟩,⟨(R (R (R Z2221 u99 99) u108 108) u111 111),Z6882,(R (R (R Z2221 u99 99) u108 108) u111 111),(R (R (R Z2221 u99 99) u108 108) u111 111)⟩,(R Z3101 u108 108)⟩,⟨⟨Z681,Z5188,Z681,Z681⟩,⟨(R u91 Z1391 91),Z6042,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2481,Z7185,Z2481,Z2481⟩,Z3275⟩,⟨⟨Z813,Z5376,Z813,Z813⟩,⟨Z1539,Z6369,Z1539,Z1539⟩,⟨(R u101 Z2738 101),(R (R Z7382 u44 44) u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3545,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z906,Z5408,Z906,Z906⟩,⟨(R u27 Z1570 27),Z6482,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2803 u102 102),(R (R Z7437 u44 44) u108 108),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u8 Z366 8),Z3841,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u21 Z1101 21),Z5606,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),Z6768,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,⟨(R u121 Z2933 121),Z7807,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z589 u44 44),Z5069,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1245,Z5852,Z1245,Z1245⟩,⟨Z2350,Z6934,Z2350,Z2350⟩,Z3180⟩,⟨⟨Z706,Z5294,Z706,Z706⟩,⟨Z1447,Z6174,Z1447,Z1447⟩,⟨(R u98 Z2584 98),Z7232,(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3301⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z930,Z5443,Z930,Z930⟩,⟨Z1629,Z6618,Z1629,Z1629⟩,⟨Z2847,Z7486,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z437 65),Z4916,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1133,Z5705,Z1133,Z1133⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),Z6794,(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,(R u57 Z2951 57)⟩,⟨⟨Z621,Z5100,Z621,Z621⟩,⟨Z1321,Z5872,Z1321,Z1321⟩,⟨(R Z2376 u102 102),(R (R Z6975 u44 44) u108 108),(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3205⟩,⟨⟨Z722,Z5323,Z722,Z722⟩,⟨Z1505,Z6270,Z1505,Z1505⟩,⟨(R u52 Z2653 52),Z7282,(R u52 Z2653 52),(R u52 Z2653 52)⟩,Z3317⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3694,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 Z980 91),Z5488,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1653,Z6666,Z1653,Z1653⟩,⟨Z2869,(R (R Z7549 u44 44) u108 108),Z2869,Z2869⟩⟩,⟨⟨Z492,Z4962,Z492,Z492⟩,⟨(R u21 Z1152 21),Z5763,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2150,Z6837,Z2150,Z2150⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z669 u69 69),Z5171,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1378 91),(R (R Z6002 u44 44) u108 108),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u47 Z2438 47),(R (R Z7021 u44 44) u108 108),(R u47 Z2438 47),(R u47 Z2438 47)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u8 Z782 8),Z5352,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1521,(R (R Z6324 u44 44) u108 108),Z1521,Z1521⟩,⟨(R u52 Z2670 52),Z7337,(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3378⟩⟩,⟨⟨⟨Z247,Z3810,Z247,Z247⟩,⟨(R Z1037 u116 116),Z5506,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u39 39),Z6729,(R (R u35 (R Z1786 u33 33) 35) u39 39),(R (R u35 (R Z1786 u33 33) 35) u39 39)⟩,⟨Z2895,(R (R Z7671 u44 44) u108 108),Z2895,Z2895⟩⟩,⟨⟨(R u27 Z518 27),Z5016,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u8 Z1213 8),Z5813,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u47 (R u37 Z2291 37) 47),Z6903,(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,(R u57 Z3112 57)⟩,⟨⟨Z685,Z5192,Z685,Z685⟩,⟨(R u27 Z1397 27),Z6056,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2485 u111 111),Z7190,(R Z2485 u111 111),(R Z2485 u111 111)⟩,Z3279⟩,⟨⟨Z822,Z5391,Z822,Z822⟩,⟨Z1543,(R (R Z6376 u44 44) u108 108),Z1543,Z1543⟩,⟨Z2775,Z7395,Z2775,Z2775⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z913,Z5412,Z913,Z913⟩,⟨(R u91 Z1586 91),(R (R Z6506 u44 44) u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2811,(R (R Z7461 u44 44) u108 108),Z2811,Z2811⟩⟩,⟨⟨(R u8 Z370 8),Z3861,(R u8 Z370 8),(R u8 Z370 8)⟩,⟨(R u21 Z1105 21),Z5643,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1913 37),Z6776,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u121 Z2937 121),(R (R Z7821 u44 44) u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z596,Z5076,Z596,Z596⟩,⟨(R Z1251 u72 72),Z5858,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2354,Z6940,Z2354,Z2354⟩,Z3192⟩,⟨⟨Z710,Z5308,Z710,Z710⟩,⟨Z1476,Z6202,Z1476,Z1476⟩,⟨Z2594,Z7246,Z2594,Z2594⟩,Z3305⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3649,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z934,Z5460,Z934,Z934⟩,⟨Z1641,Z6626,Z1641,Z1641⟩,⟨(R Z2857 u103 103),Z7506,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u65 Z450 65),Z4938,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1137,Z5734,Z1137,Z1137⟩,⟨(R u121 Z2100 121),Z6800,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z642 u5 5),Z5120,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1331,Z5964,Z1331,Z1331⟩,⟨(R Z2381 u102 102),(R (R Z6985 u44 44) u108 108),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3209⟩,⟨⟨Z727,Z5333,Z727,Z727⟩,⟨Z1509,Z6292,Z1509,Z1509⟩,⟨(R u52 Z2657 52),Z7299,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3325⟩⟩,⟨⟨⟨Z149,Z3746,Z149,Z149⟩,⟨(R u52 Z1002 52),Z5492,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1657,Z6706,Z1657,Z1657⟩,⟨Z2873,Z7555,Z2873,Z2873⟩⟩,⟨⟨Z498,Z4980,Z498,Z498⟩,⟨(R u71 Z1180 71),Z5775,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨Z2162,Z6861,Z2162,Z2162⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z673,Z5177,Z673,Z673⟩,⟨(R u91 Z1382 91),Z6020,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u47 Z2445 47),Z7035,(R u47 Z2445 47),(R u47 Z2445 47)⟩,Z3267⟩,⟨⟨(R u8 Z794 8),Z5361,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1528,Z6338,Z1528,Z1528⟩,⟨(R u37 Z2703 37),(R (R Z7370 u44 44) u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3412⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3816,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R Z1041 u116 116),Z5546,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1818,Z6750,Z1818,Z1818⟩,⟨Z2905,(R (R Z7705 u44 44) u108 108),Z2905,Z2905⟩⟩,⟨⟨(R u91 Z546 91),Z5042,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u8 Z1220 8),Z5833,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u101 Z2310 101),(R (R Z6910 u44 44) u108 108),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3137 121)⟩,⟨⟨Z689,Z5206,Z689,Z689⟩,⟨(R u27 Z1404 27),Z6072,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u121 Z2519 121),Z7196,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3283⟩,⟨⟨(R Z828 u72 72),Z5396,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1547,Z6398,Z1547,Z1547⟩,⟨Z2779,Z7400,Z2779,Z2779⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3599,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z920,Z5416,Z920,Z920⟩,⟨(R u91 Z1596 91),Z6522,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2829 u39 39),Z7467,(R Z2829 u39 39),(R Z2829 u39 39)⟩⟩,⟨⟨(R u8 (R Z374 u7 7) 8),Z3875,(R u8 (R Z374 u7 7) 8),(R u8 (R Z374 u7 7) 8)⟩,⟨Z1109,Z5659,Z1109,Z1109⟩,⟨(R u8 Z2026 8),Z6781,(R u8 Z2026 8),(R u8 Z2026 8)⟩,⟨(R u121 Z2941 121),(R (R Z7832 u44 44) u108 108),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z608,Z5084,Z608,Z608⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5862,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2359,Z6948,Z2359,Z2359⟩,Z3196⟩,⟨⟨Z714,Z5315,Z714,Z714⟩,⟨Z1496,Z6234,Z1496,Z1496⟩,⟨(R Z2642 u116 116),Z7270,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3309⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3665,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u27 Z954 27),Z5466,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1645,(R (R Z6644 u44 44) u108 108),Z1645,Z1645⟩,⟨Z2861,Z7519,Z2861,Z2861⟩⟩,⟨⟨Z472,Z4947,Z472,Z472⟩,⟨Z1141,Z5741,Z1141,Z1141⟩,⟨(R Z2112 u97 97),Z6821,(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 Z2978 121)⟩,⟨⟨Z648,Z5134,Z648,Z648⟩,⟨Z1348,Z5972,Z1348,Z1348⟩,⟨(R u47 Z2389 47),(R (R Z7009 u44 44) u108 108),(R u47 Z2389 47),(R u47 Z2389 47)⟩,(R u47 Z3221 47)⟩,⟨⟨(R u71 Z752 71),Z5337,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1513,Z6304,Z1513,Z1513⟩,⟨(R u52 Z2661 52),Z7309,(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3341⟩⟩,⟨⟨⟨Z181,Z3752,Z181,Z181⟩,⟨Z1016,Z5496,Z1016,Z1016⟩,⟨(R u98 Z1754 98),Z6716,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u52 Z2877 52),(R (R Z7636 u44 44) u108 108),(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨Z506,Z4997,Z506,Z506⟩,⟨(R u71 Z1194 71),Z5782,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u47 (R u35 Z2188 35) 47),(R (R Z6868 u44 44) u108 108),(R u47 (R u35 Z2188 35) 47),(R u47 (R u35 Z2188 35) 47)⟩,(R Z3075 u44 44)⟩,⟨⟨Z677,Z5183,Z677,Z677⟩,⟨(R u91 Z1387 91),Z6028,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2455,Z7177,Z2455,Z2455⟩,Z3271⟩,⟨⟨Z806,Z5369,Z806,Z806⟩,⟨Z1534,Z6348,Z1534,Z1534⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7376,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3418⟩⟩,⟨⟨⟨(R u71 Z343 71),Z3821,(R u71 Z343 71),(R u71 Z343 71)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5571,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u52 Z1837 52),(R (R Z6757 u44 44) u108 108),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2909,(R (R Z7717 u44 44) u108 108),Z2909,Z2909⟩⟩,⟨⟨(R u91 Z555 91),Z5047,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1229,Z5843,Z1229,Z1229⟩,⟨(R Z2325 u111 111),Z6920,(R Z2325 u111 111),(R Z2325 u111 111)⟩,(R u121 Z3144 121)⟩,⟨⟨Z698,Z5218,Z698,Z698⟩,⟨(R u91 Z1424 91),Z6080,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u121 Z2532 121),Z7204,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3291⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5400,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1551,Z6462,Z1551,Z1551⟩,⟨Z2784,Z7408,Z2784,Z2784⟩,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3524,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z883,Z5405,Z883,Z883⟩,⟨(R u27 Z1564 27),(R (R Z6468 u44 44) u108 108),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2797,Z7428,Z2797,Z2797⟩⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z3830,(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R u21 Z1098 21),Z5596,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z1885 37),Z6764,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2930 121),(R (R Z7802 u44 44) u108 108),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z567,Z5053,Z567,Z567⟩,⟨Z1238,Z5849,Z1238,Z1238⟩,⟨Z2342,Z6929,Z2342,Z2342⟩,Z3173⟩,⟨⟨Z703,Z5264,Z703,Z703⟩,⟨(R u91 Z1429 91),Z6098,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u98 Z2573 98),Z7214,(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3296⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3614,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z926,Z5432,Z926,Z926⟩,⟨Z1621,(R (R Z6604 u44 44) u108 108),Z1621,Z1621⟩,⟨Z2839,Z7476,Z2839,Z2839⟩⟩,⟨⟨(R u1 Z411 1),Z3890,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1114,Z5700,Z1114,Z1114⟩,⟨Z2054,Z6790,Z2054,Z2054⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z616 u108 108),Z5090,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5869,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2368,Z6958,Z2368,Z2368⟩,Z3201⟩,⟨⟨Z719,Z5320,Z719,Z719⟩,⟨Z1502,Z6262,Z1502,Z1502⟩,⟨(R u52 Z2650 52),(R (R Z7277 u44 44) u108 108),(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3314⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3690,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u91 Z973 91),Z5481,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1650,(R (R Z6650 u44 44) u108 108),Z1650,Z1650⟩,⟨(R u52 Z2866 52),Z7544,(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨Z484,Z4958,Z484,Z484⟩,⟨(R Z1146 u85 85),Z5750,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R Z2140 u44 44),(R (R Z6832 u44 44) u108 108),(R Z2140 u44 44),(R Z2140 u44 44)⟩,Z2998⟩,⟨⟨(R Z665 u69 69),Z5159,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1357,Z5988,Z1357,Z1357⟩,⟨(R u47 (R Z2406 u39 39) 47),(R (R Z7016 u44 44) u108 108),(R u47 (R Z2406 u39 39) 47),(R u47 (R Z2406 u39 39) 47)⟩,Z3259⟩,⟨⟨(R u71 Z764 71),Z5346,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1518,Z6319,Z1518,Z1518⟩,⟨(R u52 Z2666 52),Z7319,(R u52 Z2666 52),(R u52 Z2666 52)⟩,Z3373⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3793,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1029,Z5503,Z1029,Z1029⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R Z6724 u44 44) u108 108),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2889,Z7665,Z2889,Z2889⟩⟩,⟨⟨Z511,Z5009,Z511,Z511⟩,⟨(R u8 Z1207 8),Z5796,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2276,Z6883,Z2276,Z2276⟩,(R (R Z3102 u108 108) u116 116)⟩,⟨⟨Z682,Z5189,Z682,Z682⟩,⟨(R u91 Z1392 91),Z6044,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2482 u108 108) u111 111),Z7186,(R (R Z2482 u108 108) u111 111),(R (R Z2482 u108 108) u111 111)⟩,Z3276⟩,⟨⟨Z815,Z5377,Z815,Z815⟩,⟨Z1540,Z6370,Z1540,Z1540⟩,⟨(R u101 Z2740 101),Z7385,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3564,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z908,Z5409,Z908,Z908⟩,⟨(R u91 Z1580 91),Z6484,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2804 u102 102),Z7438,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u8 Z367 8),Z3854,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u21 Z1102 21),Z5613,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1907 37),Z6771,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R u121 Z2934 121),Z7815,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z590 u44 44),Z5072,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1248 u72 72),Z5853,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2351,Z6935,Z2351,Z2351⟩,Z3186⟩,⟨⟨Z707,Z5296,Z707,Z707⟩,⟨(R u21 Z1455 21),Z6186,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u98 Z2586 98),Z7236,(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3302⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3642,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z931,Z5450,Z931,Z931⟩,⟨Z1631,Z6620,Z1631,Z1631⟩,⟨(R Z2853 u103 103),Z7488,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R u65 Z441 65),Z4917,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1134,Z5712,Z1134,Z1134⟩,⟨(R u57 Z2067 57),Z6795,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z2953 57)⟩,⟨⟨Z624,Z5101,Z624,Z624⟩,⟨Z1324,Z5954,Z1324,Z1324⟩,⟨(R Z2377 u102 102),Z6976,(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3206⟩,⟨⟨Z723,Z5324,Z723,Z723⟩,⟨Z1506,Z6282,Z1506,Z1506⟩,⟨(R u52 Z2654 52),Z7290,(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3319⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3708,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z982 91),Z5489,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1654,Z6670,Z1654,Z1654⟩,⟨(R u52 Z2870 52),(R (R Z7550 u44 44) u108 108),(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨Z495,Z4963,Z495,Z495⟩,⟨(R u21 Z1161 21),Z5764,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u98 Z2152 98),(R (R Z6856 u44 44) u108 108),(R u98 Z2152 98),(R u98 Z2152 98)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z670 u69 69),Z5172,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1379 91),(R (R Z6004 u44 44) u108 108),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u47 Z2439 47),Z7024,(R u47 Z2439 47),(R u47 Z2439 47)⟩,Z3264⟩,⟨⟨Z783,Z5353,Z783,Z783⟩,⟨Z1524,Z6325,Z1524,Z1524⟩,⟨(R u52 Z2672 52),(R (R Z7346 u44 44) u108 108),(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3380⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3811,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R Z1038 u116 116),Z5507,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R u35 (R Z1787 u33 33) 35) u39 39),Z6730,(R (R u35 (R Z1787 u33 33) 35) u39 39),(R (R u35 (R Z1787 u33 33) 35) u39 39)⟩,⟨Z2899,(R (R Z7672 u44 44) u108 108),Z2899,Z2899⟩⟩,⟨⟨(R u27 Z522 27),Z5017,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u8 Z1215 8),Z5819,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u37 Z2294 37),Z6905,(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u57 Z3118 57)⟩,⟨⟨Z686,Z5196,Z686,Z686⟩,⟨(R u27 Z1398 27),Z6058,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R Z2486 u108 108) u111 111),Z7191,(R (R Z2486 u108 108) u111 111),(R (R Z2486 u108 108) u111 111)⟩,Z3280⟩,⟨⟨(R Z824 u72 72),Z5392,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1544,Z6378,Z1544,Z1544⟩,⟨Z2776,Z7396,Z2776,Z2776⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3579,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z914,Z5413,Z914,Z914⟩,⟨(R u91 Z1590 91),(R (R Z6508 u44 44) u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2813,Z7462,Z2813,Z2813⟩⟩,⟨⟨(R u8 Z371 8),Z3863,(R u8 Z371 8),(R u8 Z371 8)⟩,⟨Z1106,Z5648,Z1106,Z1106⟩,⟨(R u37 Z1914 37),Z6777,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R u121 Z2938 121),(R (R Z7822 u44 44) u108 108),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z602,Z5077,Z602,Z602⟩,⟨(R Z1252 u72 72),Z5859,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2355,Z6943,Z2355,Z2355⟩,Z3193⟩,⟨⟨Z711,Z5309,Z711,Z711⟩,⟨Z1483,Z6204,Z1483,Z1483⟩,⟨(R u52 (R u35 Z2600 35) 52),(R (R Z7265 u44 44) u108 108),(R u52 (R u35 Z2600 35) 52),(R u52 (R u35 Z2600 35) 52)⟩,Z3306⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3651,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z935,Z5461,Z935,Z935⟩,⟨Z1642,Z6628,Z1642,Z1642⟩,⟨(R Z2858 u103 103),Z7509,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z455,Z4941,Z455,Z455⟩,⟨Z1138,Z5735,Z1138,Z1138⟩,⟨(R u121 Z2102 121),Z6803,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2975 121)⟩,⟨⟨(R Z643 u5 5),Z5123,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1344,Z5966,Z1344,Z1344⟩,⟨(R u47 Z2383 47),Z6986,(R u47 Z2383 47),(R u47 Z2383 47)⟩,Z3210⟩,⟨⟨(R u47 Z728 47),Z5334,(R u47 Z728 47),(R u47 Z728 47)⟩,⟨Z1510,Z6294,Z1510,Z1510⟩,⟨(R u52 Z2658 52),(R (R Z7300 u44 44) u108 108),(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3326⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3747,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u52 Z1004 52),Z5493,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨Z1658,Z6712,Z1658,Z1658⟩,⟨Z2874,Z7564,Z2874,Z2874⟩⟩,⟨⟨Z500,Z4989,Z500,Z500⟩,⟨(R u71 Z1182 71),Z5776,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u98 Z2163 98),(R (R Z6863 u44 44) u108 108),(R u98 Z2163 98),(R u98 Z2163 98)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z674,Z5179,Z674,Z674⟩,⟨(R u91 Z1383 91),Z6022,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2449,Z7036,Z2449,Z2449⟩,Z3268⟩,⟨⟨(R u8 Z795 8),Z5366,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1529,Z6340,Z1529,Z1529⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7371,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3413⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3817,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5568,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u52 (R u35 Z1824 35) 52),Z6752,(R u52 (R u35 Z1824 35) 52),(R u52 (R u35 Z1824 35) 52)⟩,⟨(R Z2906 u116 116),(R (R Z7712 u44 44) u108 108),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R u91 Z548 91),Z5043,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u8 Z1221 8),Z5839,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u101 Z2311 101),Z6911,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z3138 121)⟩,⟨⟨Z690,Z5214,Z690,Z690⟩,⟨(R u91 Z1421 91),(R (R Z6074 u44 44) u108 108),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u121 Z2523 121),Z7199,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3284⟩,⟨⟨(R Z829 u72 72),Z5397,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1548,Z6400,Z1548,Z1548⟩,⟨Z2780,Z7403,Z2780,Z2780⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨Z35,Z3601,Z35,Z35⟩,⟨Z921,Z5417,Z921,Z921⟩,⟨(R u91 Z1597 91),Z6526,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2830 u39 39),(R (R Z7468 u44 44) u108 108),(R Z2830 u39 39),(R Z2830 u39 39)⟩⟩,⟨⟨(R u8 (R Z375 u7 7) 8),Z3879,(R u8 (R Z375 u7 7) 8),(R u8 (R Z375 u7 7) 8)⟩,⟨Z1110,Z5661,Z1110,Z1110⟩,⟨(R u8 Z2029 8),Z6782,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R u121 Z2942 121),Z7840,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z612,Z5085,Z612,Z612⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5863,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2361,Z6951,Z2361,Z2361⟩,Z3197⟩,⟨⟨Z715,Z5316,Z715,Z715⟩,⟨(R Z1498 u85 85),Z6238,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R (R Z2644 u99 99) u116 116),Z7271,(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,Z3310⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3666,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u91 Z964 91),Z5468,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1646,(R (R Z6645 u44 44) u108 108),Z1646,Z1646⟩,⟨Z2862,Z7520,Z2862,Z2862⟩⟩,⟨⟨Z475,Z4948,Z475,Z475⟩,⟨(R Z1142 u85 85),Z5743,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2117,(R (R Z6822 u44 44) u108 108),Z2117,Z2117⟩,(R u121 Z2979 121)⟩,⟨⟨Z654,Z5136,Z654,Z654⟩,⟨Z1350,Z5974,Z1350,Z1350⟩,⟨(R u47 Z2392 47),Z7010,(R u47 Z2392 47),(R u47 Z2392 47)⟩,Z3233⟩,⟨⟨Z753,Z5338,Z753,Z753⟩,⟨Z1514,Z6306,Z1514,Z1514⟩,⟨(R u52 Z2662 52),Z7312,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3351⟩⟩,⟨⟨⟨Z182,Z3753,Z182,Z182⟩,⟨Z1018,Z5498,Z1018,Z1018⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z6717,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R u52 Z2878 52),Z7640,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨Z507,Z5000,Z507,Z507⟩,⟨(R Z1196 u85 85),Z5783,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R (R Z2217 u99 99) u108 108) u111 111),Z6871,(R (R (R Z2217 u99 99) u108 108) u111 111),(R (R (R Z2217 u99 99) u108 108) u111 111)⟩,Z3091⟩,⟨⟨Z678,Z5184,Z678,Z678⟩,⟨(R u91 Z1388 91),Z6034,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2475,Z7180,Z2475,Z2475⟩,Z3272⟩,⟨⟨Z807,Z5370,Z807,Z807⟩,⟨Z1535,Z6354,Z1535,Z1535⟩,⟨(R u101 Z2729 101),(R (R Z7377 u44 44) u108 108),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3433⟩⟩,⟨⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),Z3822,(R (R u71 (R Z347 u69 69) 71) u72 72),(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5583,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u98 Z1857 98),Z6758,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R Z2910 u116 116),Z7721,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨(R u91 Z557 91),Z5048,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1231,Z5845,Z1231,Z1231⟩,⟨Z2329,Z6921,Z2329,Z2329⟩,(R u121 Z3149 121)⟩,⟨⟨Z699,Z5221,Z699,Z699⟩,⟨(R u91 Z1425 91),Z6090,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2537 u97 97),Z7207,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3292⟩,⟨⟨(R u65 Z859 65),Z5401,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1552,Z6463,Z1552,Z1552⟩,⟨Z2786,Z7409,Z2786,Z2786⟩,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3525,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z898,Z5406,Z898,Z898⟩,⟨(R u27 Z1565 27),Z6470,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2800 u102 102),Z7431,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u8 Z364 8),Z3833,(R u8 Z364 8),(R u8 Z364 8)⟩,⟨(R u21 Z1099 21),Z5601,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z6765,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩,⟨(R u121 Z2931 121),Z7805,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z576,Z5065,Z576,Z576⟩,⟨Z1240,Z5850,Z1240,Z1240⟩,⟨Z2345,Z6931,Z2345,Z2345⟩,Z3174⟩,⟨⟨Z704,Z5266,Z704,Z704⟩,⟨(R u91 Z1430 91),Z6100,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2574,Z7230,Z2574,Z2574⟩,Z3299⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z927,Z5439,Z927,Z927⟩,⟨Z1622,Z6606,Z1622,Z1622⟩,⟨Z2841,Z7477,Z2841,Z2841⟩⟩,⟨⟨(R u1 Z417 1),Z4906,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1115,Z5703,Z1115,Z1115⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z6791,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,(R u57 Z2949 57)⟩,⟨⟨(R Z617 u108 108),Z5091,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5870,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2371,Z6971,Z2371,Z2371⟩,Z3202⟩,⟨⟨Z720,Z5321,Z720,Z720⟩,⟨Z1503,Z6264,Z1503,Z1503⟩,⟨(R u52 Z2651 52),Z7280,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3315⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3691,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z977 91),Z5484,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1651,Z6662,Z1651,Z1651⟩,⟨Z2867,Z7545,Z2867,Z2867⟩⟩,⟨⟨Z486,Z4959,Z486,Z486⟩,⟨Z1147,Z5751,Z1147,Z1147⟩,⟨(R (R Z2143 u34 34) u44 44),Z6833,(R (R Z2143 u34 34) u44 44),(R (R Z2143 u34 34) u44 44)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R Z666 u69 69),Z5161,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1358,Z5998,Z1358,Z1358⟩,⟨Z2435,(R (R Z7019 u44 44) u108 108),Z2435,Z2435⟩,(R Z3260 u111 111)⟩,⟨⟨(R Z773 u111 111),Z5348,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1519,Z6320,Z1519,Z1519⟩,⟨(R u52 Z2667 52),Z7335,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3375⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3794,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1032,Z5504,Z1032,Z1032⟩,⟨(R u35 Z1773 35),Z6725,(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨Z2893,(R (R Z7667 u44 44) u108 108),Z2893,Z2893⟩⟩,⟨⟨Z512,Z5010,Z512,Z512⟩,⟨(R u8 Z1209 8),Z5798,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u47 (R u37 Z2278 37) 47),Z6901,(R u47 (R u37 Z2278 37) 47),(R u47 (R u37 Z2278 37) 47)⟩,(R (R Z3103 u108 108) u116 116)⟩,⟨⟨Z683,Z5190,Z683,Z683⟩,⟨(R u91 Z1393 91),Z6046,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2483 u108 108) u111 111),Z7187,(R (R Z2483 u108 108) u111 111),(R (R Z2483 u108 108) u111 111)⟩,Z3277⟩,⟨⟨Z816,Z5378,Z816,Z816⟩,⟨Z1541,Z6371,Z1541,Z1541⟩,⟨(R Z2748 u85 85),Z7386,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z909,Z5410,Z909,Z909⟩,⟨(R u91 Z1584 91),Z6486,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2805 u102 102),Z7441,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u8 Z368 8),Z3858,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u21 Z1103 21),Z5634,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u37 Z1908 37),(R (R Z6772 u44 44) u108 108),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R u121 Z2935 121),Z7816,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z592,Z5073,Z592,Z592⟩,⟨Z1249,Z5854,Z1249,Z1249⟩,⟨Z2352,Z6938,Z2352,Z2352⟩,Z3187⟩,⟨⟨Z708,Z5301,Z708,Z708⟩,⟨Z1457,Z6188,Z1457,Z1457⟩,⟨(R u98 Z2587 98),(R (R Z7241 u44 44) u108 108),(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3303⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3644,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z932,Z5452,Z932,Z932⟩,⟨Z1635,Z6622,Z1635,Z1635⟩,⟨(R Z2855 u103 103),Z7504,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R u65 Z443 65),Z4920,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1135,Z5713,Z1135,Z1135⟩,⟨(R u121 Z2093 121),Z6798,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2956 57)⟩,⟨⟨(R Z639 u5 5),Z5115,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1329,Z5956,Z1329,Z1329⟩,⟨(R Z2379 u102 102),Z6979,(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3207⟩,⟨⟨Z724,Z5326,Z724,Z724⟩,⟨Z1507,Z6286,Z1507,Z1507⟩,⟨(R u52 Z2655 52),Z7291,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3321⟩⟩,⟨⟨⟨Z141,Z3742,Z141,Z141⟩,⟨Z985,Z5490,Z985,Z985⟩,⟨Z1655,Z6672,Z1655,Z1655⟩,⟨(R u52 Z2871 52),(R (R Z7551 u44 44) u108 108),(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨Z496,Z4965,Z496,Z496⟩,⟨(R u21 Z1163 21),Z5770,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u98 Z2160 98),Z6857,(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z671,Z5174,Z671,Z671⟩,⟨(R u91 Z1380 91),Z6006,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u47 Z2443 47),Z7026,(R u47 Z2443 47),(R u47 Z2443 47)⟩,Z3265⟩,⟨⟨(R u8 Z785 8),Z5357,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1526,Z6326,Z1526,Z1526⟩,⟨(R u52 Z2673 52),Z7347,(R u52 Z2673 52),(R u52 Z2673 52)⟩,Z3394⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3813,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R Z1039 u116 116),Z5508,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R (R u35 (R Z1788 u33 33) 35) u39 39),Z6748,(R (R u35 (R Z1788 u33 33) 35) u39 39),(R (R u35 (R Z1788 u33 33) 35) u39 39)⟩,⟨Z2900,Z7675,Z2900,Z2900⟩⟩,⟨⟨(R u91 Z541 91),Z5038,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u8 Z1218 8),Z5821,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u37 Z2296 37),Z6906,(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u121 Z3132 121)⟩,⟨⟨Z687,Z5197,Z687,Z687⟩,⟨(R u27 Z1399 27),Z6060,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2487 u108 108),Z7194,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3281⟩,⟨⟨(R Z825 u72 72),Z5394,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1545,Z6390,Z1545,Z1545⟩,⟨Z2777,Z7397,Z2777,Z2777⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3595,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z916,Z5414,Z916,Z916⟩,⟨(R u91 Z1591 91),Z6510,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2824,Z7465,Z2824,Z2824⟩⟩,⟨⟨(R u8 Z372 8),Z3866,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1107,Z5649,Z1107,Z1107⟩,⟨(R u37 Z1915 37),Z6778,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R u121 Z2939 121),(R (R Z7830 u44 44) u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z603,Z5082,Z603,Z603⟩,⟨(R Z1253 u72 72),Z5860,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2356,Z6944,Z2356,Z2356⟩,Z3194⟩,⟨⟨Z712,Z5313,Z712,Z712⟩,⟨(R Z1494 u85 85),Z6210,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u52 (R u35 Z2604 35) 52),Z7266,(R u52 (R u35 Z2604 35) 52),(R u52 (R u35 Z2604 35) 52)⟩,Z3307⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3661,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u27 Z941 27),Z5462,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1643,(R (R Z6630 u44 44) u108 108),Z1643,Z1643⟩,⟨Z2859,(R (R Z7515 u44 44) u108 108),Z2859,Z2859⟩⟩,⟨⟨Z459,Z4945,Z459,Z459⟩,⟨Z1139,Z5736,Z1139,Z1139⟩,⟨(R u121 Z2106 121),Z6804,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2976 121)⟩,⟨⟨Z645,Z5125,Z645,Z645⟩,⟨Z1345,Z5968,Z1345,Z1345⟩,⟨(R u47 Z2385 47),Z6989,(R u47 Z2385 47),(R u47 Z2385 47)⟩,Z3211⟩,⟨⟨(R u47 Z740 47),Z5335,(R u47 Z740 47),(R u47 Z740 47)⟩,⟨Z1511,Z6296,Z1511,Z1511⟩,⟨(R u52 Z2659 52),Z7301,(R u52 Z2659 52),(R u52 Z2659 52)⟩,Z3327⟩⟩,⟨⟨⟨Z165,Z3749,Z165,Z165⟩,⟨(R u52 Z1005 52),Z5494,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u98 Z1752 98),Z6714,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2875,Z7565,Z2875,Z2875⟩⟩,⟨⟨Z501,Z4991,Z501,Z501⟩,⟨(R u71 Z1184 71),Z5779,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R Z2166 u108 108),(R (R Z6866 u44 44) u108 108),(R Z2166 u108 108),(R Z2166 u108 108)⟩,Z3052⟩,⟨⟨Z675,Z5180,Z675,Z675⟩,⟨(R u91 Z1384 91),Z6024,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2450,Z7174,Z2450,Z2450⟩,Z3269⟩,⟨⟨(R u8 Z797 8),Z5367,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1530,Z6344,Z1530,Z1530⟩,⟨(R u37 Z2712 37),Z7374,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3415⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3818,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5569,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u35 Z1825 35),Z6753,(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R Z2907 u116 116),(R (R Z7715 u44 44) u108 108),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R u91 Z550 91),Z5044,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1223,Z5840,Z1223,Z1223⟩,⟨(R u101 Z2320 101),Z6915,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3142 121)⟩,⟨⟨Z691,Z5215,Z691,Z691⟩,⟨(R u91 Z1422 91),(R (R Z6076 u44 44) u108 108),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u121 Z2525 121),Z7200,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3288⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5398,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1549,Z6450,Z1549,Z1549⟩,⟨Z2781,(R (R Z7404 u44 44) u108 108),Z2781,Z2781⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3602,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z922,Z5424,Z922,Z922⟩,⟨(R u91 Z1598 91),(R (R Z6601 u44 44) u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2832 u39 39),(R (R Z7471 u44 44) u108 108),(R Z2832 u39 39),(R Z2832 u39 39)⟩⟩,⟨⟨(R u8 (R Z377 u7 7) 8),Z3881,(R u8 (R Z377 u7 7) 8),(R u8 (R Z377 u7 7) 8)⟩,⟨Z1111,Z5668,Z1111,Z1111⟩,⟨(R u8 Z2030 8),Z6785,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨(R u121 Z2943 121),Z7842,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z613 u108 108),Z5086,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5865,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2362,(R (R Z6952 u44 44) u108 108),Z2362,Z2362⟩,Z3198⟩,⟨⟨Z716,Z5317,Z716,Z716⟩,⟨(R Z1499 u85 85),Z6246,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R Z2645 u99 99) u116 116),(R (R Z7272 u44 44) u108 108),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3311⟩⟩,⟨⟨⟨Z88,Z3668,Z88,Z88⟩,⟨(R u91 Z967 91),Z5469,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1647,(R (R Z6646 u44 44) u108 108),Z1647,Z1647⟩,⟨Z2863,(R (R Z7539 u44 44) u108 108),Z2863,Z2863⟩⟩,⟨⟨Z478,Z4949,Z478,Z478⟩,⟨(R Z1143 u85 85),Z5747,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2124,Z6823,Z2124,Z2124⟩,(R u121 Z2980 121)⟩,⟨⟨Z656,Z5144,Z656,Z656⟩,⟨Z1354,Z5982,Z1354,Z1354⟩,⟨(R u47 Z2394 47),Z7013,(R u47 Z2394 47),(R u47 Z2394 47)⟩,Z3239⟩,⟨⟨(R u71 Z755 71),Z5339,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1515,Z6308,Z1515,Z1515⟩,⟨(R u52 Z2663 52),Z7314,(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3352⟩⟩,⟨⟨⟨Z187,Z3754,Z187,Z187⟩,⟨Z1021,Z5499,Z1021,Z1021⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z6719,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨Z2879,(R (R Z7660 u44 44) u108 108),Z2879,Z2879⟩⟩,⟨⟨Z508,Z5004,Z508,Z508⟩,⟨Z1201,Z5784,Z1201,Z1201⟩,⟨(R (R Z2219 u108 108) u111 111),Z6872,(R (R Z2219 u108 108) u111 111),(R (R Z2219 u108 108) u111 111)⟩,(R (R Z3099 u108 108) u116 116)⟩,⟨⟨Z679,Z5186,Z679,Z679⟩,⟨(R u91 Z1389 91),Z6038,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2476,(R (R Z7181 u44 44) u108 108),Z2476,Z2476⟩,Z3273⟩,⟨⟨Z809,Z5371,Z809,Z809⟩,⟨Z1537,Z6356,Z1537,Z1537⟩,⟨(R u101 Z2732 101),(R (R Z7380 u44 44) u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3434⟩⟩,⟨⟨⟨(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),Z3823,(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103)⟩,⟨Z1095,Z5587,Z1095,Z1095⟩,⟨(R (R (R Z1869 u99 99) u108 108) u116 116),Z6761,(R (R (R Z1869 u99 99) u108 108) u116 116),(R (R (R Z1869 u99 99) u108 108) u116 116)⟩,⟨(R Z2911 u116 116),(R (R Z7797 u44 44) u108 108),(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R u91 Z558 91),Z5049,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1232,Z5846,Z1232,Z1232⟩,⟨Z2333,Z6924,Z2333,Z2333⟩,(R u121 Z3150 121)⟩,⟨⟨Z700,Z5236,Z700,Z700⟩,⟨(R u91 Z1426 91),Z6092,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2541,(R (R Z7208 u44 44) u108 108),Z2541,Z2541⟩,Z3293⟩,⟨⟨(R u65 Z866 65),Z5402,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1558 27),Z6464,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2788,Z7410,Z2788,Z2788⟩,Z3519⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30572 ok30572)
